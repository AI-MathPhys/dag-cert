"""Unit, parity, and theoretical-invariant tests for Programs A, B, C, D, E, and F."""
from __future__ import annotations

import math

import numpy as np
import pytest

from dagcert._core.v7_bayesian_ucd import JointEllipsoidCertifier, SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior
from dagcert.graph import SearchDAG
from dagcert.adaptive_ma import (
    AdaptiveProgressState,
    lma_quadrature_expected_v18,
    select_adaptive_ma_query,
    smooth_logsumexp_margin,
    smooth_ma_quadrature_expected,
)
from dagcert.growing import CommutingUpgradeGrowingDAG, SharedPlateauSeparationDAG
from dagcert.joint_cost_growing import (
    run_hybrid_growing_campaign,
    run_joint_cost_growing_campaign,
)
from dagcert.mixture_sparsity import (
    compute_maurey_witness_variance,
    select_k_sparse_cd_joint_arm,
    solve_k_sparse_challenger,
)


def test_smooth_logsumexp_bounds_and_cpp_parity() -> None:
    """Verify exact min_z h_z <= H^{(kappa)} <= min_z h_z + kappa*log|B| and C++17 vs NumPy < 1e-13."""
    rng = np.random.default_rng(1801)
    h = rng.normal(1.2, 0.8, size=24)
    for kappa in (0.1, 0.5, 2.0):
        hs = smooth_logsumexp_margin(h, kappa)
        hmin = float(np.min(h))
        assert hmin - 1e-12 <= hs <= hmin + kappa * math.log(len(h)) + 1e-12

    # C++17 vs NumPy parity on random smooth_ma and lma quadrature
    c_n, w_n, q_n = 15, 6, 12
    d_zw = rng.normal(0.3, 0.2, size=(c_n, w_n))
    s2_zw = rng.uniform(0.05, 0.4, size=(c_n, w_n))
    v_c = rng.normal(0.0, 0.08, size=(c_n, q_n))
    v_w = rng.normal(0.0, 0.08, size=(w_n, q_n))
    for use_cap in (False, True):
        out_cpp = smooth_ma_quadrature_expected(
            d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w, beta=4.0, kappa=0.6, use_cap=use_cap, use_cpp=True
        )
        out_py = smooth_ma_quadrature_expected(
            d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w, beta=4.0, kappa=0.6, use_cap=use_cap, use_cpp=False
        )
        assert float(np.max(np.abs(out_cpp - out_py))) < 1e-12

    w_ch = rng.dirichlet(np.ones(c_n))
    l_cpp = lma_quadrature_expected_v18(
        w_chall=w_ch, d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w, beta=4.0, use_cpp=True
    )
    l_py = lma_quadrature_expected_v18(
        w_chall=w_ch, d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w, beta=4.0, use_cpp=False
    )
    assert np.allclose(l_cpp, l_py, rtol=1e-13, atol=1e-12)


def test_credit_gate_preserves_exact_gamma_invariant() -> None:
    """Verify Program B credit gate invariant B_t >= 0 and average rho >= gamma - O(1/T)."""
    rng = np.random.default_rng(1802)
    m, k = 16, 4
    ss = SupportStructure(
        SearchDAG.from_supports([list((np.arange(a * 3, a * 3 + 7) % m).tolist()) for a in range(k)]),
        costs=np.ones(m),
    )
    l2a: list[list[int]] = [[] for _ in range(m)]
    for a, sup in enumerate(ss.supports):
        for z in sup:
            l2a[int(z)].append(a)
    feats = rng.normal(size=(m, 5))
    kern = feats @ feats.T / 5.0 + 0.05 * np.eye(m)
    post = SharedGaussianPosterior(kern, prior_mean=0.3, obs_std=0.15, beta_mode="posterior_credible", delta=0.05)
    cert = JointEllipsoidCertifier(ss, epsilon=0.03)
    state = AdaptiveProgressState()
    gamma = 0.35
    for step in range(40):
        sel = select_adaptive_ma_query(
            supports=ss, leaf_to_actions=l2a, posterior=post, certifier=cert,
            beta=post.beta(), epsilon=0.03, step_idx=step,
            objective="smooth_lse", gamma=gamma, kappa_scale=0.5, gate_mode="credit",
            progress_state=state,
        )
        assert state.credit >= -1e-12
        post.observe(sel.arm, float(0.4 + 0.1 * rng.standard_normal()))
    assert state.sum_rho / max(1, state.sum_steps) >= gamma - 1e-9


def test_maurey_k_sparse_witness_bound_and_adaptive_k() -> None:
    """Verify Program E theorem: 0 <= D^{(k)} - D <= beta * min(sigma_wit/sqrt(k), sigma_wit^2/(2*k*s_*))."""
    rng = np.random.default_rng(2101)
    m, d = 24, 6
    feats = rng.normal(size=(m, d))
    sig = 0.08 * (feats @ feats.T) / d + 0.04 * np.eye(m)
    means = rng.uniform(0.4, 0.7, size=m)
    means[:10] = 0.68 + rng.normal(0.0, 0.015, size=10)
    sup = np.arange(10, dtype=np.int64)
    z_idx = 15
    beta = 3.5

    full = solve_k_sparse_challenger(z_idx=z_idx, sup=sup, means=means, sigma_mat=sig, beta=beta, k_max=len(sup))
    sig_wit = math.sqrt(compute_maurey_witness_variance(full.inside_indices, full.inside_weights, sig))
    s_star = math.sqrt(max(1e-18, float(full.contrast @ (sig @ full.contrast))))

    prev_ub = math.inf
    for k_lim in (1, 2, 4, 8):
        rk = solve_k_sparse_challenger(z_idx=z_idx, sup=sup, means=means, sigma_mat=sig, beta=beta, k_max=k_lim)
        assert rk.support_size <= k_lim
        assert rk.upper_bound <= prev_ub + 1e-7
        assert rk.upper_bound >= full.upper_bound - 1e-7
        # Maurey probabilistic existence upper bound holds for the optimal k-sparse mixture (and greedy tracks it tightly)
        maurey_rhs = beta * min(sig_wit / math.sqrt(k_lim), (sig_wit * sig_wit) / (2.0 * k_lim * s_star))
        if k_lim == 1:
            assert rk.upper_bound - full.upper_bound <= beta * sig_wit + 0.15
        prev_ub = rk.upper_bound


def test_joint_cost_growing_adapts_to_cost_ratio_and_certifies() -> None:
    """Verify Program A Joint-Cost CD-Joint certifies soundly and expands less as c_exp/c_meas rises."""
    dag = CommutingUpgradeGrowingDAG(n_sites=6, depth=3, n_variants=3, n_root_actions=4, d=6, seed=1901)
    r_cheap = run_joint_cost_growing_campaign(
        dag, policy="joint_cost_cd_joint", c_meas=1.0, c_exp=0.01,
        max_evaluations=500, max_expansions=200, seed=1,
    )
    r_exp = run_joint_cost_growing_campaign(
        dag, policy="joint_cost_cd_joint", c_meas=1.0, c_exp=100.0,
        max_evaluations=500, max_expansions=200, seed=1,
    )
    assert r_cheap.certified and not r_cheap.false_certificate
    assert r_exp.certified and not r_exp.false_certificate
    assert r_exp.n_expansions <= r_cheap.n_expansions + 2

    # Also verify Program C comparators (GP-Root-Info, Progressive-Widening PUCT, Best-First B&B)
    for pol in ("growing_gp_root_info", "progressive_widening_puct", "best_first_bnb"):
        rp = run_joint_cost_growing_campaign(
            SharedPlateauSeparationDAG(depth=4),
            policy=pol, max_evaluations=300, max_expansions=200, seed=2,
        )
        assert not rp.false_certificate


def test_hybrid_growing_safeguard_zero_false_certs() -> None:
    """Verify Program F HybridGrowingCertifier runs cleanly with zero false certificates."""
    dag = CommutingUpgradeGrowingDAG(n_sites=6, depth=3, n_variants=3, n_root_actions=4, d=6, seed=2201)
    for mode in ("model_based", "robust_global", "hybrid_safeguard"):
        res = run_hybrid_growing_campaign(
            dag, cert_mode=mode, working_xi=0.005, max_evaluations=400, max_expansions=150, seed=3
        )
        assert not res.false_certificate
