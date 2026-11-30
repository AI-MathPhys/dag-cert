"""Unit & mathematical verification tests for Objectives 1-5 (v32-v36):
  - Distribution-Free Localized Contrast Validation (DF-LCV & DF-LCV-SE)
  - Intrinsic Contrast-Space Completeness & Nuisance-Aware Complexity
  - Terminal-Only Production Safeguarded Mixture Separation & Confidence-Gated Fix
  - Structural Intersection Posterior Risk Certification on Growing DAGs
"""
from __future__ import annotations

import math

import numpy as np
import pytest

from dagcert.df_localized_validation import (
    dual_bernoulli_psi_upper,
    linear_tilt_kl_evalue,
    run_df_lcv_campaign,
    weighted_emp_bernstein_upper,
    weighted_hoeffding_upper,
)
from dagcert.graph import SearchDAG
from dagcert.intrinsic_contrast import (
    RevealedContrastSubspace,
    build_intrinsic_contrast_instance,
    compute_contrast_space_info_floor,
    run_intrinsic_contrast_campaign,
)
from dagcert.structural_intersection import (
    certify_commuting_cell_posterior_risk,
    exact_enumerated_posterior_risk,
    run_matched_growing_certificates_campaign,
    run_structural_intersection_growing_campaign,
    verified_mvn_orthant_upper,
)
from dagcert._core.v7_bayesian_ucd import SupportStructure
from experiment.simulated.exp_v35_prod_mixture_separation import _run_family1, _run_family2_fixed_eps
from experiment.simulated.exp_v36_structural_intersection import _make_v36_dag


# =============================================================================
# 1. Objective 1 (DF-LCV & DF-LCV-SE) Mathematical & Calibration Tests
# =============================================================================


def test_dual_bernoulli_psi_upper_outward_safe_multi_leaf_mixture() -> None:
    """Verify dual_bernoulli_psi_upper is a tight, outward-safe upper bound for general mixtures."""
    eta = 12.0
    nz = 6
    ret_w = [0.6, 0.4]
    ret_n = [30, 20]
    eps = 0.02
    psi_dual = dual_bernoulli_psi_upper(eta, nz, ret_w, ret_n, eps)

    # Brute-force grid verification over nu_y1, nu_y2 in [0, 1]^2 (with tightest nu_z = p1*nu_y1 + p2*nu_y2 + eps)
    az = math.expm1(-eta / nz)
    ay1 = math.expm1(eta * ret_w[0] / ret_n[0])
    ay2 = math.expm1(eta * ret_w[1] / ret_n[1])
    grid = np.linspace(0.0, 1.0, 101)
    best_brute = -1e18
    for vy1 in grid:
        for vy2 in grid:
            vz = ret_w[0] * vy1 + ret_w[1] * vy2 + eps
            if vz <= 1.0:
                val = (
                    nz * math.log1p(az * vz)
                    + ret_n[0] * math.log1p(ay1 * vy1)
                    + ret_n[1] * math.log1p(ay2 * vy2)
                )
                if val > best_brute:
                    best_brute = val
    assert psi_dual >= best_brute - 1e-8
    assert psi_dual - best_brute < 2e-3


def test_df_lcv_all_three_bounds_respect_null_alpha_on_adversarial_bernoulli() -> None:
    """Verify Weighted Hoeffding, Asymmetric EB, and Linear-Tilt KL all satisfy P(reject H0) <= alpha
    on adversarial boundary Bernoulli observations (exact worst-case bounded variance!)."""
    rng = np.random.default_rng(20261129)
    alpha = 0.05
    eps = 0.05
    # Null boundary: mu_z = 0.55, mu_y1 = 0.50, mu_y2 = 0.50 -> g^T mu = 0.05 == eps (worst-case null!)
    mu_z, mu_y1, mu_y2 = 0.55, 0.50, 0.50
    ret_arms = [1, 2]
    ret_w = [0.6, 0.4]
    # Deliberately slightly biased predictable prior means & under-estimated variances!
    p_means = np.array([0.35, 0.65, 0.60], dtype=np.float64)
    p_vars = np.array([0.05, 0.05, 0.05], dtype=np.float64)

    n_trials = 2500
    rej_h = 0
    rej_eb = 0
    rej_kl = 0
    e_sum = 0.0
    for _ in range(n_trials):
        obs = {
            0: (rng.random(12) < mu_z).astype(np.float64),
            1: (rng.random(25) < mu_y1).astype(np.float64),
            2: (rng.random(20) < mu_y2).astype(np.float64),
        }
        uh, _, _ = weighted_hoeffding_upper(obs, 0, ret_arms, ret_w, alpha)
        ueb, _ = weighted_emp_bernstein_upper(obs, 0, ret_arms, ret_w, p_means, p_vars, alpha)
        ekl, _ = linear_tilt_kl_evalue(obs, 0, ret_arms, ret_w, p_means, eps)
        if uh <= eps:
            rej_h += 1
        if ueb <= eps:
            rej_eb += 1
        if ekl >= 1.0 / alpha:
            rej_kl += 1
        e_sum += ekl

    # Strict theoretical null coverage (with generous 3-sigma MC slack on 2,500 trials ~ 0.013)
    assert rej_h / n_trials <= alpha + 0.015
    assert rej_eb / n_trials <= alpha + 0.015
    assert rej_kl / n_trials <= alpha + 0.015
    assert e_sum / n_trials <= 1.08  # exact E[E_z] <= 1 under H_0!


def test_df_lcv_campaign_end_to_end_wrong_prior_recovery() -> None:
    """Verify DF-LCV-SE certifies the true optimal action even under a badly misspecified GP prior."""
    g = SearchDAG.from_supports([[0, 1, 2], [3, 4, 5], [6, 7, 8]])
    ss = SupportStructure(g)
    l2a = [[] for _ in range(ss.m)]
    for a, sup in enumerate(ss.supports):
        for i in sup:
            l2a[int(i)].append(a)
    true_m = np.array([0.82, 0.70, 0.50, 0.35, 0.30, 0.25, 0.20, 0.15, 0.10], dtype=np.float64)
    regrets = [float(np.max(true_m) - np.max(true_m[sup])) for sup in ss.supports]
    kernel = 0.05 * np.eye(ss.m)

    class _SimpleOracle:
        def __init__(self, seed: int) -> None:
            self.rng = np.random.default_rng(seed)

        def sample(self, lf: int) -> float:
            return float(np.clip(true_m[ss.leaf_to_idx[int(lf)]] + self.rng.normal(0.0, 0.08), 0.0, 1.0))

    res = run_df_lcv_campaign(
        supports=ss,
        leaf_to_actions=l2a,
        kernel=kernel,
        prior_mean=0.5,
        obs_std=0.08,
        oracle=_SimpleOracle(42),
        regrets=regrets,
        epsilon=0.02,
        delta=0.05,
        cap=5000,
        test_family="adaptive",
        protocol="survivor_elim",
        seed=42,
    )
    assert res.certified
    assert res.recommended_root == 0
    assert not res.false_certificate


# =============================================================================
# 2. Objective 3 (Intrinsic Contrast-Space Completeness) Mathematical Tests
# =============================================================================


def test_contrast_subspace_monotonicity_and_residual_leverage_identity() -> None:
    """Verify:
      (a) Subspace Monotonicity Lemma: Delta_{C_*}(x) >= Delta_{C_t}(x) for C_t subset C_*,
      (b) Residual nuisance leverage r_x = nu_x - s_x in [0, ||P_{C^perp} phi_x||^2 / lam],
      (c) Exact revealed union rank k_* independent of ambient dimension d!
    """
    rng = np.random.default_rng(1234)
    d = 32
    lam = 0.5
    # Build positive-definite V = lam I + Phi^T Phi
    raw = rng.normal(0.0, 0.6, size=(20, d))
    v_mat = lam * np.eye(d) + raw.T @ raw
    v_inv = np.linalg.inv(v_mat)

    sub_small = RevealedContrastSubspace(d)
    sub_big = RevealedContrastSubspace(d)
    pts = rng.normal(0.0, 1.0, size=(8, d))
    for i in range(4):
        sub_small.add_terminal(pts[i])
        sub_big.add_terminal(pts[i])
    for i in range(4, 8):
        sub_big.add_terminal(pts[i])
    assert sub_small.rank == 3 and sub_big.rank == 7

    test_phis = rng.normal(0.0, 1.0, size=(15, d))
    costs = np.ones(15)
    c_sm, a_sm, r_sm, _ = sub_small.projected_info_and_gains(test_phis, v_inv, costs)
    c_bg, a_bg, r_bg, _ = sub_big.projected_info_and_gains(test_phis, v_inv, costs)

    # (a) Exact monotonicity: Delta_{C_big}(x) >= Delta_{C_small}(x) and both <= Delta_ambient(x)!
    assert np.all(c_bg >= c_sm - 1e-11)
    assert np.all(a_sm >= c_bg - 1e-11)

    # (b) Exact residual nuisance leverage bound: 0 <= r_x <= ||P_{C^perp} phi_x||^2 / lam!
    u_sm = sub_small.u_basis
    perp_norms2 = np.sum((test_phis - (test_phis @ u_sm) @ u_sm.T) ** 2, axis=1)
    assert np.all(r_sm >= -1e-12)
    assert np.all(r_sm <= perp_norms2 / lam + 1e-9)
    assert np.all(r_bg <= r_sm + 1e-11)


def test_intrinsic_contrast_d_invariance_and_guard_isolation() -> None:
    """Verify exact decision-subproblem d-invariance from d=8 to d=256 and guard isolation."""
    i8 = build_intrinsic_contrast_instance(d=8, r_dim=4, kappa=0.3, discovery_mode="growing", seed=7)
    i256 = build_intrinsic_contrast_instance(d=256, r_dim=4, kappa=0.3, discovery_mode="growing", seed=7)
    assert np.allclose(i8.u_feats, i256.u_feats)
    assert np.allclose(i8.alpha_star, i256.alpha_star)
    assert np.allclose(i8.regrets, i256.regrets)

    # Contrast + local_projected certifies cleanly at d=256 with realized rank k* == 4!
    res = run_intrinsic_contrast_campaign(i256, guard_mode="contrast", beta_mode="local_projected", cap=600, seed=7)
    assert res.certified
    assert not res.false_certificate
    assert res.realized_union_rank == 4

    # Direct safeguard isolation under nuisance distractors at IDENTICAL beta_mode:
    idist = build_intrinsic_contrast_instance(
        d=64, r_dim=4, kappa=0.3, discovery_mode="fixed", n_nuisance_distractors=24, seed=11
    )
    r_amb = run_intrinsic_contrast_campaign(
        idist, guard_mode="ambient", beta_mode="local_projected", proposal_mode="nuisance_distracted", cap=400, seed=11
    )
    r_con = run_intrinsic_contrast_campaign(
        idist, guard_mode="contrast", beta_mode="local_projected", proposal_mode="nuisance_distracted", cap=400, seed=11
    )
    assert r_con.certified and not r_con.false_certificate
    assert r_con.safeguard_interventions > 0
    assert r_con.n_evaluations < r_amb.n_evaluations


# =============================================================================
# 3. Objective 4 (Terminal-Only Production Safeguarded Mixture Separation) Tests
# =============================================================================


def test_terminal_only_prod_mixture_separation_and_wrong_root_rescue() -> None:
    """Verify zero-proxy production safeguarded separation on Family 1, Fixed-eps Family 2,
    and wrong-root rescue safety of the 1-line confidence-gated safeguard."""
    # Family 1 (bounded sub-Gaussian, zero nonterminal proxy, vs argmin-B_t singleton)
    m_taus = [_run_family1(16, "prod_cd_joint", "bounded_unif", s, 4000) for s in range(10)]
    s_taus = [_run_family1(16, "prod_cd_single_witness", "bounded_unif", s, 4000) for s in range(10)]
    assert all(r["certified"] and not r["false_certificate"] and not r["safeguard_triggered"] for r in m_taus)
    assert np.mean([r["tau"] for r in s_taus]) > 4.0 * np.mean([r["tau"] for r in m_taus])

    # Family 2 (FIXED eps = 0.25, bounded sub-Gaussian, zero proxy, vs optimistic singleton)
    m2 = [_run_family2_fixed_eps(32, "prod_cd_joint", s, 2000) for s in range(10)]
    s2 = [_run_family2_fixed_eps(32, "prod_cd_opt_singleton", s, 2000) for s in range(10)]
    assert all(r["certified"] and not r["false_certificate"] and not r["safeguard_triggered"] for r in m2)
    assert np.mean([r["tau"] for r in s2]) > 4.0 * np.mean([r["tau"] for r in m2])

    # Wrong-root safety check: confidence-gated safeguard still rescues genuinely optimal Action 1!
    wr = [_run_family1(16, "prod_cd_joint_conf_guard", "gaussian", 100 + s, 2000, wrong_root_check=True) for s in range(10)]
    assert all(r["certified"] and not r["false_certificate"] and r["recommended_root"] == 1 for r in wr)


# =============================================================================
# 4. Objective 5 (Structural Intersection Certification) Soundness Tests
# =============================================================================


@pytest.mark.parametrize("m_pol", [1, 2, 3, 4, 6])
def test_verified_mvn_orthant_upper_sound_vs_exact_mc(m_pol: int) -> None:
    """Verify verified_mvn_orthant_upper is strictly >= exact MC orthant probability."""
    rng = np.random.default_rng(700 + m_pol)
    a_mat = rng.normal(0.0, 1.0, size=(m_pol, m_pol + 2))
    sig = 0.04 * (a_mat @ a_mat.T) / float(m_pol + 2)
    mu = np.full(m_pol, -0.02)
    eps = np.full(m_pol, 0.05)

    ub, _ = verified_mvn_orthant_upper(mu, sig, eps, abseps=5e-5)
    chol = np.linalg.cholesky(sig + 1e-13 * np.eye(m_pol))
    draws = mu[None, :] + rng.standard_normal((100000, m_pol)) @ chol.T
    p_mc = float(np.mean(np.all(draws > eps[None, :], axis=1)))
    se = math.sqrt(max(1e-12, p_mc * (1.0 - p_mc) / 100000.0))
    assert ub + 4.0 * se + 2e-4 >= p_mc


def test_verified_mvn_orthant_upper_handles_singular_and_degenerate() -> None:
    """Rank-deficient covariance (collinear contrasts) must still return a valid upper bound."""
    mu = np.array([-0.05, -0.05, -0.05])
    # Exact rank-1 covariance!
    sig = 0.04 * np.ones((3, 3))
    eps = np.array([0.05, 0.05, 0.05])
    ub, _ = verified_mvn_orthant_upper(mu, sig, eps)
    # Exact probability is P(N(-0.05, 0.04) > 0.05) = Phi(-0.5) = 0.3085
    assert 0.30 <= ub <= 0.33


def test_structural_intersection_growing_campaign_soundness() -> None:
    """Verify all 4 growing certificate modes certify cleanly with verified upper-bound soundness."""
    dag = _make_v36_dag(depth=3, feat_dim=6, seed=202)
    for cmode, mp_v in [
        ("conic_envelope", 1),
        ("scalar_summed_tails", 1),
        ("structural_intersection", 2),
        ("structural_intersection", 4),
        ("exact_posterior_risk", 1),
    ]:
        res = run_structural_intersection_growing_campaign(
            dag, certificate_mode=cmode, max_policies=mp_v, epsilon=0.08, delta=0.05, obs_std=0.18, seed=202
        )
        assert res.certified
        assert not res.false_certificate
        assert res.sound_upper_bound is True


def test_matched_growing_certificates_monotonicity_and_soundness() -> None:
    """Along an identical growing-DAG trajectory, intersection <= scalar and all bounds are sound."""
    dag = _make_v36_dag(depth=3, feat_dim=6, seed=303)
    res_map = run_matched_growing_certificates_campaign(
        dag, m_policies_grid=(2, 4), include_exact=True, epsilon=0.08, delta=0.05, obs_std=0.18, seed=303
    )
    for r in res_map.values():
        assert r.certified
        assert not r.false_certificate
        assert r.sound_upper_bound is True
    assert res_map["structural_intersection_M4"].total_cost <= res_map["scalar_summed_tails"].total_cost + 1e-9
    assert res_map["structural_intersection_M2"].total_cost <= res_map["scalar_summed_tails"].total_cost + 1e-9
    assert res_map["exact_posterior_risk"].total_cost <= res_map["scalar_summed_tails"].total_cost + 1e-9
