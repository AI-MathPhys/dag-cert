"""Unit tests for the Final Focused Research Cycle (Programs I--IV + Program F V4).

Verifies mathematical exactness, soundness, and invariants across all new library modules:
  1. Program I (E6/E7): Summed-tail Bayesian certificate, weak dominance over equal-budget,
     exact homogeneous QP positive-margin mixture optimization (including singular zero-margin
     deterministic branch Eq. E6.5 & nondegenerate K=I_2, a=(3/2,3/2) check), and tail-coupled
     Adaptive LMA-CD acquisition.
  2. Program I (E1): Decision-local projected-score confidence sequence (Theorem thm:E4support),
     nuisance floor exposure, exact Schur-complement identity, and nuisance-balancing acquisition.
  3. Program I (E2/E3): Local Lipschitz residual propagation soundness (0% false certs) and
     covering-number vs. hidden-spike phase transition.
  4. Program II (B3): Exact finite-catalog occupation-flow LP oracle reproducing exact M-box
     minimax cost M*(1 - 2*delta) and exact address-family adaptive vs. discovery-first gap.
  5. Program IV (D): MIN--MAX winning--blocking cancellation, opposing-mixture conic dual vs.
     exact planar d=2 algebraic 1+2M(M-1) oracle (with independent surd checker!), tight r+2
     fiber sparsity (Lemma lem:fiber), and 100%-sound tractable higher-d relaxation.
"""
from __future__ import annotations

import math

import numpy as np
import pytest

from dagcert._core.graph import DAG
from dagcert.graph import SearchDAG
from dagcert._core.v7_bayesian_ucd import SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior
from dagcert.adaptive_ma import AdaptiveProgressState
from dagcert.lipschitz_growing import (
    FiniteCatalogProblem,
    ImplicitSpatialGridDAG,
    build_address_box_catalog,
    run_lipschitz_growing_campaign,
    solve_exact_finite_catalog_discovery_lp,
)
from dagcert.localized_cert import (
    DecisionNuisanceState,
    SummedTailCertifier,
    build_decision_nuisance_basis,
    check_action_local_iut,
    check_summed_tail_stopping,
    gaussian_contrast_tail,
    select_nuisance_aware_query,
    select_tail_coupled_adaptive_lma_query,
    solve_margin_optimal_qp,
)
from dagcert.minmax_cert import (
    MinMaxDAG,
    certify_minmax_action,
    check_minmax_stopping,
    generate_random_minmax_dag,
    prune_opposing_mixture_fiber,
    select_minmax_arm,
    solve_exact_planar_minmax_ellipsoid,
    solve_opposing_mixture_conic,
)


# ---------------------------------------------------------------------------
# 1. Program I (E6/E7): Summed-Tail Certificate & Homogeneous QP Exactness
# ---------------------------------------------------------------------------


def test_qp_nondegenerate_mixture_improvement():
    """Program E V6 exact worked example: K = I_2, a = (3/2, 3/2) => v_* = 2/9, tail ~ 0.01695."""
    k_mat = np.eye(2, dtype=np.float64)
    a_vec = np.array([1.5, 1.5], dtype=np.float64)
    res = solve_margin_optimal_qp(a_vec, k_mat, check_singular=True)
    assert res.status == "qp_opt"
    np.testing.assert_allclose(res.weights, [0.5, 0.5], atol=1e-9)
    # Standardized margin = 3 / sqrt(2) => tail = Phi(-3/sqrt(2)) ~ 0.0169474
    expected_tail = gaussian_contrast_tail(-1.5, 0.5, 0.0)
    assert abs(res.tail - expected_tail) < 1e-12
    assert res.tail < 0.017 and res.tail < 0.05  # vertices have tail 0.0668 > 0.05!


def test_qp_singular_zero_margin_deterministic_branch():
    """Program E V6 exact singular check: K = [[1,-1],[-1,1]], a = (1,-1) => midpoint has 0 tail!"""
    k_mat = np.array([[1.0, -1.0], [-1.0, 1.0]], dtype=np.float64)
    a_vec = np.array([1.0, -1.0], dtype=np.float64)
    res = solve_margin_optimal_qp(a_vec, k_mat, check_singular=True)
    assert res.status == "zero_tail_lp"
    np.testing.assert_allclose(res.weights, [0.5, 0.5], atol=1e-9)
    assert res.variance < 1e-14
    assert res.tail == 0.0


def test_summed_tail_strict_dominance_over_equal_budget():
    """Program E V6 worked example: 1 outsider tail 0.02 + 99 outsiders tail 1e-6 => Q = 0.0201 < 0.05."""
    from scipy.stats import norm

    # Graph: 2 root actions; action 0 has 1 deterministic leaf (idx 0), action 1 has 100 unit-var leaves
    n_out = 100
    g = SearchDAG.from_supports([[0], list(range(1, 1 + n_out))])
    ss = SupportStructure(g)
    m = ss.m
    means = np.zeros(m, dtype=np.float64)
    # Leaf 0 (node 3) is deterministic 0.0; outsiders have means Phi^{-1}(0.02) and Phi^{-1}(1e-6)
    means[1] = float(norm.ppf(0.02))
    means[2:] = float(norm.ppf(1e-6))
    sig = np.eye(m, dtype=np.float64)
    sig[0, 0] = 0.0

    cert = SummedTailCertifier(ss, epsilon=0.0, delta=0.05, optimize_qp=True, check_singular=True)
    ok_st, act_st, q_st, _ = check_summed_tail_stopping(cert, means, sig, equal_budget_only=False)
    ok_eq, _, _, _ = check_summed_tail_stopping(cert, means, sig, equal_budget_only=True)
    assert ok_st and act_st == 0 and abs(q_st - (0.02 + 99 * 1e-6)) < 1e-5
    assert not ok_eq  # Equal budget 0.05/100 = 0.0005 fails on outsider 1!


def test_tail_coupled_adaptive_lma_and_iut_smoke():
    """Smoke + invariant check for tail-coupled Adaptive LMA-CD and action-local IUT."""
    g = SearchDAG.from_supports([[0, 1], [1, 2]])
    ss = SupportStructure(g)
    l2a = [[] for _ in range(ss.m)]
    for a, sup in enumerate(ss.supports):
        for i in sup:
            l2a[int(i)].append(a)
    kern = np.array([[1.0, 0.5, 0.2], [0.5, 1.0, 0.4], [0.2, 0.4, 1.0]])
    post = SharedGaussianPosterior(kern, 0.0, 0.1, delta=0.05)
    post.observe(0, 0.8)
    post.observe(2, -0.5)
    cert = SummedTailCertifier(ss, epsilon=0.05, delta=0.05)
    pstate = AdaptiveProgressState()
    sel = select_tail_coupled_adaptive_lma_query(
        supports=ss,
        leaf_to_actions=l2a,
        posterior=post,
        st_certifier=cert,
        delta=0.05,
        epsilon=0.05,
        step_idx=2,
        gamma=0.75,
        progress_state=pstate,
        use_cpp=True,
    )
    assert 0 <= sel.arm < ss.m
    assert pstate.credit >= -1e-12
    ok_iut, act_iut, _ = check_action_local_iut(
        ss, post.mean, post.sigma_mat, epsilon=0.05, delta=0.05, check_idx=1, anytime=True
    )
    assert 0 <= act_iut < ss.k


# ---------------------------------------------------------------------------
# 2. Program I (E1): Projected-Score Confidence Set & Schur Complement Identity
# ---------------------------------------------------------------------------


def test_projected_score_exact_nuisance_floor_and_schur_identity():
    """Verify Program E V4 exact nuisance floor B*|kappa| AND Schur-complement == full AY."""
    # Exact V4 example: r=1 decision dim, d_n=1 nuisance dim, query (1, kappa) n times!
    kappa = 0.6
    b_bound = 2.0
    phi = np.array([[1.0, kappa], [0.0, 0.0], [1.0, -kappa]], dtype=np.float64)
    # Manually set U = [e_1], N = [e_2] (decision dim r=1, nuisance dim 1)
    u_mat = np.array([[1.0], [0.0]])
    n_mat = np.array([[0.0], [1.0]])
    st = DecisionNuisanceState(
        phi, u_mat, n_mat, obs_std=1.0, delta=0.05, nuisance_bound_b=b_bound, param_bound_s=3.0, rho=1.0, lam=1.0
    )
    for _ in range(25):
        st.observe(0, 1.0)
    # For gamma = [1]: q = 1/25, C q = 25*kappa*(1/25) = kappa => nuisance penalty == B * |kappa| EXACTLY!
    tot, cen, stat_r, nuis_p = st.projected_contrast_bound(np.array([1.0]))
    assert abs(nuis_p - b_bound * abs(kappa)) < 1e-12
    assert abs(cen - 1.0) < 1e-12
    assert abs(tot - (cen + stat_r + nuis_p)) < 1e-12

    # Now observe 25 counter-coupled pulls (1, -kappa): C_t cancels to ZERO => nuisance penalty == 0!
    for _ in range(25):
        st.observe(2, 1.0)
    _, _, _, nuis_p2 = st.projected_contrast_bound(np.array([1.0]))
    assert nuis_p2 < 1e-12

    # Verify algebraic identity: gamma^T I_{dec,t}^{-1} gamma == (U gamma)^T V_t^{-1} (U gamma)
    st.observe(0, 0.7)  # break symmetry so C_t != 0
    i_dec = st.schur_decision_info()
    _, v_inv, _ = st.full_ay_theta_and_cov()
    gamma = np.array([1.3])
    lhs = float(gamma @ np.linalg.solve(i_dec, gamma))
    g_full = u_mat @ gamma
    rhs = float(g_full @ (v_inv @ g_full))
    assert abs(lhs - rhs) < 1e-12


def test_nuisance_balancing_selects_cancelling_arm():
    """Nuisance-balancing CD must pick the counter-coupled arm (1, -kappa) to cancel C_t!"""
    g = SearchDAG.from_supports([[0, 1], [2]])
    ss = SupportStructure(g)
    kappa = 0.7
    phi = np.array([[1.0, kappa], [1.0, -kappa], [0.0, 0.0]], dtype=np.float64)
    u_mat = np.array([[1.0], [0.0]])
    n_mat = np.array([[0.0], [1.0]])
    st = DecisionNuisanceState(
        phi, u_mat, n_mat, obs_std=0.2, delta=0.05, nuisance_bound_b=2.0, param_bound_s=3.0
    )
    for _ in range(5):
        st.observe(0, 0.5)
    arm_nb = select_nuisance_aware_query(st, ss, mode="nuisance_balancing_cd", epsilon=0.05)
    assert arm_nb == 1  # (1, -kappa) cancels the accumulated +5*kappa nuisance coupling!


# ---------------------------------------------------------------------------
# 3. Program I (E2/E3): Lipschitz Residual Growing DAG Soundness & Efficiency
# ---------------------------------------------------------------------------


def test_lipschitz_growing_sound_and_sublinear():
    """Smooth L=0.04 certifies cleanly with 0 false certs and far fewer nodes than exhaustive."""
    prob = ImplicitSpatialGridDAG(
        k_actions=3, depth=4, branch=2, d_feat=4, lipschitz_L=0.04, xi_bar=0.40, obs_std=0.04, seed=7
    )
    res_lip = run_lipschitz_growing_campaign(
        prob, policy="local_lipschitz_cd", epsilon=0.04, delta=0.05, max_steps=600, seed=101
    )
    res_exh = run_lipschitz_growing_campaign(
        prob, policy="exhaustive_model_free", epsilon=0.04, delta=0.05, max_steps=600, seed=101
    )
    assert not res_lip.false_certificate
    assert res_lip.certified
    assert res_lip.n_materialized_terminals < prob.n_total_leaves
    assert res_lip.n_evaluations + res_lip.n_expansions < res_exh.n_evaluations + res_exh.n_expansions


# ---------------------------------------------------------------------------
# 4. Program II (B3): Exact Finite-Catalog Occupation-Flow LP Oracle
# ---------------------------------------------------------------------------


def test_exact_catalog_lp_reproduces_m_box_minimax_theorem():
    """Program B Theorem 3: M-box pure-discovery exact minimax cost == M * (1 - 2 * delta)!"""
    m_boxes = 3
    delta = 0.10
    envs = [tuple((mask >> i) & 1 for i in range(m_boxes)) for mask in range(1 << m_boxes)]
    correct = tuple(frozenset([1 if any(b) else 0]) for b in envs)
    init = tuple(-1 for _ in range(m_boxes))

    prob = FiniteCatalogProblem(
        n_envs=len(envs),
        actions=(0, 1),
        correct_actions=correct,
        initial_state=init,
        legal_queries_fn=lambda st: [i for i in range(m_boxes) if st[i] == -1],
        query_outcomes_fn=lambda st, q: [
            (0, np.array([1.0 if b[q] == 0 else 0.0 for b in envs])),
            (1, np.array([1.0 if b[q] == 1 else 0.0 for b in envs])),
        ],
        next_state_fn=lambda st, q, rep: st[:q] + (int(rep),) + st[q + 1 :],
        query_cost_fn=lambda q: 1.0,
    )
    lp_res = solve_exact_finite_catalog_discovery_lp(prob, delta=delta, horizon=m_boxes, objective="minimax")
    assert lp_res.status == "optimal"
    expected = m_boxes * (1.0 - 2.0 * delta)
    assert abs(lp_res.optimal_cost - expected) < 1e-8
    assert float(np.max(lp_res.env_errors)) <= delta + 1e-9


def test_exact_catalog_lp_noiseless_address_family():
    """Program B Theorem 4: noiseless M=4 (d=2) address-box zero-error minimax cost == d + 1 = 3!"""
    prob, _ = build_address_box_catalog(n_boxes=4, probe_error=0.0, c_exp=1.0, c_meas=1.0, max_probe_reps=1)
    lp_res = solve_exact_finite_catalog_discovery_lp(prob, delta=0.0, horizon=4, objective="minimax")
    assert lp_res.status == "optimal"
    assert abs(lp_res.optimal_cost - 3.0) < 1e-8  # measure 2 bits + expand 1 addressed box!


# ---------------------------------------------------------------------------
# 5. Program IV (D): MIN--MAX Cancellation, Exact Planar Oracle & r+2 Sparsity
# ---------------------------------------------------------------------------


def test_minmax_planar_oracle_matches_opposing_mixture_conic_dual():
    """Exact bit-exact agreement between Program D V4 planar 1+2M(M-1) oracle & opposing-mixture dual!"""
    for seed in (1, 2, 3):
        dag, theta = generate_random_minmax_dag(
            k_actions=3, depth=3, branch=2, d_feat=2, transposition_rho=0.6, feature_corr=0.4, seed=seed
        )
        m = theta + np.array([0.05, -0.04])
        l_mat = np.array([[0.22, 0.06], [0.06, 0.19]])
        beta = 1.5

        exact_regs, n_cands = solve_exact_planar_minmax_ellipsoid(
            dag, m, l_mat, beta, denom_limit=10**4, verify_independently=True
        )
        assert n_cands <= 1 + 2 * dag.m * (dag.m - 1)

        for a in range(dag.k_actions):
            res_op = certify_minmax_action(dag, a, m, l_mat, beta, epsilon=0.05, mode="exact_opposing")
            res_rx = certify_minmax_action(dag, a, m, l_mat, beta, epsilon=0.05, mode="tractable_relaxation")
            res_mg = certify_minmax_action(dag, a, m, l_mat, beta, epsilon=0.05, mode="marginal_interval")
            # Exact opposing-mixture conic dual == exact planar algebraic oracle!
            assert abs(res_op.regret_bound - float(exact_regs[a])) < 1e-4
            # Both tractable relaxation and marginal interval are 100%-sound upper bounds!
            assert res_rx.regret_bound >= float(exact_regs[a]) - 1e-4
            assert res_mg.regret_bound >= float(exact_regs[a]) - 1e-4
            # Tight r + 2 fiber sparsity (rank(L)=2 => total support <= 4)!
            assert res_op.max_total_support <= 2 + 2


def test_minmax_shared_outcome_cancellation_beats_marginal():
    """Explicit transposition MIN--MAX DAG where shared leaf makes exact regret 0 while marginal > 0."""
    # Root (0, MAX) -> action 0 (1, MIN -> leaves 0, 1) and action 1 (2, MIN -> leaves 0, 2)
    # Wait: if action 0 has leaf 0 alone and action 1 has MIN(leaf 0, leaf 1), then V(1) <= V(0) ALWAYS!
    dag = MinMaxDAG(
        node_types=["MAX", "LEAF", "MIN", "LEAF"],
        children=[[1, 2], [], [1, 3], []],
        phi=np.array([[1.0, 0.0], [0.0, 1.0]]),
        node_to_leaf={1: 0, 3: 1},
    )
    m = np.array([0.5, 0.5])
    l_mat = np.eye(2)
    beta = 1.0
    res_ex = certify_minmax_action(dag, 0, m, l_mat, beta, epsilon=0.01, mode="exact_opposing")
    res_mg = certify_minmax_action(dag, 0, m, l_mat, beta, epsilon=0.01, mode="marginal_interval")
    assert res_ex.regret_bound == 0.0 and res_ex.certified and res_ex.n_pairs_cancelled >= 1
    assert res_mg.regret_bound > 1.5 and not res_mg.certified


def test_minmax_fiber_sparsity_higher_d():
    """Verify Lemma lem:fiber reduces support to <= rank(L) + 2 even for large W, H."""
    rng = np.random.default_rng(42)
    phi_w = rng.normal(0.0, 1.0, size=(12, 3))
    phi_h = rng.normal(0.0, 1.0, size=(12, 3))
    m = np.array([0.2, -0.3, 0.4])
    l_mat = np.array([[0.3, 0.1, 0.0], [0.1, 0.25, 0.0], [0.0, 0.0, 0.0]])  # rank 2!
    res = solve_opposing_mixture_conic(phi_w, phi_h, m, l_mat, beta=1.5, prune_fiber=True)
    # rank(L) = 2 => total support <= 2 + 2 = 4!
    assert res.total_support <= 4
    assert res.value >= res.primal_lb - 1e-6


def test_minmax_acquisition_smoke():
    """Verify all three MIN--MAX active acquisition policies return valid leaves."""
    dag, theta = generate_random_minmax_dag(k_actions=3, depth=3, branch=2, d_feat=4, seed=11)
    v_inv = 0.25 * np.eye(4)
    l_mat = 0.5 * np.eye(4)
    for pol in ("opposing_mixture_cd", "marginal_minmax_lucb", "best_leaf"):
        arm = select_minmax_arm(dag, theta, v_inv, l_mat, beta=1.5, epsilon=0.05, obs_std=0.1, policy=pol)
        assert 0 <= arm < dag.m
