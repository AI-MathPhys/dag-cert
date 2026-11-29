"""Unit tests for Program B V10-V12 completeness safeguard & Program E V9-V12 symbolic exchange."""
from __future__ import annotations

from fractions import Fraction
import math

import numpy as np
import pytest

from dagcert.joint_cost_growing import run_joint_cost_growing_campaign
from dagcert.symbolic_exchange import (
    BV10AbsorbingTreeDAG,
    BV11RetentionStallTreeDAG,
    ResourceConstrainedCommutingDAG,
    certify_commuting_cell_exchange,
    check_partial_identification,
    compute_actual_info_rate,
    compute_observable_info_floor,
    compute_top_q_capacity_envelope,
    rational_log_enclosure,
    rational_sqrt_enclosure,
    run_v12_exact_rational_checkpoint,
    solve_fractional_capacity_envelope_lp,
    solve_joint_residual_flow_lp,
)


def test_bv10_absorbing_loop_reproduced_and_cured() -> None:
    """Reproduce B V10 Theorem v10-absorbing-theorem stall and verify B V11/V12 wrapper cures it."""
    dag = BV10AbsorbingTreeDAG()
    beta_star = 1.0 + math.sqrt(math.log(32.0))
    eps = beta_star / 8.0

    # Sweep seeds to verify unchanged joint_cost_cd_joint stalls with positive probability,
    # while joint_cost_cd_complete certifies 100% of runs with 0 false certifications.
    n_stalled_orig = 0
    n_cert_complete = 0
    for seed in range(30):
        r_orig = run_joint_cost_growing_campaign(
            dag,
            policy="joint_cost_cd_joint",
            epsilon=eps,
            delta=0.25,
            obs_std=1.0,
            prior_lambda=1.0,
            theta_norm_bound=1.0,
            ellipsoid_mode="abbasi_yadkori",
            c_meas=1.0,
            c_exp=3.0,
            max_evaluations=600,
            max_expansions=20,
            seed=seed,
        )
        r_comp = run_joint_cost_growing_campaign(
            dag,
            policy="joint_cost_cd_complete",
            epsilon=eps,
            delta=0.25,
            obs_std=1.0,
            prior_lambda=1.0,
            theta_norm_bound=1.0,
            ellipsoid_mode="abbasi_yadkori",
            c_meas=1.0,
            c_exp=3.0,
            max_evaluations=600,
            max_expansions=20,
            seed=seed,
        )
        assert not r_orig.false_certificate
        assert not r_comp.false_certificate
        if not r_orig.certified:
            n_stalled_orig += 1
        if r_comp.certified:
            n_cert_complete += 1

    # B V10 proves positive probability of absorbing loop on E; B V11/V12 cures all of them!
    assert n_stalled_orig >= 15, f"Expected high-probability B V10 stall, got {n_stalled_orig}/30"
    assert n_cert_complete == 30, f"Expected 100% certification under complete wrapper, got {n_cert_complete}/30"


def test_bv11_retention_stall_reproduced_and_cured() -> None:
    """Reproduce B V11 retention-only Gaussian stall and verify B V11/V12 info-floor wrapper cures it."""
    dag = BV11RetentionStallTreeDAG()
    prior_mean = np.array([1.0, 0.0], dtype=np.float64)

    n_stalled_ret = 0
    n_cert_complete = 0
    for seed in range(8):
        r_ret = run_joint_cost_growing_campaign(
            dag,
            policy="joint_cost_cd_retention",
            epsilon=0.25,
            delta=0.25,
            obs_std=1.0,
            prior_lambda=16.0,
            prior_mean=prior_mean,
            theta_norm_bound=1.0,
            ellipsoid_mode="abbasi_yadkori",
            c_meas=1.0,
            c_exp=3.0,
            max_evaluations=5000,
            max_expansions=20,
            seed=seed,
        )
        r_comp = run_joint_cost_growing_campaign(
            dag,
            policy="joint_cost_cd_complete",
            epsilon=0.25,
            delta=0.25,
            obs_std=1.0,
            prior_lambda=16.0,
            prior_mean=prior_mean,
            theta_norm_bound=1.0,
            ellipsoid_mode="abbasi_yadkori",
            c_meas=1.0,
            c_exp=3.0,
            max_evaluations=5000,
            max_expansions=20,
            seed=seed,
        )
        assert not r_ret.false_certificate
        assert not r_comp.false_certificate
        if not r_ret.certified:
            n_stalled_ret += 1
        if r_comp.certified:
            n_cert_complete += 1

    assert n_stalled_ret >= 6, f"Expected substantial B V11 retention-only stall, got {n_stalled_ret}/8"
    assert n_cert_complete == 8, f"Expected 100% certification under complete wrapper, got {n_cert_complete}/8"

    # Also verify B V12 finite-precision reserve threshold (0.5 * T_t) escapes and certifies on exact verbatim params!
    r_v12 = run_joint_cost_growing_campaign(
        dag,
        policy="joint_cost_cd_complete",
        guard_use_v12_reserve=True,
        epsilon=0.25,
        delta=0.25,
        obs_std=1.0,
        prior_lambda=16.0,
        prior_mean=prior_mean,
        theta_norm_bound=1.0,
        ellipsoid_mode="abbasi_yadkori",
        c_meas=1.0,
        c_exp=3.0,
        max_evaluations=15000,
        max_expansions=20,
        seed=0,
    )
    assert r_v12.certified and not r_v12.false_certificate and r_v12.recommended_root == 1


def test_rational_enclosures_and_v12_exact_checkpoint() -> None:
    """Verify exact Fraction log/sqrt enclosures and B V12 reserve checkpoint invariants."""
    tol = Fraction(1, 10000)
    for num, den in [(1, 1), (5, 4), (3, 2), (2, 1), (17, 5), (100, 1)]:
        val = Fraction(num, den)
        lo, hi = rational_log_enclosure(val, tol)
        true_v = math.log(float(val))
        assert float(lo) <= true_v + 1e-15
        assert float(hi) >= true_v - 1e-15
        assert hi - lo <= tol

    for val in [Fraction(0), Fraction(1, 16), Fraction(2), Fraction(7, 3)]:
        lo, hi = rational_sqrt_enclosure(val, tol)
        assert lo * lo <= val <= hi * hi
        assert hi - lo <= tol

    # Case 1: Active challenger is an outside terminal with high uncertainty -> guaranteed query passes T/2!
    v_inv = [[Fraction(1, 1), Fraction(0)], [Fraction(0), Fraction(1, 1)]]
    dec1 = run_v12_exact_rational_checkpoint(
        terminal_phis=[[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]],
        terminal_actions=[[0], [1]],
        terminal_costs=[Fraction(1), Fraction(1)],
        frontier_bounds_for_action={0: [], 1: []},
        v_inv=v_inv,
        theta_hat=[Fraction(0), Fraction(0)],
        b_t=Fraction(2),
        epsilon=Fraction(1, 2),
        proposal_terminal=0,  # zero-info proposal MUST be rejected!
    )
    assert dec1.action == "measure_fallback"
    assert dec1.chosen_terminal == 1
    assert dec1.passed_rate_lo is not None and dec1.passed_rate_lo >= dec1.floor_T / 2

    # Case 2: All terminals exhausted (very small V^{-1} along e_1), active challenger is frontier -> expand!
    v_inv_small = [[Fraction(1, 10000), Fraction(0)], [Fraction(0), Fraction(1, 1)]]
    dec2 = run_v12_exact_rational_checkpoint(
        terminal_phis=[[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]],
        terminal_actions=[[0], [1]],
        terminal_costs=[Fraction(1), Fraction(1)],
        frontier_bounds_for_action={0: [(99, Fraction(2))], 1: [(99, Fraction(2))]},
        v_inv=v_inv_small,
        theta_hat=[Fraction(0), Fraction(0)],
        b_t=Fraction(2),
        epsilon=Fraction(1, 2),
        proposal_terminal=0,
    )
    assert dec2.action == "expand_frontier"
    assert dec2.chosen_frontier == 99

    # Sanity check float helpers
    r_val = compute_actual_info_rate(np.array([1.0, 0.0]), np.eye(2), 2.0)
    assert abs(r_val - math.log(2.0) / 2.0) < 1e-12
    f_v11 = compute_observable_info_floor(0.2, 2.0, 1.0, use_v12_reserve=False)
    f_v12 = compute_observable_info_floor(0.2, 2.0, 1.0, use_v12_reserve=True)
    assert f_v11 > 0.0 and f_v12 > 0.0


def test_ev9_partial_identification_and_joint_residual_flow_lp() -> None:
    """Verify E V9 partial-identification criterion and joint (theta, b) LP vs ground truth & decoupled."""
    # Exact 3-point example from E V9: y at phi=0, anchors a1 (phi=0), a2 (phi=1), v at phi=1.
    phi_y = np.array([[0.0]])
    phi_a = np.array([[0.0], [1.0]])
    ok, p, lam = check_partial_identification(np.array([1.0]), phi_y, phi_a)
    assert ok and p is not None and lam is not None
    assert abs(float(p[0]) - 1.0) < 1e-8
    assert abs(float(np.sum(lam))) < 1e-8
    assert abs(float(lam[1] - 1.0)) < 1e-8

    # Outside conv(phi(Y)) + W_A in 2D: y=(0,0), anchors=(0,0),(1,0) -> W_A = span{(1,0)}; psi=(0,1) NOT identified
    ok_bad, _, _ = check_partial_identification(
        np.array([0.0, 1.0]),
        np.array([[0.0, 0.0]]),
        np.array([[0.0, 0.0], [1.0, 0.0]]),
    )
    assert not ok_bad

    # Soundness & strict improvement over decoupled bound on a 4-node graph with common residual offset!
    # Nodes: 0=y (phi=0), 1=a1 (phi=0), 2=a2 (phi=1), 3=v (phi=1)
    # Edges: (0,1, 0.1), (2,3, 0.1), (1,2, 1.0). True b = [5.0, 5.0, 5.0, 5.0] (large constant offset!),
    # theta* in [-10, 10] (huge uncertainty!), anchor intervals around true f(a_i) = theta* phi_i + b_i.
    theta_true = np.array([2.0])
    b_true = np.array([5.0, 5.02, 5.01, 5.03])
    L_lip = 0.5
    edges = [(0, 1, 0.1), (2, 3, 0.1), (1, 2, 1.0)]
    y_a1 = float(phi_a[0] @ theta_true + b_true[1])
    y_a2 = float(phi_a[1] @ theta_true + b_true[2])
    alo = np.array([y_a1 - 0.05, y_a2 - 0.05])
    ahi = np.array([y_a1 + 0.05, y_a2 + 0.05])

    # Polyhedral Theta = [-10, 10] (huge theta uncertainty, yet psi_v in conv(phi(Y)) + W_A cancels theta completely!)
    res_poly = solve_joint_residual_flow_lp(
        psi_v=np.array([1.0]),
        phi_y=phi_y,
        phi_anchors=phi_a,
        anchor_lo=alo,
        anchor_hi=ahi,
        y_node_ids=[0],
        anchor_node_ids=[1, 2],
        edges=edges,
        n_graph_nodes=4,
        virtual_node_id=3,
        lipschitz_L=L_lip,
        theta_vertices=np.array([[-10.0], [10.0]]),
    )
    true_diff = float(np.array([1.0]) @ theta_true + b_true[3] - (phi_y[0] @ theta_true + b_true[0]))
    assert res_poly.feasible
    assert res_poly.upper_bound >= true_diff - 1e-9
    # Joint LP cancels theta completely (param_term == 0!) and cancels the constant b offset = 5.0!
    assert abs(res_poly.param_term) < 1e-7
    assert res_poly.upper_bound < true_diff + 0.35

    # Also test ellipsoid mode with non-diagonal L_t (verifies ||l_t @ g||_2 convention!)
    rng = np.random.default_rng(7)
    raw = rng.normal(size=(3, 3))
    v_inv = raw @ raw.T + 0.5 * np.eye(3)
    l_t = np.linalg.cholesky(v_inv).T
    theta_m = np.array([0.4, -0.3, 0.5])
    beta_e = 1.5
    # Pick random true theta inside ellipsoid
    u_dir = rng.normal(size=3)
    u_dir /= np.linalg.norm(u_dir)
    # theta_true = theta_m + (beta * 0.9) * V^{-1/2} u => ||theta_true - theta_m||_V = 0.9 * beta
    theta_e = theta_m + 0.9 * beta_e * (l_t.T @ u_dir)
    diff_e = theta_e - theta_m
    assert float(diff_e @ np.linalg.solve(v_inv, diff_e)) <= beta_e**2 + 1e-9

    py3 = rng.normal(size=(3, 3))
    pa3 = rng.normal(size=(4, 3))
    psi3 = rng.normal(size=3)
    edges3 = [(i, i + 1, 0.25) for i in range(7)]
    b3 = np.cumsum(np.concatenate([[2.0], rng.uniform(-0.1, 0.1, size=7)]))
    ya3 = pa3 @ theta_e + b3[3:7]
    res_ell = solve_joint_residual_flow_lp(
        psi_v=psi3,
        phi_y=py3,
        phi_anchors=pa3,
        anchor_lo=ya3 - 0.05,
        anchor_hi=ya3 + 0.05,
        y_node_ids=[0, 1, 2],
        anchor_node_ids=[3, 4, 5, 6],
        edges=edges3,
        n_graph_nodes=8,
        virtual_node_id=7,
        lipschitz_L=0.5,
        theta_mean=theta_m,
        theta_l_t=l_t,
        beta=beta_e,
    )
    true_reg3 = float((psi3 @ theta_e + b3[7]) - np.max(py3 @ theta_e + b3[:3]))
    assert res_ell.feasible
    assert res_ell.upper_bound >= true_reg3 - 1e-8


def test_ev11_ev12_capacity_envelope_and_symbolic_exchange_soundness() -> None:
    """Verify E V11 dominance, E V12 top-q, E V12 fractional LP duals, strict separation & exact DFS soundness."""
    # Exact E V12 separation example: n = 2D, D=3 (n=6), r=1 resource,
    # target move a = (0, 0) has c_a = 2, all other moves have c = 1, budget B = D + 1 = 4.
    # For P = {(1, 0)}, absent-site q = D - 1 = 2 => max total resource of any legal completion is
    # 1 + 2*1 = 3 <= B - c_a + c_b = 4 - 2 + 1 = 3!
    # So E V11 dominance (c_a <= c_b) FAILS (2 > 1!), whereas E V12 top-q & LP BOTH certify!
    n_sites, n_vars, depth, d = 6, 2, 3, 4
    rng = np.random.default_rng(123)
    move_feats = rng.normal(scale=0.3, size=(n_sites, n_vars, d))
    # Make target move (0, 0) strictly better than all other moves
    theta_star = np.array([1.0, 0.5, -0.3, 0.2], dtype=np.float64)
    move_feats[0, 0] = np.array([1.5, 0.5, -0.3, 0.2], dtype=np.float64)
    move_res = np.ones((n_sites, n_vars, 1), dtype=np.float64)
    move_res[0, 0, 0] = 2.0
    budget = np.array([float(depth + 1)], dtype=np.float64)

    dag = ResourceConstrainedCommutingDAG(
        move_features=move_feats,
        move_resources=move_res,
        budget=budget,
        depth=depth,
        theta_star=theta_star,
        lipschitz_L=0.0,
    )
    l_t = 0.05 * np.eye(d)
    p_cell = ((1, 0),)

    r_v11 = certify_commuting_cell_exchange(dag, 0, p_cell, theta_star, l_t, 1.0, mode="v11_dom")
    r_topq = certify_commuting_cell_exchange(dag, 0, p_cell, theta_star, l_t, 1.0, mode="v12_topq")
    r_lp = certify_commuting_cell_exchange(dag, 0, p_cell, theta_star, l_t, 1.0, mode="v12_lp")
    assert not r_v11.certified_all_cases and math.isinf(r_v11.upper_bound)
    assert r_topq.certified_all_cases and math.isfinite(r_topq.upper_bound)
    assert r_lp.certified_all_cases and r_lp.dual_verified and math.isfinite(r_lp.upper_bound)

    # Coupled 2-resource example where fractional LP strictly beats top-q!
    # Resource 0 & 1 are coupled: every move with high c_0 = 2 ALSO has c_1 = 2, while B_1 = 3 prevents
    # picking two high-c_0 moves (so fractional LP bounds U_0 <= 3, while top-q sums two c_0=2 moves -> U_0 = 4!).
    move_res2 = np.ones((6, 2, 2), dtype=np.float64)
    move_res2[0, 0] = [2.0, 0.5]  # target move a=(0,0) needs 2.0 of resource 0
    move_res2[2, 0] = [2.0, 2.0]
    move_res2[3, 0] = [2.0, 2.0]
    move_res2[4, 0] = [2.0, 2.0]
    budget2 = np.array([5.0, 3.5], dtype=np.float64)
    dag2 = ResourceConstrainedCommutingDAG(
        move_features=move_feats,
        move_resources=move_res2,
        budget=budget2,
        depth=3,
        theta_star=theta_star,
        lipschitz_L=0.0,
    )
    perm_s = [2, 3, 4, 5]
    env_topq = compute_top_q_capacity_envelope(dag2, ((1, 0),), perm_s, 2)
    env_lp = solve_fractional_capacity_envelope_lp(dag2, ((1, 0),), perm_s, 2)
    assert env_lp.dual_verified
    # top-q gets 1 + 2 + 2 = 5.0 on resource 0; fractional LP uses c_1 budget (rem 2.5) to get strictly < 5.0!
    assert env_topq.envelope_u[0] == pytest.approx(5.0)
    assert env_lp.envelope_u[0] < env_topq.envelope_u[0] - 0.4

    # Nested refinement monotonicity (Proposition v12-e-refinement): U*(Q') <= U*(Q) for Q' = Q U {m}
    env_child = solve_fractional_capacity_envelope_lp(dag2, ((1, 0), (5, 0)), [2, 3, 4], 1)
    assert env_child.dual_verified
    assert np.all(env_child.envelope_u <= env_lp.envelope_u + 1e-8)

    # Full end-to-end soundness check of composed B V12 + E V12 LP campaign on ResourceConstrainedCommutingDAG!
    res_plain = run_joint_cost_growing_campaign(
        dag,
        policy="joint_cost_cd_complete",
        epsilon=0.20,
        delta=0.05,
        obs_std=0.10,
        prior_lambda=0.5,
        ellipsoid_mode="credible",
        c_meas=1.0,
        c_exp=2.0,
        max_evaluations=200,
        max_expansions=400,
        seed=42,
    )
    res_sym = run_joint_cost_growing_campaign(
        dag,
        policy="joint_cost_cd_complete",
        symbolic_exchange_mode="v12_lp",
        epsilon=0.20,
        delta=0.05,
        obs_std=0.10,
        prior_lambda=0.5,
        ellipsoid_mode="credible",
        c_meas=1.0,
        c_exp=2.0,
        max_evaluations=200,
        max_expansions=400,
        seed=42,
    )
    assert res_plain.certified and not res_plain.false_certificate
    assert res_sym.certified and not res_sym.false_certificate
    assert res_sym.n_expansions <= res_plain.n_expansions
