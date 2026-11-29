"""Unit and mathematical-oracle tests for v37 (Exact DF Lower Bounds) & v38 (LOO-Calibrated Summed Tails)."""
from __future__ import annotations

import math

import numpy as np
import pytest
from scipy.linalg import cho_factor, cho_solve

from dagcert import (
    SearchDAG,
    SummedTailCertifier,
    SupportStructure,
    binary_kl,
    check_calibrated_summed_tail_stopping,
    check_summed_tail_stopping,
    compute_exact_df_lower_bounds,
    compute_gp_loo_diagnostics,
    kl_inf_nonparam_down,
    kl_inf_nonparam_up,
    protein_oracle_quadrature,
    select_eb_kernel_and_loo_posterior,
    solve_df_characteristic_time,
)


# =============================================================================
# 1. Surgical Addition 1 (v37): Exact Honda-Takemura KL_inf & DF Lower Bounds
# =============================================================================


def test_kl_inf_exact_on_bernoulli_and_strictly_larger_on_low_variance_uniform() -> None:
    """On Bernoulli(mu), nonparametric KL_inf^+ equals binary kl(mu, nu) to < 1e-11.

    On a low-variance Uniform[mu - h, mu + h] in [0, 1], KL_inf^+ strictly exceeds kl(mu, nu)
    because bounded low-variance distributions are easier to distinguish than Bernoulli.
    """
    pts_b = np.array([0.0, 1.0], dtype=np.float64)
    for mu, nu in ((0.15, 0.45), (0.30, 0.80), (0.50, 0.65), (0.05, 0.20)):
        wts_b = np.array([1.0 - mu, mu], dtype=np.float64)
        k_np = kl_inf_nonparam_up(pts_b, wts_b, mu, nu)
        k_bn = binary_kl(mu, nu)
        assert abs(k_np - k_bn) < 1e-10
        assert kl_inf_nonparam_up(pts_b, wts_b, mu, mu) == 0.0
        assert kl_inf_nonparam_up(pts_b, wts_b, mu, mu - 0.05) == 0.0

        # Downward symmetry: KL_inf^-(Bern(nu), mu) == kl(nu, mu)
        wts_b2 = np.array([1.0 - nu, nu], dtype=np.float64)
        k_dn = kl_inf_nonparam_down(pts_b, wts_b2, nu, mu)
        assert abs(k_dn - binary_kl(nu, mu)) < 1e-10

    # Low-variance uniform on [0.22, 0.38] (mu = 0.30, hw = 0.08): strictly higher KL_inf^+ than Bernoulli
    pts_u, wts_u = protein_oracle_quadrature(0.30, 0.0, 0.08)
    assert abs(float(np.sum(wts_u)) - 1.0) < 1e-12
    assert abs(float(np.dot(pts_u, wts_u)) - 0.30) < 1e-12
    k_u = kl_inf_nonparam_up(pts_u, wts_u, 0.30, 0.55)
    k_b = binary_kl(0.30, 0.55)
    assert k_u > 3.0 * k_b

    # 2-interval protein mixture quadrature preserves exact mean and total weight
    pts_m, wts_m = protein_oracle_quadrature(0.42, 0.35, 0.12)
    assert abs(float(np.sum(wts_m)) - 1.0) < 1e-12
    assert abs(float(np.dot(pts_m, wts_m)) - 0.42) < 1e-12


def test_df_characteristic_time_duality_and_multi_answer_hierarchy() -> None:
    """Kelley cutting-plane LP certifies primal-dual gap < 0.1%, T_PAC <= T_ver, and NP <= Bern."""
    # 3 overlapping root actions over 8 terminals:
    # Action 0 reaches {0, 1, 2, 3} (max=0.80); Action 1 reaches {0, 4, 5} (also eps-optimal, max=0.80);
    # Action 2 reaches {5, 6, 7} (suboptimal, max=0.55). Outsiders {6, 7} are common outsiders!
    dag = SearchDAG.from_supports([[0, 1, 2, 3], [0, 4, 5], [5, 6, 7]])
    ss = SupportStructure(dag)
    means = np.array([0.80, 0.60, 0.50, 0.45, 0.40, 0.55, 0.35, 0.30], dtype=np.float64)
    pts_list = []
    wts_list = []
    for mu in means:
        p, w = protein_oracle_quadrature(float(mu), 0.0, min(0.08, float(mu), 1.0 - float(mu)))
        pts_list.append(p)
        wts_list.append(w)
    act_vals = [float(np.max(means[sup])) for sup in ss.supports]
    opt_v = max(act_vals)
    regrets = [max(0.0, opt_v - av) for av in act_vals]

    # Single-action Kelley LP tightness check
    lb, ub, out_lb, n_it = solve_df_characteristic_time(
        set(int(x) for x in ss.supports[0]), means, pts_list, wts_list, epsilon=0.02, mode="nonparam"
    )
    assert n_it >= 1
    assert 0.0 < out_lb <= lb <= ub
    assert (ub - lb) / max(1e-12, lb) < 1e-3

    # Multi-answer lower bound hierarchy:
    # 0 < T_out_only <= T_ver_lb <= T_ver_ub; T_pac <= T_ver; NP <= Bernoulli
    res = compute_exact_df_lower_bounds(ss, means, pts_list, wts_list, regrets, epsilon=0.02, delta=0.05)
    assert res.n_eps_optimal_actions == 2
    assert res.n_common_outsiders == 2
    assert 0.0 < res.t_out_only_np_lb <= res.t_ver_np_lb <= res.t_ver_np_ub
    assert 0.0 < res.t_pac_np_lb <= res.t_ver_np_lb + 1e-6
    assert res.t_ver_np_lb < res.t_ver_bern_lb
    assert res.t_pac_np_lb < res.t_pac_bern_lb

    # Unique-answer instance (raise leaf 1 above leaf 0 -> only action 0 is eps-optimal): T_pac == T_ver!
    means_u = means.copy()
    means_u[1] = 0.88
    pts_u, wts_u = [], []
    for mu in means_u:
        p, w = protein_oracle_quadrature(float(mu), 0.0, min(0.08, float(mu), 1.0 - float(mu)))
        pts_u.append(p)
        wts_u.append(w)
    av_u = [float(np.max(means_u[sup])) for sup in ss.supports]
    reg_u = [max(0.0, max(av_u) - v) for v in av_u]
    res_u = compute_exact_df_lower_bounds(ss, means_u, pts_u, wts_u, reg_u, epsilon=0.02, delta=0.05)
    assert res_u.n_eps_optimal_actions == 1
    assert abs(res_u.t_pac_np_lb - res_u.t_ver_np_lb) < 1e-6
    assert abs(res_u.t_pac_bern_lb - res_u.t_ver_bern_lb) < 1e-6


# =============================================================================
# 2. Surgical Addition 2 (v38): Online LOO & EB-LOO Calibrated Summed Tails
# =============================================================================


def test_gp_loo_diagnostics_matches_bruteforce_leave_one_out() -> None:
    """Closed-form Rasmussen-Williams Eq. (5.12) LOO matches brute-force leave-one-arm-out exactly."""
    rng = np.random.default_rng(42)
    m = 16
    coords = rng.normal(size=(m, 3))
    sq_d = np.sum((coords[:, None, :] - coords[None, :, :]) ** 2, axis=2)
    kernel = 0.04 * np.exp(-sq_d / 2.5) + 0.002 * np.eye(m)
    obs_std = 0.08
    prior_mean = 0.45

    raw_cnt = np.zeros(m, dtype=np.int64)
    raw_sum = np.zeros(m, dtype=np.float64)
    obs_idx = np.array([0, 2, 3, 5, 7, 8, 10, 12, 13, 15], dtype=np.int64)
    counts = np.array([1, 3, 2, 5, 1, 4, 2, 1, 6, 3], dtype=np.int64)
    y_bar = prior_mean + rng.normal(0.0, 0.15, size=len(obs_idx))
    raw_cnt[obs_idx] = counts
    raw_sum[obs_idx] = counts * y_bar

    diag = compute_gp_loo_diagnostics(
        kernel, obs_std, raw_sum, raw_cnt, prior_mean=prior_mean, chi2_alpha=0.05, min_obs_arms=8
    )

    # Brute-force leave-one-arm-out predictive mean & variance for each i in obs_idx
    z_bf = []
    for k_pos, i in enumerate(obs_idx):
        others = np.delete(obs_idx, k_pos)
        o_cnt = raw_cnt[others].astype(np.float64)
        o_y = raw_sum[others] / o_cnt
        a_sub = kernel[np.ix_(others, others)] + np.diag((obs_std ** 2) / o_cnt)
        cf, lo = cho_factor(0.5 * (a_sub + a_sub.T) + 1e-11 * np.eye(len(others)))
        k_io = kernel[i, others]
        mu_minus_i = prior_mean + float(k_io @ cho_solve((cf, lo), o_y - prior_mean))
        var_minus_i = (
            float(kernel[i, i])
            - float(k_io @ cho_solve((cf, lo), k_io))
            + (obs_std ** 2) / float(raw_cnt[i])
        )
        z_bf.append((float(y_bar[k_pos]) - mu_minus_i) / math.sqrt(var_minus_i))

    z_arr = np.asarray(z_bf, dtype=np.float64)
    assert diag.n_obs_arms == len(obs_idx)
    assert abs(diag.mean_loo_z2 - float(np.mean(z_arr ** 2))) < 1e-8
    assert abs(diag.z_pos_max - max(0.0, float(np.max(z_arr)))) < 1e-8
    assert diag.tau_chi2 >= diag.tau_rms >= 1.0


def test_calibrated_summed_tail_spike_guard_and_eb_selection() -> None:
    """Spike guard blocks unvisited outsiders with margin <= z_pos_max and clears once visited."""
    dag = SearchDAG.from_supports([[0, 1, 2, 3], [2, 3, 4, 5], [4, 5, 6, 7]])
    ss = SupportStructure(dag)
    st_cert = SummedTailCertifier(ss, epsilon=0.02, delta=0.05)

    # Action 0 has retained winner leaf 0 (mean=0.80), outsider leaf 6 has mean=0.50, sd=0.08 -> u = (0.02+0.30)/0.08 = 4.0
    means = np.array([0.80, 0.55, 0.50, 0.45, 0.45, 0.45, 0.50, 0.40], dtype=np.float64)
    sigma_mat = np.diag([0.001, 0.002, 0.002, 0.002, 0.002, 0.002, 0.0064, 0.001])

    # Raw Summed Tails certifies action 0 (outsider 6 tail Phi(-4.0) ~ 3.2e-5 << 0.05)
    ok_raw, act_raw, _, _ = check_summed_tail_stopping(st_cert, means, sigma_mat)
    assert ok_raw and act_raw == 0

    # With leaf 6 UNVISITED (raw_cnt[6] == 0) and observed z_pos_max = 4.5 > u_6 = 4.0, spike guard MUST block!
    raw_cnt = np.array([5, 2, 2, 2, 2, 2, 0, 2], dtype=np.int64)
    ok_blk, _, _, _, blocked = check_calibrated_summed_tail_stopping(
        st_cert, means, sigma_mat, raw_cnt, tau=1.0, z_pos_max=4.5, use_spike_guard=True, min_obs_arms=6
    )
    assert (not ok_blk) and blocked

    # Once leaf 6 IS directly visited (raw_cnt[6] == 1), spike guard clears and certifies action 0!
    raw_cnt_vis = raw_cnt.copy()
    raw_cnt_vis[6] = 1
    ok_clr, act_clr, _, _, blocked_clr = check_calibrated_summed_tail_stopping(
        st_cert, means, sigma_mat, raw_cnt_vis, tau=1.0, z_pos_max=4.5, use_spike_guard=True, min_obs_arms=6
    )
    assert ok_clr and act_clr == 0 and (not blocked_clr)

    # EB kernel selection prefers the true generating kernel over a grossly under-scaled kernel
    rng = np.random.default_rng(7)
    m = 20
    k_true = 0.09 * np.eye(m)
    k_wrong = 0.001 * np.eye(m)
    y_obs = 0.5 + rng.normal(0.0, 0.30, size=m)
    cnt_eb = np.full(m, 3, dtype=np.int64)
    sum_eb = cnt_eb * y_obs
    m_eb, s_eb, d_eb = select_eb_kernel_and_loo_posterior(
        [("wrong_small", k_wrong), ("true_scale", k_true)],
        obs_std=0.05, raw_sum=sum_eb, raw_cnt=cnt_eb, min_obs_arms=8,
    )
    assert d_eb.selected_kernel_name == "true_scale"
    assert m_eb.shape == (m,) and s_eb.shape == (m, m)
    assert np.all(np.diag(s_eb) > 0.0)
