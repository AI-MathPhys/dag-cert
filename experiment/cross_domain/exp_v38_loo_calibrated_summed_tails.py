"""Experiment v38 (Surgical Addition 2 — App. O.5): Online LOO-Calibrated Summed-Tail Stopping.

Evaluates strictly leak-free online GP Leave-One-Out (LOO) and Empirical-Bayes + LOO calibrated
Summed-Tail stopping rules across ALL FOUR v33 benchmark families on identical paired seeds:
  1. Synthetic matched GP (n=100, eps=0.015, delta=0.05) — verifies low overhead & strict calibration
     when the working GP prior is well-specified.
  2. Measured GB1 (Dev 10 x 6 = 60 + strictly disjoint Conf 20 x 4 = 80 -> n=140 pooled) at BOTH
     primary eps=0.015 and the v33 misspecification hotspot eps=0.010 (delta=0.05).
  3. Measured TmTrpB (Dev 10 x 6 = 60 + disjoint Conf 11 x 6 = 66 -> n=126 pooled) at primary
     eps=0.015, delta=0.05 (directly testing the Adaptive LMA-CD & Tail-Coupled LMA-CD hotspots).
  4. Cached WorFBench (20 unique domain x base instances x 8 seeds = 160, eps=0.015, delta=0.05).

Stopping rules compared on EVERY paired trajectory (zero hyperparameter tuning on confirmation splits):
  - raw_st          : Uncalibrated working-GP Summed Tails (exact v33 baseline).
  - loo_rms_st      : Plug-in LOO RMS covariance inflation tau_rms = sqrt(max(1, mean(z_LOO^2))).
  - loo_chi2_st     : Exact 95% chi2-upper-CI LOO inflation tau_chi2 = sqrt(max(1, sum(z^2)/chi2_{n,0.05})).
  - loo_spike_st    : loo_chi2_st + unvisited-outsider LOO positive-spike guard (blocks if any
                      unvisited outsider raw_cnt[z] == 0 has uninflated margin <= max_i z_i^LOO).
  - eb_loo_st       : Online Type-II ML EB kernel selection (v8_1 36-kernel protein bank) + loo_chi2_st.
  - eb_loo_spike_st : eb_loo_st + unvisited-outsider LOO positive-spike guard.

Also records exact mechanistic residual-audit diagnostics (tau, z_pos_max, n_obs_arms, whether the
true global optimum leaf was ever visited at certification, and its true posterior z-deviation) to
expose BOTH what online LOO calibration fixes AND the fundamental observability boundary of isolated
unvisited epistatic spikes.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import lru_cache
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert import (
    AdaptiveProgressState,
    JointEllipsoidCertifier,
    SharedGaussianPosterior,
    SummedTailCertifier,
    SupportStructure,
    check_calibrated_summed_tail_stopping,
    check_summed_tail_stopping,
    compute_gp_loo_diagnostics,
    contrast_rank_of_kernel,
    select_adaptive_ma_query,
    select_eb_kernel_and_loo_posterior,
    select_gp_arm_with_beta,
    select_tail_coupled_adaptive_lma_query,
)
from dagcert.benchmarks import WorFBenchWorkflowProblem, hamming_workflow_kernel
from experiment.agentic_workflows.exp_v15_worfbench_7method import (
    LENGTHSCALE as WB_ELL,
    NUGGET_FRAC as WB_NUG,
    OBS_STD as WB_OBS,
    PRIOR_MEAN as WB_PM,
    PRIOR_SCALE as WB_PS,
    _parse_workflow_config,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)
from experiment.cross_domain.exp_v32_df_localized_validation import disjoint_gb1_conf_20_templates
from experiment.cross_domain.exp_v33_unified_accuracy_reliability import (
    _ClippedGaussianOracle,
    _make_synthetic_gp_problem,
)
from experiment.protein_engineering.exp_calibrated_proteins import (
    _build_protein_candidate_kernels,
)
from experiment.protein_engineering.exp_matched_bed_vs_kg import _bayes_check_schedule
from experiment.protein_engineering.exp_real_world_applications import (
    GB1_TEMPLATES as ORIG_GB1_TEMPLATES,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
)
from experiment.protein_engineering.exp_real_world_validation import TRPB_TEMPLATES
from experiment.protein_engineering.exp_v15_protein_7method import _load_protein_problem

DEST = ROOT / "results/bayesian_ucd_v1/v38_loo_calibrated_summed_tails"
DELTA = 0.05
BASE_RULES: tuple[str, ...] = ("raw_st", "loo_rms_st", "loo_chi2_st", "loo_spike_st")
PROT_EXTRA_RULES: tuple[str, ...] = ("eb_loo_st", "eb_loo_spike_st")


@lru_cache(maxsize=64)
def _cached_protein_bundle(landscape: str, seq: str) -> tuple:
    prob, ss, l2a, kernel, pm, obs_s, regrets, _, _, r_rank, _ = _load_protein_problem(landscape, seq)
    seqs_leaf = [prob.variant_of_leaf[lf] for lf in ss.leaves]
    cands = _build_protein_candidate_kernels(seqs_leaf)
    true_means = np.array([float(prob.means[lf]) for lf in ss.leaves], dtype=np.float64)
    return prob, ss, l2a, kernel, pm, obs_s, regrets, true_means, r_rank, cands


@lru_cache(maxsize=32)
def _cached_worfbench_bundle(dom: str, bname: str, bcfg: tuple, bmax: int) -> tuple:
    prob = WorFBenchWorkflowProblem(domain=dom, base_config=bcfg, max_upgrades=bmax)
    g = prob.graph
    ss = SupportStructure(g)
    vals = g.optimal_values(prob.means)
    opt_mu = float(vals[g.root])
    regrets = [max(0.0, opt_mu - float(vals[c])) for c in g.children[g.root]]
    cfgs = [_parse_workflow_config(prob.leaf_workflow_name[lf]) for lf in ss.leaves]
    kernel = hamming_workflow_kernel(cfgs, WB_PS, WB_ELL, WB_NUG)
    r_rank = contrast_rank_of_kernel(kernel)
    l2a: list[list[int]] = [[] for _ in range(ss.m)]
    for a, sup in enumerate(ss.supports):
        for i in sup:
            l2a[int(i)].append(a)
    true_means = np.array([float(prob.means[lf]) for lf in ss.leaves], dtype=np.float64)
    return prob, ss, l2a, kernel, WB_PM, WB_OBS, regrets, true_means, r_rank


def _run_coupled_loo_trajectory(
    *,
    benchmark: str,
    split: str,
    template_id: str,
    ss: SupportStructure,
    l2a: list[list[int]],
    kernel: np.ndarray,
    prior_m: float,
    obs_s: float,
    oracle: Any,
    regrets: list[float],
    true_means: np.ndarray,
    r_rank: int,
    policy: str,
    eps_targets: tuple[float, ...],
    drive_eps: float,
    cap: int,
    seed: int,
    kernel_candidates: list[tuple[str, np.ndarray]] | None = None,
) -> list[dict[str, Any]]:
    """Run one coupled GP trajectory and evaluate all LOO/EB-LOO Summed-Tail stopping rules."""
    m = ss.m
    leaves = ss.leaves
    opt_leaf = int(np.argmax(true_means))
    n_min_arm = min(24, max(8, int(math.ceil(0.25 * m))))

    post = SharedGaussianPosterior(kernel, prior_m, obs_s, delta=DELTA, contrast_rank=r_rank)
    beta_drive = float(post.beta())
    ell_drive = JointEllipsoidCertifier(ss, epsilon=drive_eps, solver="colgen_lazy", exact_linear_mean=False)
    st_drive = SummedTailCertifier(
        ss, epsilon=drive_eps, delta=DELTA, max_pool=24, max_qp_outsiders=20, optimize_qp=True, check_singular=False
    )
    st_by_e = {
        e: SummedTailCertifier(
            ss, epsilon=e, delta=DELTA, max_pool=24, max_qp_outsiders=20, optimize_qp=True, check_singular=False
        )
        for e in eps_targets
    }
    pstate = AdaptiveProgressState()
    acq_rng = np.random.default_rng((int(seed) * 1000003 + (hash(policy) & 0xFFFF) * 9176) & 0xFFFFFFFFFFFFFFFF)

    rules = BASE_RULES + (PROT_EXTRA_RULES if kernel_candidates is not None else ())
    rec: dict[tuple[float, str], dict[str, Any] | None] = {(e, r): None for e in eps_targets for r in rules}
    cert_t: dict[str, float] = {r: 0.0 for r in rules}
    spike_blocks: dict[tuple[float, str], int] = {(e, r): 0 for e in eps_targets for r in rules}
    raw_sum = np.zeros(m, dtype=np.float64)
    raw_cnt = np.zeros(m, dtype=np.int64)
    acq_s = 0.0

    def _opt_z(mean_vec: np.ndarray, sig_mat: np.ndarray) -> float:
        sd_opt = math.sqrt(max(1e-12, float(sig_mat[opt_leaf, opt_leaf])))
        return float((float(true_means[opt_leaf]) - float(mean_vec[opt_leaf])) / sd_opt)

    def _pack(
        e: float,
        rname: str,
        steps: int,
        ok: bool,
        act: int,
        tau_val: float,
        z_pmax: float,
        mean_z2: float,
        mean_vec: np.ndarray,
        sig_mat: np.ndarray,
    ) -> dict[str, Any]:
        tr = float(regrets[act])
        return dict(
            benchmark=benchmark,
            split=split,
            template_id=template_id,
            seed=int(seed),
            epsilon=float(e),
            delta=float(DELTA),
            acquisition=policy,
            stopping_rule=rname,
            n_evaluations=int(steps) if ok else int(cap),
            certified=bool(ok),
            recommended_root=int(act),
            true_root_regret=round(tr, 6),
            false_certificate=bool(ok and tr > float(e) + 1e-12),
            tau_at_stop=round(float(tau_val), 4),
            mean_loo_z2_at_stop=round(float(mean_z2), 4),
            z_pos_max_at_stop=round(float(z_pmax), 4),
            n_obs_arms_at_stop=int(np.count_nonzero(raw_cnt > 0)),
            spike_guard_blocks=int(spike_blocks[(e, rname)]),
            opt_leaf_visited=bool(raw_cnt[opt_leaf] > 0),
            opt_leaf_true_z=round(_opt_z(mean_vec, sig_mat), 3),
            acq_time_s=round(acq_s, 5),
            cert_time_s=round(cert_t[rname], 5),
            total_runtime_s=round(acq_s + cert_t[rname], 5),
        )

    last_diag = compute_gp_loo_diagnostics(kernel, obs_s, raw_sum, raw_cnt, prior_mean=prior_m, min_obs_arms=n_min_arm)
    last_eb_bundle: tuple[np.ndarray, np.ndarray, Any] | None = None
    eb_active_cand: tuple[str, np.ndarray] | None = None
    eb_last_select_n_obs = 0

    for step in range(1, cap + 1):
        t_done = step - 1
        do_check = (t_done > 0) and (
            _bayes_check_schedule(t_done, cap) if m >= 100 else (t_done <= 40 or t_done % 10 == 0 or t_done == cap)
        )
        if do_check:
            # 1. Raw Summed Tails (exact v33 baseline)
            for e in eps_targets:
                if rec[(e, "raw_st")] is None:
                    tc0 = time.perf_counter()
                    ok, act, _, _ = check_summed_tail_stopping(st_by_e[e], post.mean, post.sigma_mat)
                    cert_t["raw_st"] += time.perf_counter() - tc0
                    if ok:
                        rec[(e, "raw_st")] = _pack(e, "raw_st", t_done, True, act, 1.0, 0.0, 1.0, post.mean, post.sigma_mat)

            n_obs = int(np.count_nonzero(raw_cnt > 0))
            if n_obs >= n_min_arm:
                # 2. Working-kernel LOO rules
                need_loo = any(
                    rec[(e, rn)] is None for e in eps_targets for rn in ("loo_rms_st", "loo_chi2_st", "loo_spike_st")
                )
                if need_loo:
                    td0 = time.perf_counter()
                    diag_w = compute_gp_loo_diagnostics(
                        kernel, obs_s, raw_sum, raw_cnt, prior_mean=prior_m, chi2_alpha=0.05, min_obs_arms=n_min_arm
                    )
                    dt_diag = time.perf_counter() - td0
                    last_diag = diag_w
                    for e in eps_targets:
                        if rec[(e, "loo_rms_st")] is None:
                            tc0 = time.perf_counter()
                            ok, act, _, _, _ = check_calibrated_summed_tail_stopping(
                                st_by_e[e], post.mean, post.sigma_mat, raw_cnt,
                                tau=diag_w.tau_rms, use_spike_guard=False, min_obs_arms=n_min_arm,
                            )
                            cert_t["loo_rms_st"] += dt_diag + (time.perf_counter() - tc0)
                            if ok:
                                rec[(e, "loo_rms_st")] = _pack(
                                    e, "loo_rms_st", t_done, True, act,
                                    diag_w.tau_rms, diag_w.z_pos_max, diag_w.mean_loo_z2, post.mean, post.sigma_mat,
                                )
                        if rec[(e, "loo_chi2_st")] is None:
                            tc0 = time.perf_counter()
                            ok, act, _, _, _ = check_calibrated_summed_tail_stopping(
                                st_by_e[e], post.mean, post.sigma_mat, raw_cnt,
                                tau=diag_w.tau_chi2, use_spike_guard=False, min_obs_arms=n_min_arm,
                            )
                            cert_t["loo_chi2_st"] += dt_diag + (time.perf_counter() - tc0)
                            if ok:
                                rec[(e, "loo_chi2_st")] = _pack(
                                    e, "loo_chi2_st", t_done, True, act,
                                    diag_w.tau_chi2, diag_w.z_pos_max, diag_w.mean_loo_z2, post.mean, post.sigma_mat,
                                )
                        if rec[(e, "loo_spike_st")] is None:
                            tc0 = time.perf_counter()
                            ok, act, _, _, blk = check_calibrated_summed_tail_stopping(
                                st_by_e[e], post.mean, post.sigma_mat, raw_cnt,
                                tau=diag_w.tau_chi2, z_pos_max=diag_w.z_pos_max,
                                use_spike_guard=True, min_obs_arms=n_min_arm,
                            )
                            cert_t["loo_spike_st"] += dt_diag + (time.perf_counter() - tc0)
                            if blk:
                                spike_blocks[(e, "loo_spike_st")] += 1
                            if ok:
                                rec[(e, "loo_spike_st")] = _pack(
                                    e, "loo_spike_st", t_done, True, act,
                                    diag_w.tau_chi2, diag_w.z_pos_max, diag_w.mean_loo_z2, post.mean, post.sigma_mat,
                                )

                # 3. Online Empirical-Bayes Type-II ML + LOO rules (protein kernel bank; geometric kernel refresh)
                if kernel_candidates is not None:
                    need_eb = any(
                        rec[(e, rn)] is None for e in eps_targets for rn in ("eb_loo_st", "eb_loo_spike_st")
                    )
                    if need_eb:
                        te0 = time.perf_counter()
                        if eb_active_cand is None or n_obs >= int(math.ceil(1.25 * eb_last_select_n_obs)):
                            m_eb, s_eb, diag_eb = select_eb_kernel_and_loo_posterior(
                                kernel_candidates, obs_s, raw_sum, raw_cnt, chi2_alpha=0.05, min_obs_arms=n_min_arm
                            )
                            eb_last_select_n_obs = n_obs
                            eb_active_cand = next(
                                (c for c in kernel_candidates if c[0] == diag_eb.selected_kernel_name),
                                kernel_candidates[0],
                            )
                        else:
                            m_eb, s_eb, diag_eb = select_eb_kernel_and_loo_posterior(
                                [eb_active_cand], obs_s, raw_sum, raw_cnt, chi2_alpha=0.05, min_obs_arms=n_min_arm
                            )
                        dt_eb = time.perf_counter() - te0
                        last_eb_bundle = (m_eb, s_eb, diag_eb)
                        for e in eps_targets:
                            if rec[(e, "eb_loo_st")] is None:
                                tc0 = time.perf_counter()
                                ok, act, _, _, _ = check_calibrated_summed_tail_stopping(
                                    st_by_e[e], m_eb, s_eb, raw_cnt,
                                    tau=diag_eb.tau_chi2, use_spike_guard=False, min_obs_arms=n_min_arm,
                                )
                                cert_t["eb_loo_st"] += dt_eb + (time.perf_counter() - tc0)
                                if ok:
                                    rec[(e, "eb_loo_st")] = _pack(
                                        e, "eb_loo_st", t_done, True, act,
                                        diag_eb.tau_chi2, diag_eb.z_pos_max, diag_eb.mean_loo_z2, m_eb, s_eb,
                                    )
                            if rec[(e, "eb_loo_spike_st")] is None:
                                tc0 = time.perf_counter()
                                ok, act, _, _, blk = check_calibrated_summed_tail_stopping(
                                    st_by_e[e], m_eb, s_eb, raw_cnt,
                                    tau=diag_eb.tau_chi2, z_pos_max=diag_eb.z_pos_max,
                                    use_spike_guard=True, min_obs_arms=n_min_arm,
                                )
                                cert_t["eb_loo_spike_st"] += dt_eb + (time.perf_counter() - tc0)
                                if blk:
                                    spike_blocks[(e, "eb_loo_spike_st")] += 1
                                if ok:
                                    rec[(e, "eb_loo_spike_st")] = _pack(
                                        e, "eb_loo_spike_st", t_done, True, act,
                                        diag_eb.tau_chi2, diag_eb.z_pos_max, diag_eb.mean_loo_z2, m_eb, s_eb,
                                    )

        if all(v is not None for v in rec.values()):
            break

        ta0 = time.perf_counter()
        if policy == "adaptive_lma_cd":
            arm = int(
                select_adaptive_ma_query(
                    supports=ss, leaf_to_actions=l2a, posterior=post, certifier=ell_drive,
                    beta=beta_drive, epsilon=drive_eps, step_idx=t_done, objective="lma_cubic",
                    gamma=0.75, kappa_scale=0.5, gate_mode="credit", credit_cap=4.0,
                    progress_state=pstate, cd_stop_if_above_eps=True, cached_root_cert=None,
                    root_selection_mode="mean_tiebreak", use_cpp=True,
                ).arm
            )
        elif policy == "tail_coupled_lma_cd":
            arm = int(
                select_tail_coupled_adaptive_lma_query(
                    supports=ss, leaf_to_actions=l2a, posterior=post, st_certifier=st_drive,
                    delta=DELTA, epsilon=drive_eps, step_idx=t_done, gamma=0.75,
                    credit_cap=4.0, progress_state=pstate, use_cpp=True,
                ).arm
            )
        else:
            arm = int(
                select_gp_arm_with_beta(
                    policy, ss, l2a, post, ell_drive, beta_drive, drive_eps,
                    step=step, delta=DELTA, rng=acq_rng, use_cpp=True,
                )
            )
        acq_s += time.perf_counter() - ta0
        y_val = float(oracle.sample(leaves[arm]))
        post.observe(arm, y_val)
        raw_sum[arm] += y_val
        raw_cnt[arm] += 1

    # Finalize any censored rules at cap
    emp_act = int(max(range(ss.k), key=lambda a: (float(np.max(post.mean[ss.supports[a]])), -a)))
    rows: list[dict[str, Any]] = []
    for e in eps_targets:
        for rname in rules:
            if rec[(e, rname)] is not None:
                rows.append(rec[(e, rname)])  # type: ignore[arg-type]
            else:
                if rname in ("eb_loo_st", "eb_loo_spike_st") and last_eb_bundle is not None:
                    m_u, s_u, d_u = last_eb_bundle
                    act_u = int(max(range(ss.k), key=lambda a: (float(np.max(m_u[ss.supports[a]])), -a)))
                    rows.append(_pack(e, rname, cap, False, act_u, d_u.tau_chi2, d_u.z_pos_max, d_u.mean_loo_z2, m_u, s_u))
                else:
                    tau_u = 1.0 if rname == "raw_st" else (last_diag.tau_rms if rname == "loo_rms_st" else last_diag.tau_chi2)
                    rows.append(
                        _pack(e, rname, cap, False, emp_act, tau_u, last_diag.z_pos_max, last_diag.mean_loo_z2, post.mean, post.sigma_mat)
                    )
    return rows


def _worker_v38(task: tuple) -> list[dict[str, Any]]:
    benchmark, split, tmpl_spec, seeds, cap, only_policies = task
    rows: list[dict[str, Any]] = []

    for seed in seeds:
        cands = None
        if benchmark == "synthetic_gp":
            _, ss, l2a, kernel, pm, obs_s, regrets, true_m, r_rank = _make_synthetic_gp_problem(seed)
            tmpl_id = f"syn_{seed}"
            make_oracle = lambda s=seed, tm=true_m, lti=ss.leaf_to_idx, os_=obs_s: _ClippedGaussianOracle(tm, lti, os_, s * 997 + 13)
            acqs = ("kg", "cd_joint", "adaptive_lma_cd", "tail_coupled_lma_cd")
            eps_list = (0.015,)
        elif benchmark in ("gb1", "trpb"):
            prob, ss, l2a, kernel, pm, obs_s, regrets, true_m, r_rank, cands = _cached_protein_bundle(benchmark, str(tmpl_spec))
            tmpl_id = str(tmpl_spec)
            make_oracle = lambda s=seed, p=prob: p.oracle(s)
            acqs = ("kg", "cd_joint", "adaptive_lma_cd", "tail_coupled_lma_cd")
            eps_list = (0.015, 0.010) if benchmark == "gb1" else (0.015,)
        else:
            dom, bname, bcfg, bmax = tmpl_spec
            prob, ss, l2a, kernel, pm, obs_s, regrets, true_m, r_rank = _cached_worfbench_bundle(dom, bname, bcfg, bmax)
            tmpl_id = f"{dom}__{bname}"
            make_oracle = lambda s=seed, p=prob: p.oracle(s)
            acqs = ("kg", "gp_root_info", "adaptive_lma_cd", "tail_coupled_lma_cd")
            eps_list = (0.015,)

        run_acqs = acqs if only_policies is None else tuple(only_policies)
        for pol in run_acqs:
            if pol == "kg":
                # KG is completely independent of eps -> single pass evaluates ALL eps_list simultaneously!
                rows.extend(
                    _run_coupled_loo_trajectory(
                        benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                        prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, true_means=true_m,
                        r_rank=r_rank, policy="kg", eps_targets=eps_list, drive_eps=eps_list[0], cap=cap,
                        seed=seed, kernel_candidates=cands,
                    )
                )
            else:
                for e_val in eps_list:
                    rows.extend(
                        _run_coupled_loo_trajectory(
                            benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                            prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, true_means=true_m,
                            r_rank=r_rank, policy=pol, eps_targets=(e_val,), drive_eps=e_val, cap=cap,
                            seed=seed, kernel_candidates=cands,
                        )
                    )
    return rows


def _summarize_v38(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {"cells": {}, "pooled": {}, "false_cert_mechanism": {}}

    def _agg(g: pd.DataFrame) -> dict[str, Any]:
        ev = g["n_evaluations"].to_numpy(dtype=np.float64)
        m_ev, lo_ev, hi_ev = _boot_mean_ci(ev, rng.integers(0, len(ev), size=(2000, len(ev))))
        n_fc = int(g["false_certificate"].sum())
        fc_lo, fc_hi = cp_two_sided_95(n_fc, len(g))
        fc_sub = g[g["false_certificate"]]
        unvis_fc = int((~fc_sub["opt_leaf_visited"]).sum()) if len(fc_sub) > 0 else 0
        return dict(
            n=int(len(g)),
            n_templates=int(g["template_id"].nunique()),
            mean_evals=round(m_ev, 1),
            median_evals=round(float(np.median(ev)), 1),
            ci95=[round(lo_ev, 1), round(hi_ev, 1)],
            cert_rate=round(float(g["certified"].mean()), 4),
            emp_error=round(float(n_fc) / len(g), 5),
            false_cert_count=n_fc,
            unvisited_opt_fc_count=unvis_fc,
            emp_error_cp95=[round(fc_lo, 5), round(fc_hi, 5)],
            mean_tau=round(float(g["tau_at_stop"].mean()), 3),
            mean_loo_z2=round(float(g["mean_loo_z2_at_stop"].mean()), 3),
            mean_z_pos_max=round(float(g["z_pos_max_at_stop"].mean()), 3),
            mean_spike_blocks=round(float(g["spike_guard_blocks"].mean()), 2),
            mean_runtime_s=round(float(g["total_runtime_s"].mean()), 3),
        )

    for (bm, sp, e_val, acq, sr), g in df.groupby(["benchmark", "split", "epsilon", "acquisition", "stopping_rule"]):
        out["cells"][f"{bm}__{sp}__e{e_val:.3f}__{acq}__{sr}"] = _agg(g)

    for (bm, e_val, acq, sr), g in df.groupby(["benchmark", "epsilon", "acquisition", "stopping_rule"]):
        out["pooled"][f"{bm}__e{e_val:.3f}__{acq}__{sr}"] = _agg(g)

    # Global false-certificate mechanism summary across proteins
    prot_fc = df[df["benchmark"].isin(["gb1", "trpb"]) & df["false_certificate"]]
    for (bm, sr), g in prot_fc.groupby(["benchmark", "stopping_rule"]):
        out["false_cert_mechanism"][f"{bm}__{sr}"] = dict(
            total_fc=int(len(g)),
            unvisited_opt_fc=int((~g["opt_leaf_visited"]).sum()),
            unvisited_opt_share_pct=round(100.0 * float((~g["opt_leaf_visited"]).mean()), 1),
            median_opt_true_z=round(float(g["opt_leaf_true_z"].median()), 2),
            max_opt_true_z=round(float(g["opt_leaf_true_z"].max()), 2),
            median_tau_at_fc=round(float(g["tau_at_stop"].median()), 3),
            median_z_pmax_at_fc=round(float(g["z_pos_max_at_stop"].median()), 2),
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v38: Online LOO-Calibrated Summed-Tail Stopping")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []

    if args.smoke:
        tasks.append(("synthetic_gp", "all", None, [600001, 600002], 1200, None))
        tasks.append(("gb1", "dev", ORIG_GB1_TEMPLATES[0], [801001, 801002], 2500, None))
        tasks.append(("trpb", "dev", TRPB_TEMPLATES[0], [802001, 802002], 2500, None))
        bname, bcfg, bmax = WORFBENCH_BASES[0]
        tasks.append(("worfbench", "all", (WORFBENCH_DOMAINS[0], bname, bcfg, bmax), [780001, 780002], 1500, None))
    else:
        # 1. Synthetic matched GP: n=100 paired campaigns (chunks of 5)
        for st in range(0, 100, 5):
            tasks.append(("synthetic_gp", "all", None, list(range(600001 + st, 600001 + st + 5)), 3000, None))
        # 2. GB1 Dev 10 x 6 = 60 + strictly disjoint Conf 20 x 4 = 80 -> n=140 pooled
        #    Split (fast policies) vs (adaptive_lma_cd) vs (cd_joint) per seed for balanced parallelism!
        for split_lbl, seqs_g, seed_rng in (
            ("dev", ORIG_GB1_TEMPLATES, range(801001, 801007)),
            ("conf", disjoint_gb1_conf_20_templates(), range(801001, 801005)),
        ):
            for seq in seqs_g:
                for s in seed_rng:
                    tasks.append(("gb1", split_lbl, seq, [s], 3500, ("kg", "tail_coupled_lma_cd")))
                    tasks.append(("gb1", split_lbl, seq, [s], 3500, ("adaptive_lma_cd",)))
                    tasks.append(("gb1", split_lbl, seq, [s], 3500, ("cd_joint",)))
        # 3. TmTrpB Dev 10 x 6 = 60 + disjoint Conf 11 x 6 = 66 -> n=126 pooled
        for split_lbl, seqs_t in (("dev", TRPB_TEMPLATES[:10]), ("conf", TRPB_TEMPLATES[10:])):
            for seq in seqs_t:
                for s in range(802001, 802007):
                    tasks.append(("trpb", split_lbl, seq, [s], 3500, ("kg", "tail_coupled_lma_cd")))
                    tasks.append(("trpb", split_lbl, seq, [s], 3500, ("adaptive_lma_cd", "cd_joint")))
        # 4. Cached WorFBench: 20 unique domain x base instances x 8 seeds = 160 (chunks of 4)
        for dom in WORFBENCH_DOMAINS:
            for bname, bcfg, bmax in WORFBENCH_BASES:
                tasks.append(("worfbench", "all", (dom, bname, bcfg, bmax), [780001, 780002, 780003, 780004], 3000, None))
                tasks.append(("worfbench", "all", (dom, bname, bcfg, bmax), [780005, 780006, 780007, 780008], 3000, None))

    rows: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks:
            rows.extend(_worker_v38(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_worker_v38, tk) for tk in tasks]
            for f in as_completed(futs):
                rows.extend(f.result())

    df = pd.DataFrame(rows).sort_values(
        ["benchmark", "split", "epsilon", "acquisition", "stopping_rule", "template_id", "seed"]
    ).reset_index(drop=True)
    summary = _summarize_v38(df)
    summary["meta"] = dict(
        suite="v38_loo_calibrated_summed_tails",
        git_commit=git_commit_hash(ROOT),
        n_rows=int(len(df)),
        runtime_s=round(time.perf_counter() - t0, 2),
        smoke=bool(args.smoke),
    )

    df.to_parquet(args.out_dir / "v38_loo_calibrated_summed_tails.parquet", index=False)
    df.to_csv(args.out_dir / "v38_loo_calibrated_summed_tails.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v38_loo_calibrated_summed_tails",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/cross_domain/exp_v38_loo_calibrated_summed_tails.py"},
    )

    print(f"[v38] Done {len(df)} rows in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for key in sorted(summary["pooled"].keys()):
        d = summary["pooled"][key]
        print(
            f"  {key:52s} | evals={d['mean_evals']:6.1f} cert={100*d['cert_rate']:5.1f}% "
            f"err={100*d['emp_error']:5.2f}% (unvis={d['unvisited_opt_fc_count']}/{d['false_cert_count']}) "
            f"tau={d['mean_tau']:.2f} zmax={d['mean_z_pos_max']:.2f}"
        )


if __name__ == "__main__":
    main()
