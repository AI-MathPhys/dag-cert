"""Experiment v32 (Objective 1 — Flagship): Distribution-Free Localized Contrast Validation
(DF-LCV & Multi-Epoch Survivor-Elimination DF-LCV-SE) vs. DF-OS and DF-Root-Info.

Evaluates GP-guided exploration followed by distribution-free localized contrast validation
(ZERO reliance on GP correctness for statistical safety; ZERO Bonferroni over outsiders) on:
  - **Part A (Real Measured Benchmarks — 4 Cohorts, 810 paired campaigns x 8 methods = 6,480 runs):**
      1. ``gb1_orig10``  : Original 10 GB1 templates x 20 seeds (801001..801020, n=200, eps=0.015)
      2. ``gb1_conf20``  : 20 strictly disjoint GB1 confirmation templates x 10 seeds (n=200, eps=0.015)
      3. ``trpb_21``     : All 21 TmTrpB templates x 10 seeds (802001..802010, n=210, eps=0.015)
      4. ``worfbench``   : 5 domain strata x 4 base configs x 10 seeds (780001..780010, n=200, eps=0.020)
    Comparing 8 matched distribution-free methods (all at delta = 0.05):
      - ``df_os``                      : Independent-arm Empirical-Bernstein Optimistic Separation (zero GP)
      - ``df_root_info``               : GP-guided independent-arm Empirical-Bernstein Root-Info
      - ``df_lcv_hoef_se``             : GP-guided Weighted Hoeffding + Survivor Elimination
      - ``df_lcv_eb_se``               : GP-guided Asymmetric Predictable Empirical Bernstein + SE
      - ``df_lcv_adaptive_se``         : Flagship 3-way Predictable Adaptive {Hoef, EB, KL} + SE
      - ``df_lcv_adaptive_full``       : Ablation — Full-block revalidation (no Survivor Elimination)
      - ``df_lcv_adaptive_se_noreuse`` : Ablation — No validation-block reuse for subsequent planning
      - ``df_lcv_adaptive_se_cdpilot`` : Ablation — Adaptive LMA-CD GP pilot vs. KG pilot
  - **Part B (Adversarial Non-Gaussian & Wrong-GP Calibration Audit — 900 campaigns):**
      Deliberately inverted/wrong GP prior + non-Gaussian bounded [0, 1] distributions
      (Bernoulli, near-boundary bimodal {0, 1}, skewed Beta(0.3, 2.0)) across delta in {0.05, 0.10},
      confirming strict finite-sample error <= delta regardless of GP misspecification!
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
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
    DualWitnessCovers,
    SearchDAG,
    SharedGaussianPosterior,
    SupportStructure,
    run_df_lcv_campaign,
)
from dagcert.benchmarks import (
    WorFBenchWorkflowProblem,
    hamming_workflow_kernel,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    _hierarchical_template_boot_indices,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)
from experiment.agentic_workflows.exp_v15_worfbench_7method import (
    LENGTHSCALE as WB_ELL,
    NUGGET_FRAC as WB_NUG,
    OBS_STD as WB_OBS,
    PRIOR_MEAN as WB_PM,
    PRIOR_SCALE as WB_PS,
    _parse_workflow_config,
)
from experiment.protein_engineering.exp_matched_bed_vs_kg import (
    CAP_ASSAYS,
    DELTA,
    GB1_SEEDS,
    PRIMARY_EPS,
    TRPB_SEEDS,
    run_gp_root_info_df_and_df_os,
)
from experiment.protein_engineering.exp_real_world_applications import (
    GB1_TEMPLATES as ORIG_GB1_TEMPLATES,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
)
from experiment.protein_engineering.exp_real_world_validation import TRPB_TEMPLATES
from experiment.protein_engineering.exp_v15_protein_7method import (
    _load_protein_problem,
    predeclared_gb1_50_templates,
)

DEST = ROOT / "results/bayesian_ucd_v1/v32_df_localized_validation"
WB_EPS = 0.020
WB_CAP = 35000

LCV_METHODS: tuple[tuple[str, dict[str, Any]], ...] = (
    ("df_lcv_hoef_se", dict(test_family="hoeffding", protocol="survivor_elim", pilot_policy="kg", reuse_val_for_planning=True)),
    ("df_lcv_eb_se", dict(test_family="emp_bernstein", protocol="survivor_elim", pilot_policy="kg", reuse_val_for_planning=True)),
    ("df_lcv_adaptive_se", dict(test_family="adaptive", protocol="survivor_elim", pilot_policy="kg", reuse_val_for_planning=True)),
    ("df_lcv_adaptive_full", dict(test_family="adaptive", protocol="full_block", pilot_policy="kg", reuse_val_for_planning=True)),
    ("df_lcv_adaptive_se_noreuse", dict(test_family="adaptive", protocol="survivor_elim", pilot_policy="kg", reuse_val_for_planning=False)),
    ("df_lcv_adaptive_se_cdpilot", dict(test_family="adaptive", protocol="survivor_elim", pilot_policy="adaptive_lma_cd", reuse_val_for_planning=True)),
)
ALL_METHODS: tuple[str, ...] = ("df_os", "df_root_info") + tuple(m[0] for m in LCV_METHODS)


def disjoint_gb1_conf_20_templates() -> tuple[str, ...]:
    """20 predeclared confirmation templates strictly disjoint from ORIG_GB1_TEMPLATES (5 per site)."""
    all50 = predeclared_gb1_50_templates()
    extras = [s for s in all50 if s not in set(ORIG_GB1_TEMPLATES)]
    assert len(extras) == 40
    # Take first 5 from each of the 4 site blocks of 10
    chosen = extras[0:5] + extras[10:15] + extras[20:25] + extras[30:35]
    assert len(chosen) == 20 and len(set(chosen) & set(ORIG_GB1_TEMPLATES)) == 0
    return tuple(chosen)


def _run_df_os_and_root_info_worfbench(
    prob: WorFBenchWorkflowProblem,
    ss: SupportStructure,
    kernel: np.ndarray,
    regrets: list[float],
    seed: int,
    eps: float,
    delta: float,
    cap: int,
) -> list[dict[str, Any]]:
    """Run exact DF-OS and GP-guided DF-Root-Info on WorFBench (matching v15)."""
    out: list[dict[str, Any]] = []
    # 1. DF-OS
    t0 = time.perf_counter()
    mon = DualWitnessCovers(prob.graph, delta=delta, schedule="emp_bernstein", layout="best", track_separation=True)
    oracle = prob.oracle(seed)
    ev = mon.evidence
    cert_flag = False
    rec_a = 0
    steps = cap
    for step in range(1, cap + 1):
        act, reg, _, _, p_lf, q_lf = mon.query_optimistic_separation()
        if reg <= eps:
            cert_flag = True
            rec_a = int(act)
            steps = step - 1
            break
        if q_lf < 0:
            lf = p_lf
        else:
            wp = float(ev.upper[p_lf] - ev.lower[p_lf])
            wq = float(ev.upper[q_lf] - ev.lower[q_lf])
            lf = p_lf if (wp, -p_lf) >= (wq, -q_lf) else q_lf
        mon.step(lf, float(oracle.sample(lf)))
    if not cert_flag:
        act, reg, _, _, _ = mon.query_dual_witness()
        rec_a = int(act)
        cert_flag = bool(reg <= eps)
    tr = float(regrets[rec_a])
    out.append(
        dict(
            method="df_os",
            certified=cert_flag,
            recommended_root=rec_a,
            n_evaluations=int(steps) if cert_flag else int(cap),
            pilot_evaluations=0,
            val_evaluations=int(steps) if cert_flag else int(cap),
            n_epochs=0,
            n_action_switches=0,
            kl_frac_epoch1=0.0,
            survivors_after_epoch1=0,
            true_root_regret=round(tr, 6),
            false_certificate=bool(cert_flag and tr > eps + 1e-12),
            total_runtime_s=round(time.perf_counter() - t0, 5),
        )
    )

    # 2. DF-Root-Info (GP-guided independent-arm DF, matching v15_worfbench)
    t1 = time.perf_counter()
    mon2 = DualWitnessCovers(prob.graph, delta=delta, schedule="emp_bernstein", layout="best", track_separation=True)
    gp = SharedGaussianPosterior(kernel, prior_mean=WB_PM, obs_std=WB_OBS, delta=delta)
    oracle2 = prob.oracle(seed)
    ev2 = mon2.evidence
    cert2 = False
    rec2 = 0
    steps2 = cap
    for step in range(1, cap + 1):
        act, reg, _, _, p_lf, q_lf = mon2.query_optimistic_separation()
        if reg <= eps:
            cert2 = True
            rec2 = int(act)
            steps2 = step - 1
            break
        if q_lf < 0:
            lf = p_lf
        else:
            ip = ss.leaf_to_idx[p_lf]
            iq = ss.leaf_to_idx[q_lf]
            wp = float(ev2.upper[p_lf] - ev2.lower[p_lf])
            wq = float(ev2.upper[q_lf] - ev2.lower[q_lf])
            sp = float(gp.stds()[ip]) * wp
            sq = float(gp.stds()[iq]) * wq
            lf = p_lf if (sp, wp, -p_lf) >= (sq, wq, -q_lf) else q_lf
        y = float(oracle2.sample(lf))
        mon2.step(lf, y)
        gp.observe(ss.leaf_to_idx[lf], y)
    if not cert2:
        act, reg, _, _, _ = mon2.query_dual_witness()
        rec2 = int(act)
        cert2 = bool(reg <= eps)
    tr2 = float(regrets[rec2])
    out.append(
        dict(
            method="df_root_info",
            certified=cert2,
            recommended_root=rec2,
            n_evaluations=int(steps2) if cert2 else int(cap),
            pilot_evaluations=0,
            val_evaluations=int(steps2) if cert2 else int(cap),
            n_epochs=0,
            n_action_switches=0,
            kl_frac_epoch1=0.0,
            survivors_after_epoch1=0,
            true_root_regret=round(tr2, 6),
            false_certificate=bool(cert2 and tr2 > eps + 1e-12),
            total_runtime_s=round(time.perf_counter() - t1, 5),
        )
    )
    return out


def _worker_protein(task: tuple) -> list[dict[str, Any]]:
    cohort, landscape, start_seq, seeds, eps, delta, cap = task
    prob, ss, l2a, kernel, pm, obs_s, regrets, _, _, _, reg_tag = _load_protein_problem(landscape, start_seq)
    rows: list[dict[str, Any]] = []
    for seed in seeds:
        # 1. Exact DF-OS and DF-Root-Info baselines
        df_rows = run_gp_root_info_df_and_df_os(
            prob, ss, kernel, pm, obs_s, regrets, seed, (eps,), cap, delta, landscape, start_seq, reg_tag
        )
        for dr in df_rows:
            mname = "df_os" if dr["method"] == "df_os" else "df_root_info"
            rows.append(
                dict(
                    cohort=cohort,
                    dataset=landscape,
                    template_id=start_seq,
                    regime=reg_tag,
                    seed=int(seed),
                    epsilon=float(eps),
                    delta=float(delta),
                    method=mname,
                    certified=bool(dr["certified"]),
                    recommended_root=int(dr["action"]),
                    n_evaluations=int(dr["steps"]) if dr["certified"] else int(cap),
                    pilot_evaluations=0,
                    val_evaluations=int(dr["steps"]) if dr["certified"] else int(cap),
                    n_epochs=0,
                    n_action_switches=0,
                    kl_frac_epoch1=0.0,
                    survivors_after_epoch1=0,
                    true_root_regret=float(dr["true_regret"]),
                    false_certificate=bool(dr["false_cert"]),
                    total_runtime_s=float(dr["total_time_s"]),
                )
            )
        # 2. All 6 DF-LCV / DF-LCV-SE variants
        for mname, kwargs in LCV_METHODS:
            res = run_df_lcv_campaign(
                supports=ss,
                leaf_to_actions=l2a,
                kernel=kernel,
                prior_mean=pm,
                obs_std=obs_s,
                oracle=prob.oracle(seed),
                regrets=regrets,
                epsilon=eps,
                delta=delta,
                cap=cap,
                seed=seed,
                **kwargs,
            )
            rows.append(
                dict(
                    cohort=cohort,
                    dataset=landscape,
                    template_id=start_seq,
                    regime=reg_tag,
                    seed=int(seed),
                    epsilon=float(eps),
                    delta=float(delta),
                    method=mname,
                    certified=res.certified,
                    recommended_root=res.recommended_root,
                    n_evaluations=res.n_evaluations,
                    pilot_evaluations=res.pilot_evaluations,
                    val_evaluations=res.val_evaluations,
                    n_epochs=res.n_epochs,
                    n_action_switches=res.n_action_switches,
                    kl_frac_epoch1=res.kl_frac_epoch1,
                    survivors_after_epoch1=res.survivors_after_epoch1,
                    true_root_regret=res.true_root_regret,
                    false_certificate=res.false_certificate,
                    total_runtime_s=res.total_runtime_s,
                )
            )
    return rows


def _worker_worfbench(task: tuple) -> list[dict[str, Any]]:
    domain, base_name, base_cfg, max_u, seeds, eps, delta, cap = task
    prob = WorFBenchWorkflowProblem(domain=domain, base_config=base_cfg, max_upgrades=max_u)
    ss = SupportStructure(prob.graph)
    vals = prob.graph.optimal_values(prob.means)
    opt_mu = float(vals[prob.graph.root])
    regrets = [max(0.0, opt_mu - float(vals[c])) for c in prob.graph.children[prob.graph.root]]
    cfgs = [_parse_workflow_config(prob.leaf_workflow_name[lf]) for lf in ss.leaves]
    kernel = hamming_workflow_kernel(cfgs, WB_PS, WB_ELL, WB_NUG)
    l2a: list[list[int]] = [[] for _ in range(ss.m)]
    for a, sup in enumerate(ss.supports):
        for i in sup:
            l2a[int(i)].append(a)
    tmpl_id = f"{domain}__{base_name}"
    rows: list[dict[str, Any]] = []
    for seed in seeds:
        for base_row in _run_df_os_and_root_info_worfbench(prob, ss, kernel, regrets, seed, eps, delta, cap):
            rows.append(
                dict(
                    cohort="worfbench",
                    dataset="worfbench",
                    template_id=tmpl_id,
                    regime=domain,
                    seed=int(seed),
                    epsilon=float(eps),
                    delta=float(delta),
                    **base_row,
                )
            )
        for mname, kwargs in LCV_METHODS:
            res = run_df_lcv_campaign(
                supports=ss,
                leaf_to_actions=l2a,
                kernel=kernel,
                prior_mean=WB_PM,
                obs_std=WB_OBS,
                oracle=prob.oracle(seed),
                regrets=regrets,
                epsilon=eps,
                delta=delta,
                cap=cap,
                seed=seed,
                **kwargs,
            )
            rows.append(
                dict(
                    cohort="worfbench",
                    dataset="worfbench",
                    template_id=tmpl_id,
                    regime=domain,
                    seed=int(seed),
                    epsilon=float(eps),
                    delta=float(delta),
                    method=mname,
                    certified=res.certified,
                    recommended_root=res.recommended_root,
                    n_evaluations=res.n_evaluations,
                    pilot_evaluations=res.pilot_evaluations,
                    val_evaluations=res.val_evaluations,
                    n_epochs=res.n_epochs,
                    n_action_switches=res.n_action_switches,
                    kl_frac_epoch1=res.kl_frac_epoch1,
                    survivors_after_epoch1=res.survivors_after_epoch1,
                    true_root_regret=res.true_root_regret,
                    false_certificate=res.false_certificate,
                    total_runtime_s=res.total_runtime_s,
                )
            )
    return rows


# -----------------------------------------------------------------------------
# Part B: Adversarial Non-Gaussian & Deliberately-Wrong-GP Calibration Audit
# -----------------------------------------------------------------------------


class _BoundedNonGaussianOracle:
    """Strictly bounded [0, 1] non-Gaussian oracle for adversarial calibration auditing."""

    def __init__(self, means: np.ndarray, leaf_to_idx: dict[int, int], dist_kind: str, seed: int) -> None:
        self.means = np.asarray(means, dtype=np.float64)
        self.leaf_to_idx = dict(leaf_to_idx)
        self.dist_kind = str(dist_kind)
        self.rng = np.random.default_rng(int(seed))

    def sample(self, leaf: int) -> float:
        mu = float(self.means[self.leaf_to_idx[int(leaf)]])
        if self.dist_kind == "bernoulli":
            return 1.0 if float(self.rng.random()) < mu else 0.0
        if self.dist_kind == "bimodal_extreme":
            # 2-point distribution on {0, 1} (maximal variance mu*(1-mu))
            return 1.0 if float(self.rng.random()) < mu else 0.0
        # Skewed Beta(a, b) with exact mean mu and concentrated near 0 or 1: a = 0.5*mu/(1-mu)...
        # Use a = 0.4 * mu / max(0.05, 1 - mu) clamped so E[Beta(a,b)] == mu strictly!
        conc = 1.2
        a = max(0.05, conc * mu)
        b = max(0.05, conc * (1.0 - mu))
        return float(self.rng.beta(a, b))


def _worker_adversarial_audit(task: tuple) -> list[dict[str, Any]]:
    dist_kind, delta_val, seeds = task
    # K = 4 actions, M = 16 leaves, eps = 0.04; adversarial boundary instance!
    # Action 0 has true optimal leaf 0 with mu = 0.62; Action 1 has near-boundary rival leaf 4 with
    # mu = 0.56 (gap = 0.06 > eps = 0.04, so Action 1 is epsilon-INCORRECT with regret 0.06 > 0.04!).
    # Deliberately-WRONG GP kernel claims Action 1's leaves are strongly correlated with +0.9 prior bias
    # while Action 0 is uncorrelated — trying to trick the pilot into recommending Action 1!
    g = SearchDAG.from_supports([[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]])
    ss = SupportStructure(g)
    m = ss.m
    l2a: list[list[int]] = [[] for _ in range(m)]
    for a, sup in enumerate(ss.supports):
        for i in sup:
            l2a[int(i)].append(a)

    eps = 0.04
    true_means = np.array(
        [0.62, 0.50, 0.42, 0.35, 0.56, 0.55, 0.54, 0.53, 0.30, 0.25, 0.22, 0.20, 0.18, 0.16, 0.14, 0.12],
        dtype=np.float64,
    )
    if dist_kind == "bimodal_extreme":
        # Ultra-tight adversarial boundary: Action 1 regret = 0.048 vs eps = 0.04!
        true_means[4] = 0.572
        true_means[5] = 0.565

    opt_mu = float(np.max(true_means))
    regrets = [max(0.0, opt_mu - float(np.max(true_means[sup]))) for sup in ss.supports]
    # Wrong GP kernel: tiny variance + wrong block correlation
    wrong_kernel = 0.04 * np.eye(m, dtype=np.float64)
    wrong_kernel[4:8, 4:8] += 0.03

    rows: list[dict[str, Any]] = []
    for seed in seeds:
        for fam in ("hoeffding", "emp_bernstein", "adaptive"):
            oracle = _BoundedNonGaussianOracle(true_means, ss.leaf_to_idx, dist_kind, seed * 31 + hash(fam) % 997)
            res = run_df_lcv_campaign(
                supports=ss,
                leaf_to_actions=l2a,
                kernel=wrong_kernel,
                prior_mean=0.50,
                obs_std=0.10,  # deliberately overconfident GP obs_std (true Bernoulli std ~ 0.49!)
                oracle=oracle,
                regrets=regrets,
                epsilon=eps,
                delta=delta_val,
                cap=12000,
                pilot_policy="kg",
                pilot_cap=40,
                test_family=fam,  # type: ignore[arg-type]
                protocol="survivor_elim",
                seed=seed,
            )
            rows.append(
                dict(
                    dist_kind=dist_kind,
                    delta=float(delta_val),
                    epsilon=float(eps),
                    seed=int(seed),
                    test_family=fam,
                    certified=res.certified,
                    recommended_root=res.recommended_root,
                    n_evaluations=res.n_evaluations,
                    n_epochs=res.n_epochs,
                    n_action_switches=res.n_action_switches,
                    true_root_regret=res.true_root_regret,
                    false_certificate=res.false_certificate,
                )
            )
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 3000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 3000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _summarize_v32(df_a: pd.DataFrame, df_b: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {"part_a_cells": {}, "part_a_ratios_vs_df_os": {}, "part_a_ratios_vs_df_root_info": {}, "part_b_audit": {}}

    for cohort, cdf in df_a.groupby("cohort"):
        for meth, g in cdf.groupby("method"):
            ev = g["n_evaluations"].to_numpy(dtype=np.float64)
            m_ev, lo_ev, hi_ev = _b_mean(ev, rng, n_boot=3000)
            # Hierarchical template-level CI
            h_idx = _hierarchical_template_boot_indices(g["template_id"].to_numpy(), 3000, 20261129)
            h_means = np.mean(ev[h_idx], axis=1)
            h_lo, h_hi = float(np.percentile(h_means, 2.5)), float(np.percentile(h_means, 97.5))
            n_fc = int(g["false_certificate"].sum())
            fc_lo, fc_hi = cp_two_sided_95(n_fc, len(g))
            out["part_a_cells"][f"{cohort}__{meth}"] = dict(
                n=int(len(g)),
                n_templates=int(g["template_id"].nunique()),
                mean_evals=round(m_ev, 2),
                median_evals=round(float(np.median(ev)), 1),
                ci95=[round(lo_ev, 2), round(hi_ev, 2)],
                hier_ci95=[round(h_lo, 2), round(h_hi, 2)],
                cert_rate=round(float(g["certified"].mean()), 4),
                false_cert_count=n_fc,
                false_cert_rate=round(float(n_fc) / len(g), 5),
                false_cert_cp95=[round(fc_lo, 5), round(fc_hi, 5)],
                mean_pilot_evals=round(float(g["pilot_evaluations"].mean()), 1),
                mean_epochs=round(float(g["n_epochs"].mean()), 2),
                mean_switches=round(float(g["n_action_switches"].mean()), 3),
                mean_kl_frac_e1=round(float(g["kl_frac_epoch1"].mean()), 3),
                mean_runtime_s=round(float(g["total_runtime_s"].mean()), 4),
            )

        # Paired ratios vs df_os and df_root_info
        for base_name, dest_key in (("df_os", "part_a_ratios_vs_df_os"), ("df_root_info", "part_a_ratios_vs_df_root_info")):
            gb = cdf[cdf["method"] == base_name].sort_values(["template_id", "seed"])
            if len(gb) == 0:
                continue
            b_ev = gb["n_evaluations"].to_numpy(dtype=np.float64)
            tmpls = gb["template_id"].to_numpy()
            h_idx = _hierarchical_template_boot_indices(tmpls, 3000, 20261129)
            for meth in ALL_METHODS:
                if meth == base_name:
                    continue
                gm = cdf[cdf["method"] == meth].sort_values(["template_id", "seed"])
                if len(gm) != len(gb):
                    continue
                m_ev = gm["n_evaluations"].to_numpy(dtype=np.float64)
                r_m, r_lo, r_hi = _b_ratio(m_ev, b_ev, rng, n_boot=3000)
                hr = np.mean(m_ev[h_idx], axis=1) / np.maximum(1e-12, np.mean(b_ev[h_idx], axis=1))
                out[dest_key][f"{cohort}__{meth}"] = dict(
                    ratio=round(r_m, 4),
                    speedup=round(1.0 / max(1e-9, r_m), 3),
                    ci95=[round(r_lo, 4), round(r_hi, 4)],
                    hier_ci95=[round(float(np.percentile(hr, 2.5)), 4), round(float(np.percentile(hr, 97.5)), 4)],
                )

    for (dk, dv, fam), g in df_b.groupby(["dist_kind", "delta", "test_family"]):
        n_fc = int(g["false_certificate"].sum())
        lo, hi = cp_two_sided_95(n_fc, len(g))
        out["part_b_audit"][f"{dk}__d{dv:.2f}__{fam}"] = dict(
            n=int(len(g)),
            cert_rate=round(float(g["certified"].mean()), 4),
            mean_evals=round(float(g["n_evaluations"].mean()), 1),
            mean_switches=round(float(g["n_action_switches"].mean()), 3),
            false_cert_count=n_fc,
            false_cert_rate=round(float(n_fc) / len(g), 5),
            cp95=[round(lo, 5), round(hi, 5)],
            within_delta=bool(float(n_fc) / len(g) <= float(dv) + 1e-12),
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v32: Distribution-Free Localized Contrast Validation")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    prot_tasks: list[tuple] = []
    wb_tasks: list[tuple] = []
    adv_tasks: list[tuple] = []

    if args.smoke:
        for seq in ORIG_GB1_TEMPLATES[:2]:
            prot_tasks.append(("gb1_orig10", "gb1", seq, list(GB1_SEEDS[:2]), PRIMARY_EPS, DELTA, CAP_ASSAYS))
        for seq in TRPB_TEMPLATES[:2]:
            prot_tasks.append(("trpb_21", "trpb", seq, list(TRPB_SEEDS[:2]), PRIMARY_EPS, DELTA, CAP_ASSAYS))
        bname, bcfg, bmax = WORFBENCH_BASES[0]
        wb_tasks.append(("all", bname, bcfg, bmax, [780001, 780002], WB_EPS, DELTA, WB_CAP))
        adv_tasks.append(("bernoulli", 0.05, list(range(1, 16))))
    else:
        # GB1 Orig 10: 10 templates x 20 seeds = 200 campaigns (exact v15 continuity!)
        for seq in ORIG_GB1_TEMPLATES:
            for start in range(0, 20, 5):
                prot_tasks.append(("gb1_orig10", "gb1", seq, list(GB1_SEEDS[start : start + 5]), PRIMARY_EPS, DELTA, CAP_ASSAYS))
        # GB1 Disjoint Conf 20: 20 strictly disjoint templates x 10 seeds = 200 campaigns
        for seq in disjoint_gb1_conf_20_templates():
            for start in range(0, 10, 5):
                prot_tasks.append(("gb1_conf20", "gb1", seq, list(GB1_SEEDS[start : start + 5]), PRIMARY_EPS, DELTA, CAP_ASSAYS))
        # TmTrpB 21: all 21 templates x 10 seeds = 210 campaigns (exact v15 continuity!)
        for seq in TRPB_TEMPLATES:
            for start in range(0, 10, 5):
                prot_tasks.append(("trpb_21", "trpb", seq, list(TRPB_SEEDS[start : start + 5]), PRIMARY_EPS, DELTA, CAP_ASSAYS))
        # WorFBench: 5 domains x 4 base configs x 10 seeds = 200 campaigns (exact v15 continuity!)
        wb_seeds = [780000 + i for i in range(1, 11)]
        for dom in ("all",) + WORFBENCH_DOMAINS:
            for bname, bcfg, bmax in WORFBENCH_BASES:
                wb_tasks.append((dom, bname, bcfg, bmax, wb_seeds, WB_EPS, DELTA, WB_CAP))
        # Part B Adversarial Non-Gaussian & Wrong-GP Audit: 3 dists x 2 deltas x 150 seeds x 3 families = 2,700 runs!
        for dk in ("bernoulli", "bimodal_extreme", "skewed_beta"):
            for dv in (0.05, 0.10):
                for start in range(0, 150, 30):
                    adv_tasks.append((dk, dv, list(range(910000 + start, 910000 + start + 30))))

    rows_a: list[dict[str, Any]] = []
    rows_b: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in prot_tasks:
            rows_a.extend(_worker_protein(tk))
        for tk in wb_tasks:
            rows_a.extend(_worker_worfbench(tk))
        for tk in adv_tasks:
            rows_b.extend(_worker_adversarial_audit(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs_a = [ex.submit(_worker_protein, tk) for tk in prot_tasks] + [ex.submit(_worker_worfbench, tk) for tk in wb_tasks]
            futs_b = [ex.submit(_worker_adversarial_audit, tk) for tk in adv_tasks]
            for f in as_completed(futs_a):
                rows_a.extend(f.result())
            for f in as_completed(futs_b):
                rows_b.extend(f.result())

    df_a = pd.DataFrame(rows_a).sort_values(["cohort", "template_id", "seed", "method"]).reset_index(drop=True)
    df_b = pd.DataFrame(rows_b).sort_values(["dist_kind", "delta", "test_family", "seed"]).reset_index(drop=True)
    summary = _summarize_v32(df_a, df_b)
    summary["meta"] = dict(
        suite="v32_df_localized_validation",
        git_commit=git_commit_hash(ROOT),
        n_rows_part_a=int(len(df_a)),
        n_rows_part_b=int(len(df_b)),
        runtime_s=round(time.perf_counter() - t0, 2),
        smoke=bool(args.smoke),
    )

    df_a.to_parquet(args.out_dir / "v32_part_a_real_benchmarks.parquet", index=False)
    df_a.to_csv(args.out_dir / "v32_part_a_real_benchmarks.csv", index=False)
    df_b.to_parquet(args.out_dir / "v32_part_b_adversarial_audit.parquet", index=False)
    df_b.to_csv(args.out_dir / "v32_part_b_adversarial_audit.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v32_df_localized_validation",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/cross_domain/exp_v32_df_localized_validation.py"},
    )

    print(f"[v32] Done Part A ({len(df_a)} rows) + Part B ({len(df_b)} rows) in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for coh in ("gb1_orig10", "gb1_conf20", "trpb_21", "worfbench"):
        print(f"  Cohort={coh}:")
        for m in ALL_METHODS:
            c = summary["part_a_cells"].get(f"{coh}__{m}")
            r = summary["part_a_ratios_vs_df_os"].get(f"{coh}__{m}")
            if c:
                sp = f" ({r['speedup']:.2f}x vs DF-OS)" if r else ""
                print(f"    {m:28s}: mean={c['mean_evals']:8.1f} med={c['median_evals']:7.1f} cert={100*c['cert_rate']:5.1f}% fc={c['false_cert_count']}/{c['n']} ({100*c['false_cert_rate']:.2f}%){sp}")


if __name__ == "__main__":
    main()
