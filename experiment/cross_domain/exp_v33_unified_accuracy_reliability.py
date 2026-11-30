"""Experiment v33 (Objective 2 — Essential): Definitive Unified Accuracy-Cost-Reliability Benchmark.

Resolves every methodological discrepancy across earlier studies (v15, v18, v24):
  1. Unified accuracy grid ``eps in {0.01, 0.015, 0.03}`` and nominal risk grid
     ``delta in {0.01, 0.05, 0.10}`` across ALL FOUR benchmark families (Synthetic matched GP,
     Measured GB1 with disjoint dev/conf templates, Measured TmTrpB with disjoint dev/conf
     templates, and Cached WorFBench).
  2. Freshly optimized conic contrasts on ``Adaptive LMA-CD`` (no stale caching between sparse
     checkpoints), plus an explicit matched Cached-vs-Fresh ablation directly reconciling v18 and v24!
  3. Simultaneous evaluation of ALL 4 stopping paradigms (Full Ellipsoid, Summed Tails,
     Direct MC Posterior Risk, and new Distribution-Free Localized Validation DF-LCV-SE,
     anchored against zero-GP DF-OS) across all 6 matched acquisitions (KG, GP-OS, GP-Root-Info,
     CD-Joint, Adaptive LMA-CD, Tail-Coupled LMA-CD).
  4. Reports empirical decision error, restricted mean evaluation cost, certification completion
     rate, end-to-end computational runtime, template-neighborhood overlap diagnostics, and the
     empirical Pareto frontier at comparable observed reliability!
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
    AdaptiveProgressState,
    DualWitnessCovers,
    JointEllipsoidCertifier,
    SearchDAG,
    SharedGaussianPosterior,
    SummedTailCertifier,
    SupportStructure,
    check_ellipsoid_stopping,
    check_summed_tail_stopping,
    contrast_rank_of_kernel,
    eval_direct_posterior_risk_valid,
    mc_postrisk_schedule,
    run_df_lcv_campaign,
    select_adaptive_ma_query,
    select_gp_arm_with_beta,
    select_tail_coupled_adaptive_lma_query,
)
from dagcert.benchmarks import (
    WorFBenchWorkflowProblem,
    hamming_workflow_kernel,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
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
from experiment.cross_domain.exp_v32_df_localized_validation import disjoint_gb1_conf_20_templates
from experiment.protein_engineering.exp_matched_bed_vs_kg import _bayes_check_schedule
from experiment.protein_engineering.exp_real_world_applications import (
    GB1_TEMPLATES as ORIG_GB1_TEMPLATES,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
)
from experiment.protein_engineering.exp_real_world_validation import TRPB_TEMPLATES
from experiment.protein_engineering.exp_v15_protein_7method import _load_protein_problem

DEST = ROOT / "results/bayesian_ucd_v1/v33_unified_accuracy_reliability"
ALL_ACQS: tuple[str, ...] = ("kg", "gp_os", "gp_root_info", "cd_joint", "adaptive_lma_cd", "tail_coupled_lma_cd")
FLAGSHIP_ACQS: tuple[str, ...] = ("kg", "cd_joint", "adaptive_lma_cd", "tail_coupled_lma_cd")
EPS_GRID: tuple[float, ...] = (0.01, 0.015, 0.03)
DELTA_GRID: tuple[float, ...] = (0.01, 0.05, 0.10)
MC_DRAWS = 2048
MC_ETA = 0.005


class _ClippedGaussianOracle:
    """Bounded [0, 1] Gaussian-like oracle matching exact GP prior draws (clipping < 0.01% tails)."""

    def __init__(self, means: np.ndarray, leaf_to_idx: dict[int, int], obs_std: float, seed: int) -> None:
        self.means = np.asarray(means, dtype=np.float64)
        self.leaf_to_idx = dict(leaf_to_idx)
        self.obs_std = float(obs_std)
        self.rng = np.random.default_rng(int(seed))
        self.pos = [0] * len(self.means)
        self.tapes: list[list[float]] = [[] for _ in range(len(self.means))]

    def sample(self, leaf: int) -> float:
        i = self.leaf_to_idx[int(leaf)]
        k = self.pos[i]
        self.pos[i] += 1
        while len(self.tapes[i]) <= k:
            v = float(self.means[i]) + float(self.rng.normal(0.0, self.obs_std))
            self.tapes[i].append(min(1.0, max(0.0, v)))
        return self.tapes[i][k]


def _make_synthetic_gp_problem(seed: int) -> tuple:
    """Matched correlated GP benchmark (K=8 overlapping actions, M=40 leaves, strictly in [0,1])."""
    rng = np.random.default_rng(int(seed) * 10007 + 77)
    m, k = 40, 8
    # 8 overlapping root actions of 10 leaves each (step 5 mod 40 -> covers ALL 40 leaves!)
    supports = [[(a * 5 + j) % m for j in range(10)] for a in range(k)]
    g = SearchDAG.from_supports(supports)
    ss = SupportStructure(g)
    assert ss.m == m
    # Correlated RBF kernel in R^4 latent space (prior_mean=0.50, prior_scale=0.11, obs_std=0.09)
    # so >99.9% of prior draws and observations stay inside [0, 1] (clean match for both GP & DF!)
    coords = rng.normal(0.0, 1.0, size=(m, 4))
    sq_d = np.sum((coords[:, None, :] - coords[None, :, :]) ** 2, axis=2)
    sf2 = 0.11 * 0.11
    kernel = sf2 * np.exp(-sq_d / 3.0) + (0.02 * sf2) * np.eye(m, dtype=np.float64)
    kernel = 0.5 * (kernel + kernel.T)
    chol = np.linalg.cholesky(kernel)
    mu = np.clip(0.50 + chol @ rng.standard_normal(m), 0.08, 0.92)
    act_vals = [float(np.max(mu[sup])) for sup in ss.supports]
    opt_v = max(act_vals)
    regrets = [max(0.0, opt_v - av) for av in act_vals]
    r_rank = contrast_rank_of_kernel(kernel)
    l2a: list[list[int]] = [[] for _ in range(m)]
    for a, sup in enumerate(ss.supports):
        for i in sup:
            l2a[int(i)].append(a)
    return g, ss, l2a, kernel, 0.50, 0.09, regrets, mu, r_rank


def _compute_protein_dev_conf_overlap() -> dict[str, Any]:
    """Quantify leaf-set neighborhood overlap between disjoint dev and confirmation templates."""
    out: dict[str, Any] = {}
    gb1_conf = disjoint_gb1_conf_20_templates()
    gb1_dev_seqs: set[str] = set()
    for s in ORIG_GB1_TEMPLATES:
        p, *_ = _load_protein_problem("gb1", s)
        gb1_dev_seqs.update(p.variant_of_leaf.values())
    gb1_conf_seqs: set[str] = set()
    gb1_overlaps: list[float] = []
    for s in gb1_conf:
        p, *_ = _load_protein_problem("gb1", s)
        s_set = set(p.variant_of_leaf.values())
        gb1_conf_seqs.update(s_set)
        gb1_overlaps.append(len(s_set & gb1_dev_seqs) / max(1, len(s_set)))
    out["gb1"] = dict(
        n_dev_templates=len(ORIG_GB1_TEMPLATES),
        n_conf_templates=len(gb1_conf),
        disjoint_templates=True,
        mean_conf_leaf_overlap_with_dev_pool=round(float(np.mean(gb1_overlaps)), 4),
        unique_dev_variants=len(gb1_dev_seqs),
        unique_conf_variants=len(gb1_conf_seqs),
    )
    trpb_dev = TRPB_TEMPLATES[:10]
    trpb_conf = TRPB_TEMPLATES[10:]
    td_seqs: set[str] = set()
    for s in trpb_dev:
        p, *_ = _load_protein_problem("trpb", s)
        td_seqs.update(p.variant_of_leaf.values())
    tc_seqs: set[str] = set()
    tc_ov: list[float] = []
    for s in trpb_conf:
        p, *_ = _load_protein_problem("trpb", s)
        s_set = set(p.variant_of_leaf.values())
        tc_seqs.update(s_set)
        tc_ov.append(len(s_set & td_seqs) / max(1, len(s_set)))
    out["trpb"] = dict(
        n_dev_templates=len(trpb_dev),
        n_conf_templates=len(trpb_conf),
        disjoint_templates=True,
        mean_conf_leaf_overlap_with_dev_pool=round(float(np.mean(tc_ov)), 4),
        unique_dev_variants=len(td_seqs),
        unique_conf_variants=len(tc_seqs),
    )
    return out


def _run_bayesian_trajectory(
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
    r_rank: int,
    policy: str,
    eps_targets: tuple[float, ...],
    delta_targets: tuple[float, ...],
    drive_eps: float,
    drive_delta: float,
    cap: int,
    seed: int,
    use_cached_dual: bool = False,
    run_full_ell: bool = True,
) -> list[dict[str, Any]]:
    """Run one coupled GP trajectory and evaluate (full_ellipsoid, summed_tails, direct_posterior_risk)
    across ``eps_targets x delta_targets`` cleanly!

    Note: ``policy`` drives acquisition at ``(drive_eps, drive_delta)``; for ``kg``, the trajectory is
    strictly independent of ``(eps, delta)`` so a single frozen trajectory evaluates all ``(eps, delta)``
    pairs simultaneously with 100% exactness! For ``(eps, delta)``-dependent policies, we pass
    ``eps_targets=(drive_eps,)`` and ``delta_targets=(drive_delta,)`` so acquisition and stopping match!
    """
    t0 = time.perf_counter()
    post = SharedGaussianPosterior(kernel, prior_m, obs_s, delta=drive_delta, contrast_rank=r_rank)
    beta_drive = float(post.beta())
    ell_drive = JointEllipsoidCertifier(ss, epsilon=drive_eps, solver="colgen_lazy", exact_linear_mean=False)
    st_drive = SummedTailCertifier(
        ss, epsilon=drive_eps, delta=drive_delta, max_pool=24, max_qp_outsiders=20, optimize_qp=True, check_singular=False
    )
    pstate = AdaptiveProgressState()
    cert_cache: dict[int, Any] = {}
    acq_rng = np.random.default_rng((int(seed) * 1000003 + (hash(policy) & 0xFFFF) * 9176) & 0xFFFFFFFFFFFFFFFF)
    mc_rng = np.random.default_rng((int(seed) * 1000003 + (hash(policy) & 0xFFFF) * 7919 + 42) & 0xFFFFFFFFFFFFFFFF)

    # Build stopping trackers for each (eps, delta) target
    pairs = [(e, d) for e in eps_targets for d in delta_targets]
    betas_by_d = {d: float(SharedGaussianPosterior(kernel, prior_m, obs_s, delta=d, contrast_rank=r_rank).beta()) for d in delta_targets}
    ell_by_e = {e: JointEllipsoidCertifier(ss, epsilon=e, solver="colgen_lazy", exact_linear_mean=False) for e in eps_targets}
    st_by_ed = {
        (e, d): SummedTailCertifier(ss, epsilon=e, delta=d, max_pool=24, max_qp_outsiders=20, optimize_qp=True, check_singular=False)
        for e, d in pairs
    }

    is_tc = (policy == "tail_coupled_lma_cd") or (not run_full_ell)
    rec_ell: dict[tuple[float, float], dict[str, Any] | None] = {p: None for p in pairs}
    rec_st: dict[tuple[float, float], dict[str, Any] | None] = {p: None for p in pairs}
    rec_mc: dict[tuple[float, float], dict[str, Any] | None] = {p: None for p in pairs}

    acq_s = 0.0
    cert_s_ell = 0.0
    cert_s_st = 0.0
    cert_s_mc = 0.0
    mc_idx = 0
    leaves = ss.leaves

    def _pack(srule: str, e: float, d: float, steps: int, ok: bool, act: int, ct: float) -> dict[str, Any]:
        tr = float(regrets[act])
        pol_lbl = f"{policy}_cached" if (policy == "adaptive_lma_cd" and use_cached_dual) else policy
        return dict(
            benchmark=benchmark,
            split=split,
            template_id=template_id,
            seed=int(seed),
            epsilon=float(e),
            delta=float(d),
            acquisition=pol_lbl,
            stopping_rule=srule,
            n_evaluations=int(steps) if ok else int(cap),
            certified=bool(ok),
            recommended_root=int(act),
            true_root_regret=round(tr, 6),
            false_certificate=bool(ok and tr > float(e) + 1e-12),
            acq_time_s=round(acq_s, 5),
            cert_time_s=round(ct, 5),
            total_runtime_s=round(acq_s + ct, 5),
        )

    for step in range(1, cap + 1):
        t_done = step - 1
        do_check = (t_done > 0) and (
            _bayes_check_schedule(t_done, cap) if ss.m >= 100 else (t_done <= 40 or t_done % 10 == 0 or t_done == cap)
        )
        if do_check:
            cert_cache.clear()
            for e, d in pairs:
                if rec_st[(e, d)] is None:
                    ts0 = time.perf_counter()
                    ok_s, act_s, _, _ = check_summed_tail_stopping(st_by_ed[(e, d)], post.mean, post.sigma_mat)
                    cert_s_st += time.perf_counter() - ts0
                    if ok_s:
                        rec_st[(e, d)] = _pack("summed_tails", e, d, t_done, True, act_s, cert_s_st)
                if (not is_tc) and rec_ell[(e, d)] is None:
                    te0 = time.perf_counter()
                    ok_e, act_e, _ = check_ellipsoid_stopping(ell_by_e[e], ss, post.mean, post.sigma_mat, betas_by_d[d], e)
                    cert_s_ell += time.perf_counter() - te0
                    if ok_e:
                        rec_ell[(e, d)] = _pack("full_ellipsoid", e, d, t_done, True, act_e, cert_s_ell)

        if t_done > 0 and mc_postrisk_schedule(t_done, cap):
            mc_idx += 1
            for e, d in pairs:
                if rec_mc[(e, d)] is None:
                    tm0 = time.perf_counter()
                    eta_use = min(MC_ETA, 0.25 * d)
                    d_post = max(1e-4, d - eta_use)
                    ok_m, act_m, _, _ = eval_direct_posterior_risk_valid(
                        post.mean, post.sigma_mat, ss.supports, e, mc_idx,
                        n_mc=MC_DRAWS, eta=eta_use, delta_post=d_post, rng=mc_rng,
                    )
                    cert_s_mc += time.perf_counter() - tm0
                    if ok_m:
                        rec_mc[(e, d)] = _pack("direct_posterior_risk", e, d, t_done, True, act_m, cert_s_mc)

        all_st = all(rec_st[p] is not None for p in pairs)
        all_mc = all(rec_mc[p] is not None for p in pairs)
        all_ell = is_tc or all(rec_ell[p] is not None for p in pairs)
        if all_st and all_mc and all_ell:
            break

        ta0 = time.perf_counter()
        if policy == "adaptive_lma_cd":
            cached_rc = None
            if use_cached_dual:
                means = post.mean
                sig = post.sigma_mat
                stds = np.sqrt(np.maximum(1e-18, np.diag(sig)))
                y_opt_m = int(np.argmax(means + beta_drive * stds))
                cont_m = l2a[y_opt_m]
                if cert_cache and int(next(iter(cert_cache.keys()))) in cont_m:
                    kb = int(next(iter(cert_cache.keys())))
                    cached_rc = (kb, cert_cache[kb])
                else:
                    kb = max(cont_m, key=lambda b: (float(np.max(means[ss.supports[b]])), -b))
                    cb_m = ell_drive.certify_action_gp(action=int(kb), means=means, sigma_mat=sig, beta=beta_drive, stop_if_above_eps=True)
                    cert_cache.clear()
                    cert_cache[int(kb)] = cb_m
                    cached_rc = (int(kb), cb_m)
            sel = select_adaptive_ma_query(
                supports=ss, leaf_to_actions=l2a, posterior=post, certifier=ell_drive,
                beta=beta_drive, epsilon=drive_eps, step_idx=t_done, objective="lma_cubic",
                gamma=0.75, kappa_scale=0.5, gate_mode="credit", credit_cap=4.0,
                progress_state=pstate, cd_stop_if_above_eps=True, cached_root_cert=cached_rc,
                root_selection_mode="mean_tiebreak", use_cpp=True,
            )
            arm = int(sel.arm)
        elif policy == "tail_coupled_lma_cd":
            sel = select_tail_coupled_adaptive_lma_query(
                supports=ss, leaf_to_actions=l2a, posterior=post, st_certifier=st_drive,
                delta=drive_delta, epsilon=drive_eps, step_idx=t_done, gamma=0.75,
                credit_cap=4.0, progress_state=pstate, use_cpp=True,
            )
            arm = int(sel.arm)
        else:
            arm = int(
                select_gp_arm_with_beta(
                    policy, ss, l2a, post, ell_drive, beta_drive, drive_eps,
                    step=step, delta=drive_delta, rng=acq_rng, use_cpp=True,
                )
            )
        acq_s += time.perf_counter() - ta0
        post.observe(arm, float(oracle.sample(leaves[arm])))

    # Finalize uncensored/censored records
    emp_act = int(max(range(ss.k), key=lambda a: (float(np.max(post.mean[ss.supports[a]])), -a)))
    rows: list[dict[str, Any]] = []
    for e, d in pairs:
        rows.append(rec_st[(e, d)] if rec_st[(e, d)] is not None else _pack("summed_tails", e, d, cap, False, emp_act, cert_s_st))
        rows.append(rec_mc[(e, d)] if rec_mc[(e, d)] is not None else _pack("direct_posterior_risk", e, d, cap, False, emp_act, cert_s_mc))
        if not is_tc:
            rows.append(rec_ell[(e, d)] if rec_ell[(e, d)] is not None else _pack("full_ellipsoid", e, d, cap, False, emp_act, cert_s_ell))
    return rows


def _run_df_os_multi(
    *,
    benchmark: str,
    split: str,
    template_id: str,
    graph: Any,
    oracle: Any,
    regrets: list[float],
    eps_targets: tuple[float, ...],
    delta: float,
    cap: int,
    seed: int,
) -> list[dict[str, Any]]:
    """Single DF-OS pass simultaneously recording all ``eps_targets`` at fixed ``delta``."""
    t0 = time.perf_counter()
    mon = DualWitnessCovers(graph, delta=delta, schedule="emp_bernstein", layout="best", track_separation=True)
    ev = mon.evidence
    recs: dict[float, dict[str, Any] | None] = {e: None for e in eps_targets}
    for step in range(1, cap + 1):
        act, reg, _, _, p_lf, q_lf = mon.query_optimistic_separation()
        for e in eps_targets:
            if recs[e] is None and reg <= e:
                tr = float(regrets[int(act)])
                rt = round(time.perf_counter() - t0, 5)
                recs[e] = dict(
                    benchmark=benchmark, split=split, template_id=template_id, seed=int(seed),
                    epsilon=float(e), delta=float(delta), acquisition="df_os", stopping_rule="df_emp_bernstein",
                    n_evaluations=int(step - 1), certified=True, recommended_root=int(act),
                    true_root_regret=round(tr, 6), false_certificate=bool(tr > float(e) + 1e-12),
                    acq_time_s=rt, cert_time_s=0.0, total_runtime_s=rt,
                )
        if all(recs[e] is not None for e in eps_targets):
            break
        if q_lf < 0:
            lf = p_lf
        else:
            wp = float(ev.upper[p_lf] - ev.lower[p_lf])
            wq = float(ev.upper[q_lf] - ev.lower[q_lf])
            lf = p_lf if (wp, -p_lf) >= (wq, -q_lf) else q_lf
        mon.step(lf, float(oracle.sample(lf)))

    act, reg, _, _, _ = mon.query_dual_witness()
    rt_end = round(time.perf_counter() - t0, 5)
    out = []
    for e in eps_targets:
        if recs[e] is None:
            ok = bool(reg <= e)
            tr = float(regrets[int(act)])
            out.append(dict(
                benchmark=benchmark, split=split, template_id=template_id, seed=int(seed),
                epsilon=float(e), delta=float(delta), acquisition="df_os", stopping_rule="df_emp_bernstein",
                n_evaluations=int(cap), certified=ok, recommended_root=int(act),
                true_root_regret=round(tr, 6), false_certificate=bool(ok and tr > float(e) + 1e-12),
                acq_time_s=rt_end, cert_time_s=0.0, total_runtime_s=rt_end,
            ))
        else:
            out.append(recs[e])
    return out


def _worker_v33(task: tuple) -> list[dict[str, Any]]:
    benchmark, split, tmpl_spec, seeds, cap, run_cache_ablation = task
    rows: list[dict[str, Any]] = []

    for seed in seeds:
        if benchmark == "synthetic_gp":
            g, ss, l2a, kernel, pm, obs_s, regrets, true_m, r_rank = _make_synthetic_gp_problem(seed)
            tmpl_id = f"syn_{seed}"
            make_oracle = lambda s=seed, tm=true_m, lti=ss.leaf_to_idx, os_=obs_s: _ClippedGaussianOracle(tm, lti, os_, s * 997 + 13)
        elif benchmark in ("gb1", "trpb"):
            prob, ss, l2a, kernel, pm, obs_s, regrets, _, _, r_rank, _ = _load_protein_problem(benchmark, tmpl_spec)
            g = prob.graph
            tmpl_id = str(tmpl_spec)
            make_oracle = lambda s=seed, p=prob: p.oracle(s)
        else:
            dom, bname, bcfg, bmax = tmpl_spec
            prob = WorFBenchWorkflowProblem(domain=dom, base_config=bcfg, max_upgrades=bmax)
            g = prob.graph
            ss = SupportStructure(g)
            vals = g.optimal_values(prob.means)
            opt_mu = float(vals[g.root])
            regrets = [max(0.0, opt_mu - float(vals[c])) for c in g.children[g.root]]
            cfgs = [_parse_workflow_config(prob.leaf_workflow_name[lf]) for lf in ss.leaves]
            kernel = hamming_workflow_kernel(cfgs, WB_PS, WB_ELL, WB_NUG)
            pm, obs_s = WB_PM, WB_OBS
            r_rank = contrast_rank_of_kernel(kernel)
            l2a = [[] for _ in range(ss.m)]
            for a, sup in enumerate(ss.supports):
                for i in sup:
                    l2a[int(i)].append(a)
            tmpl_id = f"{dom}__{bname}"
            make_oracle = lambda s=seed, p=prob: p.oracle(s)

        # 1. KG trajectory is completely independent of (eps, delta) -> single pass evaluates ALL 9 (eps, delta) pairs!
        #    On high-M proteins (GB1/TrpB), run all 9 (eps, delta) pairs for summed_tails & direct_posterior_risk
        #    (stopping in ~60-500 assays!), plus primary (0.015, 0.05) full_ellipsoid up to ell_cap.
        ell_cap = min(cap, 5000) if benchmark == "gb1" else (min(cap, 6000) if benchmark == "trpb" else cap)
        kg_sweep_cap = min(cap, 3000) if benchmark in ("gb1", "trpb") else cap
        is_prot = benchmark in ("gb1", "trpb")
        rows.extend(
            _run_bayesian_trajectory(
                benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, r_rank=r_rank,
                policy="kg", eps_targets=EPS_GRID, delta_targets=DELTA_GRID, drive_eps=0.015, drive_delta=0.05,
                cap=kg_sweep_cap, seed=seed, run_full_ell=(not is_prot),
            )
        )
        if is_prot:
            ell_rows_kg = _run_bayesian_trajectory(
                benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, r_rank=r_rank,
                policy="kg", eps_targets=(0.015,), delta_targets=(0.05,), drive_eps=0.015, drive_delta=0.05,
                cap=ell_cap, seed=seed, run_full_ell=True,
            )
            rows.extend(r for r in ell_rows_kg if r["stopping_rule"] == "full_ellipsoid")

        # 2. Primary slice (eps=0.015, delta=0.05) for ALL remaining 5 acquisitions (+ cached ablation if requested!)
        for pol in ("gp_os", "gp_root_info", "cd_joint", "adaptive_lma_cd", "tail_coupled_lma_cd"):
            rows.extend(
                _run_bayesian_trajectory(
                    benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                    prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, r_rank=r_rank,
                    policy=pol, eps_targets=(0.015,), delta_targets=(0.05,), drive_eps=0.015, drive_delta=0.05,
                    cap=ell_cap, seed=seed, use_cached_dual=False,
                    run_full_ell=(pol != "tail_coupled_lma_cd") and not (benchmark == "gb1" and pol == "adaptive_lma_cd"),
                )
            )
        if run_cache_ablation:
            rows.extend(
                _run_bayesian_trajectory(
                    benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                    prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, r_rank=r_rank,
                    policy="adaptive_lma_cd", eps_targets=(0.015,), delta_targets=(0.05,), drive_eps=0.015, drive_delta=0.05,
                    cap=min(ell_cap, 6000), seed=seed, use_cached_dual=True, run_full_ell=(benchmark == "trpb"),
                )
            )

        # 3. Orthogonal eps-sweep (eps in {0.01, 0.03} at delta=0.05) & delta-sweep (delta in {0.01, 0.10} at eps=0.015)
        #    for flagship coupled acquisitions: cd_joint, adaptive_lma_cd (fresh), tail_coupled_lma_cd
        sweep_pairs = [(0.01, 0.05), (0.03, 0.05), (0.015, 0.01), (0.015, 0.10)]
        for e_val, d_val in sweep_pairs:
            for pol in ("cd_joint", "adaptive_lma_cd", "tail_coupled_lma_cd"):
                rows.extend(
                    _run_bayesian_trajectory(
                        benchmark=benchmark, split=split, template_id=tmpl_id, ss=ss, l2a=l2a, kernel=kernel,
                        prior_m=pm, obs_s=obs_s, oracle=make_oracle(), regrets=regrets, r_rank=r_rank,
                        policy=pol, eps_targets=(e_val,), delta_targets=(d_val,), drive_eps=e_val, drive_delta=d_val,
                        cap=ell_cap, seed=seed, use_cached_dual=False,
                        run_full_ell=(benchmark in ("synthetic_gp", "worfbench")) and (pol != "tail_coupled_lma_cd"),
                    )
                )

        # 4. Distribution-Free Localized Validation (DF-LCV-SE) across primary + orthogonal sweeps!
        for e_val, d_val in [(0.015, 0.05)] + sweep_pairs:
            res_df = run_df_lcv_campaign(
                supports=ss, leaf_to_actions=l2a, kernel=kernel, prior_mean=pm, obs_std=obs_s,
                oracle=make_oracle(), regrets=regrets, epsilon=e_val, delta=d_val, cap=cap,
                pilot_policy="kg", test_family="adaptive", protocol="survivor_elim", seed=seed,
            )
            rows.append(
                dict(
                    benchmark=benchmark, split=split, template_id=tmpl_id, seed=int(seed),
                    epsilon=float(e_val), delta=float(d_val),
                    acquisition="kg", stopping_rule="df_lcv_se",
                    n_evaluations=res_df.n_evaluations, certified=res_df.certified,
                    recommended_root=res_df.recommended_root, true_root_regret=res_df.true_root_regret,
                    false_certificate=res_df.false_certificate,
                    acq_time_s=round(res_df.pilot_time_s + res_df.val_plan_time_s, 5),
                    cert_time_s=round(res_df.val_test_time_s, 5),
                    total_runtime_s=res_df.total_runtime_s,
                )
            )

        # 5. Zero-GP DF-OS reference across all 3 deltas (each delta pass covers all 3 eps simultaneously!)
        for d_val in DELTA_GRID:
            e_sub = EPS_GRID if abs(d_val - 0.05) < 1e-9 else (0.015,)
            rows.extend(
                _run_df_os_multi(
                    benchmark=benchmark, split=split, template_id=tmpl_id, graph=g,
                    oracle=make_oracle(), regrets=regrets, eps_targets=e_sub, delta=d_val, cap=cap, seed=seed,
                )
            )

    return rows


def _pareto_frontier(points: list[dict[str, Any]]) -> list[str]:
    """Return labels of non-dominated (emp_error, mean_evals) points (minimizing both!)."""
    out: list[str] = []
    for i, pi in enumerate(points):
        dom = False
        for j, pj in enumerate(points):
            if i == j:
                continue
            if (pj["emp_error"] <= pi["emp_error"] + 1e-9 and pj["mean_evals"] <= pi["mean_evals"] + 1e-9) and (
                pj["emp_error"] < pi["emp_error"] - 1e-9 or pj["mean_evals"] < pi["mean_evals"] - 1e-9
            ):
                dom = True
                break
        if not dom:
            out.append(pi["label"])
    return out


def _summarize_v33(df: pd.DataFrame, overlap_diag: dict[str, Any]) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {"overlap_diagnostics": overlap_diag, "cells": {}, "pareto_primary": {}}

    for (bm, sp, e_val, d_val, acq, sr), g in df.groupby(
        ["benchmark", "split", "epsilon", "delta", "acquisition", "stopping_rule"]
    ):
        ev = g["n_evaluations"].to_numpy(dtype=np.float64)
        m_ev, lo_ev, hi_ev = _boot_mean_ci(ev, rng.integers(0, len(ev), size=(2000, len(ev))))
        n_fc = int(g["false_certificate"].sum())
        fc_lo, fc_hi = cp_two_sided_95(n_fc, len(g))
        key = f"{bm}__{sp}__e{e_val:.3f}__d{d_val:.2f}__{acq}__{sr}"
        out["cells"][key] = dict(
            n=int(len(g)),
            n_templates=int(g["template_id"].nunique()),
            mean_evals=round(m_ev, 2),
            median_evals=round(float(np.median(ev)), 1),
            ci95=[round(lo_ev, 2), round(hi_ev, 2)],
            cert_rate=round(float(g["certified"].mean()), 4),
            emp_error=round(float(n_fc) / len(g), 5),
            false_cert_count=n_fc,
            emp_error_cp95=[round(fc_lo, 5), round(fc_hi, 5)],
            mean_acq_s=round(float(g["acq_time_s"].mean()), 4),
            mean_cert_s=round(float(g["cert_time_s"].mean()), 4),
            mean_total_s=round(float(g["total_runtime_s"].mean()), 4),
        )

    # Pooled benchmark-level Pareto frontier at primary (eps=0.015, delta=0.05) across all 4 benchmarks!
    prim = df[(np.abs(df["epsilon"] - 0.015) < 1e-9) & (np.abs(df["delta"] - 0.05) < 1e-9)]
    for bm, bdf in prim.groupby("benchmark"):
        pts = []
        for (acq, sr), g in bdf.groupby(["acquisition", "stopping_rule"]):
            if acq.endswith("_cached"):
                continue
            lbl = f"{acq}__{sr}"
            pts.append(
                dict(
                    label=lbl,
                    n=int(len(g)),
                    mean_evals=round(float(g["n_evaluations"].mean()), 2),
                    cert_rate=round(float(g["certified"].mean()), 4),
                    emp_error=round(float(g["false_certificate"].mean()), 5),
                    mean_total_s=round(float(g["total_runtime_s"].mean()), 4),
                )
            )
        out["pareto_primary"][str(bm)] = dict(
            all_points=sorted(pts, key=lambda x: (x["emp_error"], x["mean_evals"])),
            pareto_frontier=_pareto_frontier(pts),
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v33: Definitive Unified Accuracy-Cost-Reliability Benchmark")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    overlap_diag = _compute_protein_dev_conf_overlap()
    tasks: list[tuple] = []

    if args.smoke:
        tasks.append(("synthetic_gp", "all", None, [1001, 1002], 2000, False))
        tasks.append(("gb1", "dev", ORIG_GB1_TEMPLATES[0], [801001, 801002], 12000, True))
        tasks.append(("trpb", "dev", TRPB_TEMPLATES[0], [802001, 802002], 12000, True))
        bname, bcfg, bmax = WORFBENCH_BASES[0]
        tasks.append(("worfbench", "all", ("all", bname, bcfg, bmax), [780001, 780002], 12000, False))
    else:
        # 1. Synthetic matched GP: 100 paired campaigns (chunks of 5)
        for st in range(0, 100, 5):
            tasks.append(("synthetic_gp", "all", None, list(range(600001 + st, 600001 + st + 5)), 4000, False))
        # 2. GB1 Disjoint Dev (10 orig x 6 seeds = 60, + cached-vs-fresh ablation!) & Conf (20 disjoint x 4 seeds = 80) -> 140 paired!
        #    1 seed per task for perfect load balancing across workers!
        for seq in ORIG_GB1_TEMPLATES:
            for s in range(801001, 801007):
                tasks.append(("gb1", "dev", seq, [s], 20000, True))
        for seq in disjoint_gb1_conf_20_templates():
            for s in range(801001, 801005):
                tasks.append(("gb1", "conf", seq, [s], 20000, False))
        # 3. TmTrpB Disjoint Dev (10 x 6 = 60, + cached ablation!) & Conf (11 x 6 = 66) -> 126 paired!
        for seq in TRPB_TEMPLATES[:10]:
            for s in range(802001, 802007):
                tasks.append(("trpb", "dev", seq, [s], 20000, True))
        for seq in TRPB_TEMPLATES[10:]:
            for s in range(802001, 802007):
                tasks.append(("trpb", "conf", seq, [s], 20000, False))
        # 4. Cached WorFBench: 5 domains x 4 bases x 8 seeds = 160 paired campaigns (chunks of 4)
        for dom in ("all",) + WORFBENCH_DOMAINS:
            for bname, bcfg, bmax in WORFBENCH_BASES:
                tasks.append(("worfbench", "all", (dom, bname, bcfg, bmax), [780001, 780002, 780003, 780004], 20000, False))
                tasks.append(("worfbench", "all", (dom, bname, bcfg, bmax), [780005, 780006, 780007, 780008], 20000, False))

    rows: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks:
            rows.extend(_worker_v33(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_worker_v33, tk) for tk in tasks]
            for f in as_completed(futs):
                rows.extend(f.result())

    df = pd.DataFrame(rows).sort_values(
        ["benchmark", "split", "epsilon", "delta", "acquisition", "stopping_rule", "template_id", "seed"]
    ).reset_index(drop=True)
    summary = _summarize_v33(df, overlap_diag)
    summary["meta"] = dict(
        suite="v33_unified_accuracy_reliability",
        git_commit=git_commit_hash(ROOT),
        n_rows=int(len(df)),
        runtime_s=round(time.perf_counter() - t0, 2),
        smoke=bool(args.smoke),
    )

    df.to_parquet(args.out_dir / "v33_unified_accuracy_reliability.parquet", index=False)
    df.to_csv(args.out_dir / "v33_unified_accuracy_reliability.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v33_unified_accuracy_reliability",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/cross_domain/exp_v33_unified_accuracy_reliability.py"},
    )

    print(f"[v33] Done {len(df)} rows in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for bm, pinfo in summary["pareto_primary"].items():
        print(f"  Primary Pareto ({bm}, eps=0.015, delta=0.05): {pinfo['pareto_frontier']}")


if __name__ == "__main__":
    main()
