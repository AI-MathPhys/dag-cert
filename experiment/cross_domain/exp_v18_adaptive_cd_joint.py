"""Experiment v18 (Program B): Adaptive, Smooth, Progress-Gated Contrast-Directed Joint Acquisition.

Two-stage strictly leakage-free evaluation paired 1-to-1 (bit-exact problem seeds, oracles,
check schedules, and root-selection modes) with archived ``v17`` Phase A & Phase B:
  - **Stage 1 (Disjoint Dev Selection — exact v17 Phase A seeds):**
      Sweeps ``gamma in {0.10, 0.25, 0.50, 0.75}`` and dimensionless smoothing temperatures
      ``kappa_scale in {0.25, 0.50, 1.00, 2.00}`` across WorFBench, TmTrpB, Synthetic M=64
      (Cond D), and Fixed-feature d=8 AY, then freezes ONE single cross-domain
      ``(gamma*, kappa_scale*)`` by minimizing geometric-mean paired cost ratio vs. CD-Joint
      across all four target domains (zero per-domain tuning!).
  - **Stage 2 (Frozen Full Expanded Matrix — exact v17 Phase B seeds):**
      Evaluates ALL requested Program B variants across:
        * WorFBench (n=1,000; target <= 1,012 evals, 100% cert)
        * TmTrpB (n=1,050, 21 templates; target <= 3,631 assays, 100% cert; hierarchical CIs)
        * Synthetic M=64 (n=1,000, incl. Cond D n=250; target <= 1,527 evals, 100% cert)
        * Fixed-feature Synthetic d=8 AY (n=1,000; target <= 751 evals, >= 97.9% cert)
      Variants executed (joined with archived v17 ``cd_joint``, ``cd_joint_single_witness``,
      ``ma_cd_joint_safe``, ``gp_os``, ``gp_root_info``, and v17b ``lma_cd_joint``):
        - ``ma_cd_safe_q4``:       MA-CD-Safe with reduced lookahead cadence (q=4)
        - ``smooth_ma_cd_safe``:   Smooth Log-Sum-Exp H^{(kappa)} with q=2 safe alternation
        - ``adaptive_ma_cd``:      Hard-gamma progress-gated lookahead (LMA on X_t^gamma)
        - ``adaptive_smooth_ma``:  Smooth Log-Sum-Exp H^{(kappa)} + credit-based gamma gate
        - ``adaptive_lma_cd``:     Linearized cubic-deficit LMA + credit-based gamma gate
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import csv as _csv
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys
import time
from typing import Any, Sequence

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert import (
    JointEllipsoidCertifier,
    SharedGaussianPosterior,
    SupportStructure,
    check_ellipsoid_stopping,
    contrast_ellipsoid_coverage,
    contrast_rank_of_kernel,
    default_check_schedule,
)
from dagcert._core.v12_bed_acquisition import (
    FixedFeatureGaussianOverlapProblem,
    GaussianPairedDeconfoundedProblem,
)
from dagcert.adaptive_ma import AdaptiveProgressState, select_adaptive_ma_query
from dagcert.benchmarks import WORFBENCH_TEST_NPZ_PATH, WorFBenchWorkflowProblem, hamming_workflow_kernel
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_median_ci,
    _boot_ratio_ci,
    _hierarchical_template_boot_indices,
    _stratified_boot_indices,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_manifest,
)
from experiment.cross_domain.exp_v17_margin_aware import (
    PHASE_B_TRPB_SEEDS,
    PROT_CAP,
    PROT_DELTA,
    PROT_EPS,
    SYN_CAP,
    SYN_CONDITIONS,
    SYN_DELTA,
    SYN_EPS,
    TRPB_TEMPLATES,
    WF_CAP,
    WF_DELTA,
    WF_EPS,
    WF_LEN,
    WF_NUG,
    WF_OBS_STD,
    WF_PRIOR_MEAN,
    WF_PRIOR_SCALE,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
    _bayes_check_schedule,
    _load_protein_problem,
    _parse_workflow_config,
    _worfbench_leaf_costs_and_unseen_values,
)

DEST_BASE = ROOT / "results/bayesian_ucd_v1"
TARGET_BENCHES: tuple[str, ...] = (
    "worfbench_cached",
    "synthetic_main64",
    "synthetic_confirm_freq_d8",
    "trpb",
)


def _write_union_csv(path: Path, rows: Sequence[dict[str, Any]]) -> None:
    if not rows:
        return
    fieldnames: list[str] = []
    seen: set[str] = set()
    for r in rows:
        for k in r.keys():
            if k not in seen:
                seen.add(k)
                fieldnames.append(k)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as fh:
        w = _csv.DictWriter(fh, fieldnames=fieldnames)
        w.writeheader()
        for r in rows:
            w.writerow(r)


def _run_one_adaptive_campaign(
    *,
    dataset: str,
    condition: str,
    domain: str,
    template_id: str,
    seed: int,
    pol_name: str,
    pol_cfg: dict[str, Any],
    ss: SupportStructure,
    l2a: list[list[int]],
    true_means: np.ndarray,
    true_root_regrets: Sequence[float],
    kernel: np.ndarray,
    prior_mean: float,
    obs_std: float,
    beta_mode: str,
    rkhs_bound: float,
    contrast_rank: int,
    epsilon: float,
    delta: float,
    cap: int,
    oracle: Any,
    check_fn: Any,
    root_selection_mode: str,
    cd_stop_if_above_eps: bool,
    tok_vec: np.ndarray | None = None,
    act_test_vals: Sequence[float] | None = None,
    test_opt: float | None = None,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    post = SharedGaussianPosterior(
        kernel=kernel,
        prior_mean=prior_mean,
        obs_std=obs_std,
        beta_mode=beta_mode,
        delta=delta,
        rkhs_bound=rkhs_bound,
        contrast_rank=contrast_rank,
    )
    cert = JointEllipsoidCertifier(ss, epsilon=epsilon, solver="colgen_lazy", exact_linear_mean=False)
    pstate = AdaptiveProgressState()
    cert_cache: dict[int, Any] | None = {} if (dataset != "trpb") else None

    certified = False
    rec_root = 0
    acq_time = 0.0
    cert_time = 0.0
    in_queries = 0
    sg_count = 0
    ma_count = 0
    total_tokens = 0.0
    t_done = 0

    for step in range(1, cap + 1):
        t_done = step - 1
        beta_now = float(post.beta())
        if t_done > 0 and check_fn(t_done):
            if cert_cache is not None:
                cert_cache.clear()
            tc0 = time.perf_counter()
            ok, act_b, _ = check_ellipsoid_stopping(cert, ss, post.mean, post.sigma_mat, beta_now, epsilon)
            cert_time += time.perf_counter() - tc0
            if ok:
                certified = True
                rec_root = int(act_b)
                break

        ta0 = time.perf_counter()
        # Exact v17 cert_cache semantics between check steps
        cached_rc: tuple[int, Any] | None = None
        if cert_cache is not None:
            means = post.mean
            sig = post.sigma_mat
            stds = np.sqrt(np.maximum(1e-18, np.diag(sig)))
            u_ell = means + beta_now * stds
            y_opt_m = int(np.argmax(u_ell))
            cont_m = l2a[y_opt_m]
            if cert_cache and int(next(iter(cert_cache.keys()))) in cont_m:
                kb = int(next(iter(cert_cache.keys())))
                cached_rc = (kb, cert_cache[kb])
            else:
                if root_selection_mode == "ucb_lcb_sep":
                    l_ell = means - beta_now * stds
                    kb = max(
                        cont_m,
                        key=lambda a: (
                            float(u_ell[y_opt_m])
                            - (float(np.max(l_ell[ss.complements[a]])) if len(ss.complements[a]) else -math.inf),
                            -a,
                        ),
                    )
                else:
                    kb = max(cont_m, key=lambda b: (float(np.max(means[ss.supports[b]])), -b))
                prev_eps = cert.epsilon
                cert.epsilon = float(epsilon)
                try:
                    cb_m = cert.certify_action_gp(
                        action=int(kb), means=means, sigma_mat=sig, beta=beta_now,
                        stop_if_above_eps=cd_stop_if_above_eps,
                    )
                finally:
                    cert.epsilon = prev_eps
                cert_cache.clear()
                cert_cache[int(kb)] = cb_m
                cached_rc = (int(kb), cb_m)

        sel = select_adaptive_ma_query(
            supports=ss,
            leaf_to_actions=l2a,
            posterior=post,
            certifier=cert,
            beta=beta_now,
            epsilon=epsilon,
            step_idx=t_done,
            objective=pol_cfg["objective"],
            gamma=pol_cfg["gamma"],
            kappa_scale=pol_cfg["kappa_scale"],
            use_cap=pol_cfg.get("use_cap", False),
            gate_mode=pol_cfg["gate_mode"],
            safe_period=pol_cfg.get("safe_period", 2),
            credit_cap=pol_cfg.get("credit_cap", 4.0),
            progress_state=pstate,
            cd_stop_if_above_eps=cd_stop_if_above_eps,
            cached_root_cert=cached_rc,
            root_selection_mode=root_selection_mode,
            use_cpp=True,
        )
        acq_time += time.perf_counter() - ta0

        arm = int(sel.arm)
        if sel.inside_support:
            in_queries += 1
        if sel.safeguard_triggered:
            sg_count += 1
        if sel.used_ma_query:
            ma_count += 1

        leaf = ss.leaves[arm]
        y = float(oracle.sample(leaf))
        if tok_vec is not None:
            total_tokens += float(tok_vec[arm])
        post.observe(arm, y)

    if not certified:
        t_done = cap
        tc0 = time.perf_counter()
        ok, act_b, _ = check_ellipsoid_stopping(cert, ss, post.mean, post.sigma_mat, float(post.beta()), epsilon)
        cert_time += time.perf_counter() - tc0
        if ok:
            certified = True
            rec_root = int(act_b)
        else:
            rec_root = int(np.argmax([float(np.max(post.mean[sup])) for sup in ss.supports]))

    n_evals = int(t_done) if certified else int(cap)
    true_reg = float(true_root_regrets[rec_root])
    fc = bool(certified and (true_reg > epsilon + 1e-12))
    jcov, _ = contrast_ellipsoid_coverage(post.mean, post.sigma_mat, float(post.beta()), true_means)
    hf1 = float(act_test_vals[rec_root]) if act_test_vals is not None else None
    hreg = max(0.0, float(test_opt - hf1)) if (test_opt is not None and hf1 is not None) else None

    row: dict[str, Any] = {
        "dataset": dataset,
        "condition": condition,
        "domain": domain,
        "template_id": template_id,
        "seed": int(seed),
        "acquisition_method": pol_name,
        "n_evaluations": n_evals,
        "certified": certified,
        "recommended_root": rec_root,
        "true_root_regret": round(true_reg, 6),
        "false_certificate": fc,
        "joint_coverage": bool(jcov),
        "inside_query_frac": round(in_queries / float(max(1, n_evals)), 5),
        "safeguard_rate": round(sg_count / float(max(1, n_evals)), 5),
        "ma_query_frac": round(ma_count / float(max(1, n_evals)), 5),
        "mean_rho": round(pstate.sum_rho / float(max(1, pstate.sum_steps)), 5),
        "n_credit_spends": int(pstate.n_credit_spends),
        "n_gate_enforcements": int(pstate.n_gate_enforcements),
        "acq_ms_per_query": round(1000.0 * acq_time / float(max(1, n_evals)), 4),
        "total_runtime_s": round(time.perf_counter() - t0, 4),
    }
    if tok_vec is not None:
        row["total_tokens"] = round(total_tokens, 1)
    if hf1 is not None:
        row["heldout_f1"] = round(hf1, 5)
    if hreg is not None:
        row["heldout_regret"] = round(hreg, 5)
    return row


def _worker_v18(task: tuple) -> list[dict[str, Any]]:
    kind, spec, seeds, pol_items, cap = task
    rows: list[dict[str, Any]] = []
    if kind in ("synthetic_main64", "synthetic_confirm_freq_d8"):
        cid, omega, rho = spec
        is_freq = kind == "synthetic_confirm_freq_d8"
        bmode = "anytime_frequentist" if is_freq else "posterior_credible"
        for s in seeds:
            if is_freq:
                prob_seed = 8000 + s * 29 + int(round(omega * 100)) * 7 + int(round(rho * 100)) * 3
                obs_seed = 950000 + s * 107 + int(round(omega * 100)) * 17 + int(round(rho * 100)) * 5
                prob = FixedFeatureGaussianOverlapProblem(
                    seed=prob_seed, overlap=omega, rho=rho, d_feat=8, target_margin=0.055, tau0=0.14, hw=0.14
                )
            else:
                prob_seed = 5000 + s * 17 + int(round(omega * 100)) * 7 + int(round(rho * 100)) * 3
                obs_seed = 920000 + s * 97 + int(round(omega * 100)) * 13 + int(round(rho * 100)) * 5
                prob = GaussianPairedDeconfoundedProblem(
                    seed=prob_seed, overlap=omega, rho=rho, target_margin=0.055, tau0=0.14, hw=0.14
                )
            ss = SupportStructure(prob.graph)
            l2a: list[list[int]] = [[] for _ in range(ss.m)]
            for a, sup in enumerate(ss.supports):
                for idx in sup:
                    l2a[int(idx)].append(a)
            vals = prob.graph.optimal_values(prob.means)
            opt_mu = float(vals[prob.graph.root])
            regrets = [max(0.0, opt_mu - float(vals[c])) for c in prob.graph.children[prob.graph.root]]
            true_means_vec = np.array([float(prob.means[lf]) for lf in ss.leaves], dtype=np.float64)
            r_rank = contrast_rank_of_kernel(prob.kernel)
            for pname, pcfg in pol_items:
                rows.append(
                    _run_one_adaptive_campaign(
                        dataset=kind, condition=cid, domain="synthetic", template_id=f"{cid}_s{s}",
                        seed=s, pol_name=pname, pol_cfg=pcfg, ss=ss, l2a=l2a,
                        true_means=true_means_vec, true_root_regrets=regrets,
                        kernel=prob.kernel, prior_mean=float(prob.prior_mean), obs_std=float(prob.obs_std),
                        beta_mode=bmode, rkhs_bound=float(prob.clean_rkhs_norm) + 0.05,
                        contrast_rank=r_rank, epsilon=SYN_EPS, delta=SYN_DELTA, cap=cap,
                        oracle=prob.oracle(obs_seed),
                        check_fn=lambda t: default_check_schedule(t, full_every_step=False),
                        root_selection_mode="mean_tiebreak", cd_stop_if_above_eps=False,
                    )
                )
    elif kind == "worfbench_cached":
        dom, bname, bcfg, max_u = spec
        prob = WorFBenchWorkflowProblem(domain=dom, base_config=bcfg, max_upgrades=max_u)
        test_arch = dict(np.load(WORFBENCH_TEST_NPZ_PATH, allow_pickle=True))
        leaf_toks, _, act_test_vals, test_opt = _worfbench_leaf_costs_and_unseen_values(prob, test_arch)
        ss = SupportStructure(prob.graph)
        l2a = [[] for _ in range(ss.m)]
        for a, sup in enumerate(ss.supports):
            for idx in sup:
                l2a[int(idx)].append(a)
        vals = prob.graph.optimal_values(prob.means)
        opt_mu = float(vals[prob.graph.root])
        regrets = [max(0.0, opt_mu - float(vals[c])) for c in prob.graph.children[prob.graph.root]]
        true_means_vec = np.array([float(prob.means[lf]) for lf in ss.leaves], dtype=np.float64)
        tok_vec = np.array([float(leaf_toks[lf]) for lf in ss.leaves], dtype=np.float64)
        configs = [_parse_workflow_config(prob.leaf_workflow_name[lf]) for lf in ss.leaves]
        kern = hamming_workflow_kernel(
            configs, prior_scale=WF_PRIOR_SCALE, lengthscale=WF_LEN, nugget_frac=WF_NUG
        )
        r_rank = contrast_rank_of_kernel(kern)
        tmpl_id = f"{dom}__{bname}"
        for s in seeds:
            for pname, pcfg in pol_items:
                rows.append(
                    _run_one_adaptive_campaign(
                        dataset="worfbench_cached", condition=tmpl_id, domain=dom, template_id=tmpl_id,
                        seed=s, pol_name=pname, pol_cfg=pcfg, ss=ss, l2a=l2a,
                        true_means=true_means_vec, true_root_regrets=regrets,
                        kernel=kern, prior_mean=WF_PRIOR_MEAN, obs_std=WF_OBS_STD,
                        beta_mode="posterior_credible", rkhs_bound=1.0, contrast_rank=r_rank,
                        epsilon=WF_EPS, delta=WF_DELTA, cap=cap,
                        oracle=prob.oracle(s),
                        check_fn=lambda t: default_check_schedule(t, full_every_step=False),
                        root_selection_mode="ucb_lcb_sep", cd_stop_if_above_eps=True,
                        tok_vec=tok_vec, act_test_vals=act_test_vals, test_opt=test_opt,
                    )
                )
    elif kind == "trpb":
        seq = spec
        prob, ss, l2a, kern, pmean, osd, regrets, true_means_vec, _, r_rank, regime_tag = (
            _load_protein_problem("trpb", seq)
        )
        for s in seeds:
            for pname, pcfg in pol_items:
                rows.append(
                    _run_one_adaptive_campaign(
                        dataset="trpb", condition=regime_tag, domain="trpb", template_id=seq,
                        seed=s, pol_name=pname, pol_cfg=pcfg, ss=ss, l2a=l2a,
                        true_means=true_means_vec, true_root_regrets=regrets,
                        kernel=kern, prior_mean=pmean, obs_std=osd,
                        beta_mode="posterior_credible", rkhs_bound=1.0, contrast_rank=r_rank,
                        epsilon=PROT_EPS, delta=PROT_DELTA, cap=cap,
                        oracle=prob.oracle(s),
                        check_fn=lambda t, c=cap: _bayes_check_schedule(t, c),
                        root_selection_mode="ucb_lcb_sep", cd_stop_if_above_eps=True,
                    )
                )
    return rows


def summarize_v18(
    new_rows: Sequence[dict[str, Any]],
    v17_rows: Sequence[dict[str, Any]],
    methods: Sequence[str],
    *,
    stage: str,
    dataset: str,
    scope: str,
    stratum_key: str,
    unit_keys: tuple[str, ...],
    hierarchical_key: str | None = None,
    include_workflow: bool = False,
    n_boot: int = 10000,
) -> list[dict[str, Any]]:
    by_m: dict[str, dict[tuple, dict]] = {}
    for r in list(v17_rows) + list(new_rows):
        by_m.setdefault(str(r["acquisition_method"]), {})[tuple(r[uk] for uk in unit_keys)] = r

    refs = [m for m in ("cd_joint", "gp_os", "gp_root_info", "ma_cd_joint_safe", "cd_joint_single_witness") if m in by_m]
    present = [m for m in methods if m in by_m]
    if not present:
        return []
    common = sorted(set.intersection(*(set(by_m[m].keys()) for m in (*present, *refs))))
    if not common:
        common = sorted(set.intersection(*(set(by_m[m].keys()) for m in present)))
        refs = [rf for rf in refs if all(k in by_m[rf] for k in common)]

    strata = np.asarray([str(by_m[present[0]][k][stratum_key]) for k in common], dtype=object)
    m_boot = _stratified_boot_indices(strata, n_boot, 2026181)
    hier_idx = None
    if hierarchical_key is not None:
        hl = np.asarray([str(by_m[present[0]][k][hierarchical_key]) for k in common], dtype=object)
        if len(set(hl.tolist())) >= 2:
            hier_idx = _hierarchical_template_boot_indices(hl, n_boot, 2026182)
    ref_ev = {rf: np.array([float(by_m[rf][k]["n_evaluations"]) for k in common]) for rf in refs}

    out: list[dict[str, Any]] = []
    for m in present:
        rm_list = [by_m[m][k] for k in common]
        n = len(rm_list)
        ev = np.array([float(r["n_evaluations"]) for r in rm_list])
        certs = np.array([bool(r["certified"]) for r in rm_list])
        fcs = np.array([bool(r["false_certificate"]) for r in rm_list])
        nc, nfc = int(certs.sum()), int(fcs.sum())
        c_lo, c_hi = cp_two_sided_95(nc, n)
        rm_m, rm_lo, rm_hi = _boot_mean_ci(ev, m_boot)
        med_m, _, _ = _boot_median_ci(ev, m_boot)
        row: dict[str, Any] = {
            "stage": stage, "dataset": dataset, "scope": scope, "acquisition_method": m,
            "n_campaigns": n, "n_certified": nc, "cert_rate": round(nc / float(n), 5),
            "cert_ci95_lo": round(c_lo, 5), "cert_ci95_hi": round(c_hi, 5),
            "restricted_mean": round(rm_m, 2), "rm_ci95_lo": round(rm_lo, 2), "rm_ci95_hi": round(rm_hi, 2),
            "capped_median": round(med_m, 2),
            "false_certificates": nfc, "false_cert_cp95_upper": round(cp_upper_95(nfc, n), 5),
            "mean_inside_query_frac": round(float(np.mean([float(r["inside_query_frac"]) for r in rm_list])), 5),
            "mean_rho": round(float(np.mean([float(r.get("mean_rho", 1.0)) for r in rm_list])), 4),
            "mean_acq_ms": round(float(np.mean([float(r["acq_ms_per_query"]) for r in rm_list])), 4),
            "mean_runtime_s": round(float(np.mean([float(r["total_runtime_s"]) for r in rm_list])), 4),
        }
        for rf, tag in (
            ("cd_joint", "vs_cd"),
            ("gp_os", "vs_os"),
            ("gp_root_info", "vs_gri"),
            ("ma_cd_joint_safe", "vs_masafe"),
            ("cd_joint_single_witness", "vs_single"),
        ):
            if rf in ref_ev:
                rat, rlo, rhi = _boot_ratio_ci(ev, ref_ev[rf], m_boot)
                row[f"ratio_{tag}"] = round(rat, 4)
                row[f"ratio_{tag}_ci95_lo"] = round(rlo, 4)
                row[f"ratio_{tag}_ci95_hi"] = round(rhi, 4)
                if hier_idx is not None:
                    _, hlo, hhi = _boot_ratio_ci(ev, ref_ev[rf], hier_idx)
                    row[f"hier_ratio_{tag}_ci95_lo"] = round(hlo, 4)
                    row[f"hier_ratio_{tag}_ci95_hi"] = round(hhi, 4)
        if include_workflow:
            toks = np.array([float(r.get("total_tokens", 0.0)) for r in rm_list])
            hf1 = np.array([float(r.get("heldout_f1", 0.0)) for r in rm_list])
            row["mean_tokens"] = round(float(np.mean(toks)), 1)
            row["heldout_f1_mean"] = round(float(np.mean(hf1)), 5)
        out.append(row)
    return out


def _build_tasks(bench: str, stage: str, pol_items: list[tuple[str, dict]], smoke: bool) -> tuple[list[tuple], int]:
    is_dev = stage == "dev"
    tasks: list[tuple] = []
    if bench in ("synthetic_main64", "synthetic_confirm_freq_d8"):
        cap = 1500 if smoke else SYN_CAP
        base_s = (9500 if bench == "synthetic_confirm_freq_d8" else 9000) if is_dev else (5000 if bench == "synthetic_confirm_freq_d8" else 2000)
        n_s = (2 if smoke else 25) if is_dev else (4 if smoke else 250)
        seeds = list(range(base_s, base_s + n_s))
        conds = [c for c in SYN_CONDITIONS if (not is_dev or bench == "synthetic_confirm_freq_d8" or c[0] == "D_both")]
        chunk = 2 if smoke else 5
        for cid, om, rh in conds:
            for pi in pol_items:
                for i in range(0, len(seeds), chunk):
                    tasks.append((bench, (cid, om, rh), seeds[i : i + chunk], [pi], cap))
        return tasks, cap
    if bench == "worfbench_cached":
        cap = 2000 if smoke else WF_CAP
        seeds = list(range(790001, 790001 + (1 if smoke else 5))) if is_dev else list(range(780001, 780001 + (2 if smoke else 50)))
        chunk = 1 if smoke else 5
        for dom in WORFBENCH_DOMAINS:
            for bname, bcfg, max_u in WORFBENCH_BASES:
                for pi in pol_items:
                    for i in range(0, len(seeds), chunk):
                        tasks.append((bench, (dom, bname, bcfg, max_u), seeds[i : i + chunk], [pi], cap))
        return tasks, cap
    if bench == "trpb":
        cap = 2500 if smoke else PROT_CAP
        tmpls = TRPB_TEMPLATES[:3] if smoke else TRPB_TEMPLATES
        seeds = list(range(892001, 892001 + (1 if smoke else 5))) if is_dev else list(PHASE_B_TRPB_SEEDS[:2] if smoke else PHASE_B_TRPB_SEEDS)
        chunk = 1 if smoke else 5
        for seq in tmpls:
            for pi in pol_items:
                for i in range(0, len(seeds), chunk):
                    tasks.append(("trpb", seq, seeds[i : i + chunk], [pi], cap))
        return tasks, cap
    raise ValueError(bench)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, default=DEST_BASE / "v18_adaptive_cd_joint")
    ap.add_argument("--workers", type=int, default=min(30, max(1, os.cpu_count() or 1)))
    ap.add_argument("--stage", choices=("dev", "main", "all"), default="all")
    ap.add_argument("--gamma", type=float, default=None, help="Override frozen gamma for --stage main")
    ap.add_argument("--kappa", type=float, default=None, help="Override frozen kappa_scale for --stage main")
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--summarize-only", action="store_true")
    args = ap.parse_args()

    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    n_boot = 1000 if args.smoke else 10000
    t0 = time.perf_counter()
    ctx = mp.get_context("spawn")

    frozen_gamma = 0.25 if args.gamma is None else float(args.gamma)
    frozen_kappa = 0.50 if args.kappa is None else float(args.kappa)

    # Stage 1: Disjoint dev grid over gamma in {0.10, 0.25, 0.50, 0.75} x kappa_scale in {0.25, 0.50, 1.00, 2.00}
    if args.stage in ("dev", "all") and not args.summarize_only:
        gammas = (0.10, 0.25, 0.50, 0.75) if not args.smoke else (0.25, 0.50)
        kappas = (0.25, 0.50, 1.00, 2.00) if not args.smoke else (0.50, 1.00)
        dev_pols: list[tuple[str, dict[str, Any]]] = []
        for g in gammas:
            dev_pols.append((f"dev_lma_g{g:.2f}", {"objective": "lma_cubic", "gamma": g, "kappa_scale": 0.5, "gate_mode": "credit", "credit_cap": 4.0}))
            dev_pols.append((f"dev_hard_lma_g{g:.2f}", {"objective": "lma_cubic", "gamma": g, "kappa_scale": 0.5, "gate_mode": "hard"}))
        for k in kappas:
            dev_pols.append((f"dev_smooth_g0.25_k{k:.2f}", {"objective": "smooth_lse", "gamma": 0.25, "kappa_scale": k, "gate_mode": "credit", "credit_cap": 4.0}))

        dev_sum_all: list[dict[str, Any]] = []
        for bench in TARGET_BENCHES:
            tasks, _ = _build_tasks(bench, "dev", dev_pols, args.smoke)
            rows_b: list[dict[str, Any]] = []
            with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
                for f in as_completed([ex.submit(_worker_v18, t) for t in tasks]):
                    rows_b.extend(f.result())
            pd.DataFrame(rows_b).to_parquet(out_dir / f"v18_dev_{bench}_records.parquet", index=False)
            vp = DEST_BASE / "v17_ma_cd_joint_phasea" / f"v17_{bench}_records.parquet"
            v17_r = pd.read_parquet(vp).to_dict(orient="records") if (vp.is_file() and not args.smoke) else []
            is_syn = bench.startswith("synthetic_")
            sk = "condition" if is_syn else "template_id"
            uk = ("condition", "seed") if is_syn else ("template_id", "seed")
            s_rows = summarize_v18(
                rows_b, v17_r, [p[0] for p in dev_pols], stage="dev", dataset=bench, scope="ALL",
                stratum_key=sk, unit_keys=uk, include_workflow=(bench == "worfbench_cached"), n_boot=1000,
            )
            dev_sum_all.extend(s_rows)
            print(f"  [v18 Dev | {bench:25s}] {len(rows_b)} rows ({time.perf_counter()-t0:.1f}s)", flush=True)
        _write_union_csv(out_dir / "v18_dev_grid_summary.csv", dev_sum_all)

        # Select single cross-domain (gamma*, kappa*) minimizing geometric-mean ratio_vs_cd across all 4 dev benchmarks
        df_dev = pd.DataFrame(dev_sum_all)
        if args.gamma is None and "ratio_vs_cd" in df_dev.columns and not df_dev["ratio_vs_cd"].isna().all():
            best_g, best_g_score = 0.25, math.inf
            for g in gammas:
                sub = df_dev[df_dev["acquisition_method"] == f"dev_lma_g{g:.2f}"]
                if len(sub) == len(TARGET_BENCHES):
                    gm = float(np.exp(np.mean(np.log(np.maximum(1e-6, sub["ratio_vs_cd"].to_numpy())))))
                    if gm < best_g_score:
                        best_g_score = gm
                        best_g = g
            frozen_gamma = best_g
        if args.kappa is None and "ratio_vs_cd" in df_dev.columns and not df_dev["ratio_vs_cd"].isna().all():
            best_k, best_k_score = 0.50, math.inf
            for k in kappas:
                sub = df_dev[df_dev["acquisition_method"] == f"dev_smooth_g0.25_k{k:.2f}"]
                if len(sub) == len(TARGET_BENCHES):
                    gm = float(np.exp(np.mean(np.log(np.maximum(1e-6, sub["ratio_vs_cd"].to_numpy())))))
                    if gm < best_k_score:
                        best_k_score = gm
                        best_k = k
            frozen_kappa = best_k
        print(f"[v18 Dev] Frozen cross-domain hyperparameters: gamma*={frozen_gamma}, kappa_scale*={frozen_kappa} ({time.perf_counter()-t0:.1f}s)", flush=True)

    # Stage 2: Frozen full expanded comparison matrix across all 4 principal benchmarks!
    if args.stage in ("main", "all"):
        main_pols: list[tuple[str, dict[str, Any]]] = [
            ("ma_cd_safe_q4", {"objective": "hard_min", "gamma": 0.25, "kappa_scale": frozen_kappa, "use_cap": True, "gate_mode": "periodic", "safe_period": 4}),
            ("smooth_ma_cd_safe", {"objective": "smooth_lse", "gamma": frozen_gamma, "kappa_scale": frozen_kappa, "use_cap": False, "gate_mode": "periodic", "safe_period": 2}),
            ("adaptive_ma_cd", {"objective": "lma_cubic", "gamma": frozen_gamma, "kappa_scale": frozen_kappa, "gate_mode": "hard"}),
            ("adaptive_smooth_ma", {"objective": "smooth_lse", "gamma": frozen_gamma, "kappa_scale": frozen_kappa, "use_cap": False, "gate_mode": "credit", "credit_cap": 4.0}),
            ("adaptive_lma_cd", {"objective": "lma_cubic", "gamma": frozen_gamma, "kappa_scale": frozen_kappa, "gate_mode": "credit", "credit_cap": 4.0}),
        ]
        pol_names = [p[0] for p in main_pols]

        config = {
            "experiment": "v18_adaptive_cd_joint",
            "git_commit": git_commit_hash(ROOT),
            "smoke": bool(args.smoke),
            "frozen_gamma": frozen_gamma,
            "frozen_kappa_scale": frozen_kappa,
            "policies": {k: v for k, v in main_pols},
            "benchmarks": list(TARGET_BENCHES),
        }
        if not args.summarize_only:
            (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

        master_sum: list[dict[str, Any]] = []
        for bench in TARGET_BENCHES:
            rp = out_dir / f"v18_{bench}_records.parquet"
            if args.summarize_only:
                if not rp.is_file():
                    continue
                rows_b = pd.read_parquet(rp).to_dict(orient="records")
            else:
                tasks, _ = _build_tasks(bench, "main", main_pols, args.smoke)
                print(f"[v18 Main | {bench}] {len(tasks)} chunks ({len(main_pols)} policies) on {args.workers} workers...", flush=True)
                rows_b = []
                done = 0
                with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
                    for f in as_completed([ex.submit(_worker_v18, t) for t in tasks]):
                        rows_b.extend(f.result())
                        done += 1
                        if done % max(1, len(tasks) // 5) == 0 or done == len(tasks):
                            print(f"  [{bench}] {done}/{len(tasks)} chunks ({len(rows_b)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)
                df_b = pd.DataFrame(rows_b)
                df_b.to_parquet(rp, index=False, compression="snappy")
                df_b.to_csv(out_dir / f"v18_{bench}_records.csv", index=False)

            vp = DEST_BASE / "v17_ma_cd_joint_phaseb" / f"v17_{bench}_records.parquet"
            v17_r = pd.read_parquet(vp).to_dict(orient="records") if (vp.is_file() and not args.smoke) else []
            is_syn = bench.startswith("synthetic_")
            is_prot = bench == "trpb"
            is_wf = bench == "worfbench_cached"
            sk = "condition" if is_syn else "template_id"
            uk = ("condition", "seed") if is_syn else ("template_id", "seed")
            hk = "template_id" if is_prot else None
            scopes = ("ALL", "D_both") if bench == "synthetic_main64" else ("ALL",)
            b_sum: list[dict[str, Any]] = []
            for sc in scopes:
                nr = rows_b if sc == "ALL" else [r for r in rows_b if r["condition"] == sc]
                vr = v17_r if sc == "ALL" else [r for r in v17_r if r["condition"] == sc]
                b_sum.extend(
                    summarize_v18(
                        nr, vr, pol_names, stage="main", dataset=bench, scope=sc,
                        stratum_key=sk, unit_keys=uk, hierarchical_key=hk, include_workflow=is_wf, n_boot=n_boot,
                    )
                )
            _write_union_csv(out_dir / f"v18_{bench}_summary.csv", b_sum)
            master_sum.extend(b_sum)
            for sr in b_sum:
                print(
                    f"  [v18 {sr['dataset']:25s} {sr['scope']:6s}] {sr['acquisition_method']:19s} | "
                    f"cert={100*sr['cert_rate']:5.1f}% | RM={sr['restricted_mean']:7.1f} | "
                    f"vsCD={sr.get('ratio_vs_cd', float('nan')):.3f}x "
                    f"[{sr.get('ratio_vs_cd_ci95_lo', float('nan')):.3f},{sr.get('ratio_vs_cd_ci95_hi', float('nan')):.3f}] | "
                    f"in={100*sr['mean_inside_query_frac']:4.1f}% | rho={sr['mean_rho']:.2f} | fc={sr['false_certificates']}",
                    flush=True,
                )

        if master_sum:
            _write_union_csv(out_dir / "v18_all_benchmarks_summary.csv", master_sum)
        if not args.summarize_only:
            write_manifest(
                out_dir, "v18_adaptive_cd_joint", smoke=args.smoke,
                elapsed_s=time.perf_counter() - t0,
                extra={"frozen_gamma": frozen_gamma, "frozen_kappa_scale": frozen_kappa},
            )
    print(f"\n[v18] Complete in {time.perf_counter()-t0:.1f}s -> {out_dir}")


if __name__ == "__main__":
    main()
