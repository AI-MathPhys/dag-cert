"""Experiment v24 (Program I #2 & #3): Localized Stopping on Measured GB1/TmTrpB + Expanded GB1 Adaptive LMA-CD.

Evaluates the complete predeclared 2,050-campaign MEASURED protein cohort (exact v15/v17 seeds & oracles):
  - **GB1 (1,000 campaigns):** all 50 predeclared templates x 20 seeds (801001..801020),
    strictly nesting the original 10 templates (200 campaigns).
  - **TmTrpB (1,050 campaigns):** all 21 unselected templates x 50 seeds (802001..802050).

Acquisitions evaluated (6 matched conditions):
  1. ``kg``
  2. ``gp_os``
  3. ``gp_root_info``
  4. ``cd_joint``
  5. ``adaptive_lma_cd`` (frozen cross-domain gamma*=0.75 credit-gated — completes the
     missing 1,000-campaign expanded GB1 column of Program B / v18!)
  6. ``adaptive_lma_cd_tail_coupled`` (coupled directly to Summed Tails!)

Stopping rules evaluated along EVERY matched trajectory:
  - ``full_ellipsoid`` (proper chi2_{r, 0.95} joint credible ellipsoid)
  - ``summed_tails``   (Program E V6/V7 Q_t(a) <= 0.05 with homogeneous QP refinement)
  - ``direct_posterior_risk`` (valid anytime union-bound MC posterior risk)

Reports BOTH stratified paired 95% bootstrap CIs AND hierarchical template-level 95% CIs
(50 GB1 templates; 21 TmTrpB templates), plus transparent empirical error rates on actual
measured (non-prior-drawn) landscapes with exact Clopper-Pearson 95% CIs!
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
    JointEllipsoidCertifier,
    SharedGaussianPosterior,
    SummedTailCertifier,
    check_ellipsoid_stopping,
    check_summed_tail_stopping,
    eval_direct_posterior_risk_valid,
    mc_postrisk_schedule,
    select_adaptive_ma_query,
    select_gp_arm_with_beta,
    select_tail_coupled_adaptive_lma_query,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    _hierarchical_template_boot_indices,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)
from experiment.protein_engineering.exp_matched_bed_vs_kg import (
    CAP_ASSAYS,
    DELTA,
    PRIMARY_EPS,
    _bayes_check_schedule,
)
from experiment.protein_engineering.exp_real_world_applications import GB1_TEMPLATES as ORIG_GB1_TEMPLATES
from experiment.protein_engineering.exp_real_world_validation import TRPB_TEMPLATES
from experiment.protein_engineering.exp_v15_protein_7method import (
    EXPANDED_GB1_SEEDS,
    EXPANDED_TRPB_SEEDS,
    _load_protein_problem,
    predeclared_gb1_50_templates,
)

DEST = ROOT / "results/bayesian_ucd_v1/v24_measured_proteins_localized"
V15_PROTEIN_PARQUET = ROOT / "results/bayesian_ucd_v1/v15_protein_7method/v15_protein_7method_records.parquet"
POLICIES: tuple[str, ...] = (
    "kg",
    "gp_os",
    "gp_root_info",
    "cd_joint",
    "adaptive_lma_cd",
    "adaptive_lma_cd_tail_coupled",
)
# Exact bit-identical RNG tags matching exp_v15_protein_7method.py so trajectories of
# {kg, gp_os, gp_root_info, cd_joint} are 100% bit-for-bit identical to archived v15!
_POLICY_RNG_TAG: dict[str, int] = {
    "kg": 101,
    "gp_os": 202,
    "gp_root_info": 252,
    "cd_joint": 303,
    "adaptive_lma_cd": 404,
    "adaptive_lma_cd_tail_coupled": 505,
}
MC_DRAWS = 4096
MC_ETA = 0.01
MC_DELTA_POST = 0.04


def _worker_v24(task: tuple) -> list[dict[str, Any]]:
    landscape, start_seq, policy, seeds, cap, orig_set, run_full_ell, run_mc = task
    prob, ss, l2a, kernel, prior_m, obs_s, regrets, true_means_vec, _, r_rank, regime_tag = (
        _load_protein_problem(landscape, start_seq)
    )
    pol_tag = _POLICY_RNG_TAG[policy]
    seq_code = sum((i + 1) * ord(ch) for i, ch in enumerate(start_seq))
    is_orig = start_seq in orig_set
    is_tail_coupled = (policy == "adaptive_lma_cd_tail_coupled") or (not run_full_ell)

    rows: list[dict[str, Any]] = []
    for seed in seeds:
        t_start = time.perf_counter()
        post = SharedGaussianPosterior(kernel, prior_m, obs_s, delta=DELTA, contrast_rank=r_rank)
        beta_95 = float(post.beta())
        ell_cert = JointEllipsoidCertifier(ss, epsilon=PRIMARY_EPS, solver="colgen_lazy", exact_linear_mean=False)
        st_cert = SummedTailCertifier(
            ss, epsilon=PRIMARY_EPS, delta=DELTA, max_pool=24, max_qp_outsiders=20, optimize_qp=True, check_singular=False
        )
        pstate = AdaptiveProgressState()
        cert_cache: dict[int, Any] = {}
        oracle = prob.oracle(seed)
        acq_rng = np.random.default_rng((seed * 1000003 + pol_tag * 9176 + seq_code) & 0xFFFFFFFFFFFFFFFF)
        mc_rng = np.random.default_rng((seed * 1000003 + pol_tag * 7919 + 42) & 0xFFFFFFFFFFFFFFFF)

        rec_ell: dict[str, Any] | None = None
        rec_st: dict[str, Any] | None = None
        rec_mc: dict[str, Any] | None = None
        acq_s = 0.0
        cert_s_ell = 0.0
        cert_s_st = 0.0
        cert_s_mc = 0.0
        mc_idx = 0

        def _pack(srule: str, steps: int, ok: bool, act: int, ct: float) -> dict[str, Any]:
            tr = float(regrets[act])
            return {
                "dataset": landscape,
                "condition": regime_tag,
                "template_id": start_seq,
                "is_orig_10_gb1": bool(is_orig),
                "seed": int(seed),
                "policy": policy,
                "stopping_rule": srule,
                "n_evaluations": int(steps) if ok else int(cap),
                "certified": bool(ok),
                "recommended_root": int(act),
                "true_root_regret": round(tr, 6),
                "false_certificate": bool(ok and tr > PRIMARY_EPS + 1e-12),
                "acq_time_s": round(acq_s, 5),
                "cert_time_s": round(ct, 5),
                "total_runtime_s": round(time.perf_counter() - t_start, 5),
            }

        for step in range(1, cap + 1):
            t_done = step - 1
            if t_done > 0 and _bayes_check_schedule(t_done, cap):
                cert_cache.clear()
                if rec_st is None:
                    ts0 = time.perf_counter()
                    ok_s, act_s, _, _ = check_summed_tail_stopping(st_cert, post.mean, post.sigma_mat)
                    cert_s_st += time.perf_counter() - ts0
                    if ok_s:
                        rec_st = _pack("summed_tails", t_done, True, act_s, cert_s_st)

                if (not is_tail_coupled) and rec_ell is None:
                    te0 = time.perf_counter()
                    ok_e, act_e, _ = check_ellipsoid_stopping(
                        ell_cert, ss, post.mean, post.sigma_mat, beta_95, PRIMARY_EPS
                    )
                    cert_s_ell += time.perf_counter() - te0
                    if ok_e:
                        rec_ell = _pack("full_ellipsoid", t_done, True, act_e, cert_s_ell)

            if run_mc and rec_mc is None and t_done > 0 and mc_postrisk_schedule(t_done, cap):
                mc_idx += 1
                tm0 = time.perf_counter()
                ok_m, act_m, _, _ = eval_direct_posterior_risk_valid(
                    post.mean, post.sigma_mat, ss.supports, PRIMARY_EPS, mc_idx,
                    n_mc=MC_DRAWS, eta=MC_ETA, delta_post=MC_DELTA_POST, rng=mc_rng,
                )
                cert_s_mc += time.perf_counter() - tm0
                if ok_m:
                    rec_mc = _pack("direct_posterior_risk", t_done, True, act_m, cert_s_mc)

            mc_done = (not run_mc) or (rec_mc is not None)
            if is_tail_coupled:
                if rec_st is not None and mc_done:
                    break
            else:
                if rec_ell is not None and rec_st is not None and mc_done:
                    break

            ta0 = time.perf_counter()
            if policy == "adaptive_lma_cd":
                cached_rc: tuple[int, Any] | None = None
                means = post.mean
                sig = post.sigma_mat
                stds = np.sqrt(np.maximum(1e-18, np.diag(sig)))
                u_ell = means + beta_95 * stds
                y_opt_m = int(np.argmax(u_ell))
                cont_m = l2a[y_opt_m]
                if cert_cache and int(next(iter(cert_cache.keys()))) in cont_m:
                    kb = int(next(iter(cert_cache.keys())))
                    cached_rc = (kb, cert_cache[kb])
                else:
                    kb = max(cont_m, key=lambda b: (float(np.max(means[ss.supports[b]])), -b))
                    cb_m = ell_cert.certify_action_gp(
                        action=int(kb), means=means, sigma_mat=sig, beta=beta_95, stop_if_above_eps=True
                    )
                    cert_cache.clear()
                    cert_cache[int(kb)] = cb_m
                    cached_rc = (int(kb), cb_m)
                sel = select_adaptive_ma_query(
                    supports=ss,
                    leaf_to_actions=l2a,
                    posterior=post,
                    certifier=ell_cert,
                    beta=beta_95,
                    epsilon=PRIMARY_EPS,
                    step_idx=t_done,
                    objective="lma_cubic",
                    gamma=0.75,
                    kappa_scale=0.5,
                    gate_mode="credit",
                    credit_cap=4.0,
                    progress_state=pstate,
                    cd_stop_if_above_eps=True,
                    cached_root_cert=cached_rc,
                    root_selection_mode="mean_tiebreak",
                    use_cpp=True,
                )
                arm = int(sel.arm)
            elif policy == "adaptive_lma_cd_tail_coupled":
                sel = select_tail_coupled_adaptive_lma_query(
                    supports=ss,
                    leaf_to_actions=l2a,
                    posterior=post,
                    st_certifier=st_cert,
                    delta=DELTA,
                    epsilon=PRIMARY_EPS,
                    step_idx=t_done,
                    gamma=0.75,
                    credit_cap=4.0,
                    progress_state=pstate,
                    use_cpp=True,
                )
                arm = int(sel.arm)
            else:
                arm = select_gp_arm_with_beta(
                    policy, ss, l2a, post, ell_cert, beta=beta_95, epsilon=PRIMARY_EPS, step=step, delta=DELTA, rng=acq_rng
                )
            acq_s += time.perf_counter() - ta0

            y = float(oracle.sample(ss.leaves[arm]))
            post.observe(arm, y)

        emp_a = int(np.argmax([float(np.max(post.mean[sup])) for sup in ss.supports]))
        if rec_st is None:
            ts0 = time.perf_counter()
            ok_s, act_s, _, _ = check_summed_tail_stopping(st_cert, post.mean, post.sigma_mat)
            cert_s_st += time.perf_counter() - ts0
            rec_st = _pack("summed_tails", cap, ok_s, act_s if ok_s else emp_a, cert_s_st)
        rows.append(rec_st)

        if run_mc:
            if rec_mc is None:
                mc_idx += 1
                tm0 = time.perf_counter()
                ok_m, act_m, _, _ = eval_direct_posterior_risk_valid(
                    post.mean, post.sigma_mat, ss.supports, PRIMARY_EPS, mc_idx,
                    n_mc=MC_DRAWS, eta=MC_ETA, delta_post=MC_DELTA_POST, rng=mc_rng,
                )
                cert_s_mc += time.perf_counter() - tm0
                rec_mc = _pack("direct_posterior_risk", cap, ok_m, act_m if ok_m else emp_a, cert_s_mc)
            rows.append(rec_mc)

        if not is_tail_coupled:
            if rec_ell is None:
                te0 = time.perf_counter()
                ok_e, act_e, _ = check_ellipsoid_stopping(
                    ell_cert, ss, post.mean, post.sigma_mat, beta_95, PRIMARY_EPS
                )
                cert_s_ell += time.perf_counter() - te0
                rec_ell = _pack("full_ellipsoid", cap, ok_e, act_e if ok_e else emp_a, cert_s_ell)
            rows.append(rec_ell)
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _hier_ratio_ci(
    a_df: pd.DataFrame, b_df: pd.DataFrame, rng: np.random.Generator, n_boot: int = 5000
) -> tuple[float, float, float]:
    """Hierarchical template-level paired ratio bootstrap CI."""
    a_s = a_df.sort_values(["template_id", "seed"]).reset_index(drop=True)
    b_s = b_df.sort_values(["template_id", "seed"]).reset_index(drop=True)
    va = a_s["n_evaluations"].to_numpy(dtype=np.float64)
    vb = b_s["n_evaluations"].to_numpy(dtype=np.float64)
    tmpls = a_s["template_id"].to_numpy()
    boot_idx = _hierarchical_template_boot_indices(tmpls, n_boot, int(rng.integers(0, 2**31 - 1)))
    return _boot_ratio_ci(va, vb, boot_idx)


def _summarize_v24(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(202624)
    out: dict[str, Any] = {"datasets": {}}

    cohorts = [
        ("gb1_all50", df[df["dataset"] == "gb1"]),
        ("gb1_orig10", df[(df["dataset"] == "gb1") & (df["is_orig_10_gb1"])]),
        ("trpb_all21", df[df["dataset"] == "trpb"]),
    ]
    for cname, cdf in cohorts:
        if len(cdf) == 0:
            continue
        c_out: dict[str, Any] = {"cells": {}, "paired_st_vs_ell": {}, "paired_vs_cd_joint": {}}
        for (pol, srule), gdf in cdf.groupby(["policy", "stopping_rule"]):
            ev = gdf["n_evaluations"].to_numpy(dtype=np.float64)
            cert = gdf["certified"].to_numpy(dtype=bool)
            fc = gdf["false_certificate"].to_numpy(dtype=bool)
            n_tot = len(gdf)
            n_cert = int(np.sum(cert))
            n_fc = int(np.sum(fc))
            mm, mlo, mhi = _b_mean(ev, rng, n_boot=5000)
            cp_lo, cp_hi = cp_two_sided_95(n_fc, n_tot)
            cpr_lo, cpr_hi = cp_two_sided_95(n_fc, max(1, n_cert)) if n_cert > 0 else (0.0, 1.0)
            c_out["cells"][f"{pol}__{srule}"] = {
                "n_total": n_tot,
                "n_certified": n_cert,
                "cert_rate": round(n_cert / max(1, n_tot), 5),
                "mean_evals": round(mm, 2),
                "mean_evals_ci95": [round(mlo, 2), round(mhi, 2)],
                "median_evals": round(float(np.median(ev)), 2),
                "n_false_certs": n_fc,
                "overall_err_rate": round(n_fc / max(1, n_tot), 5),
                "overall_err_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
                "cond_err_rate_given_cert": round(n_fc / max(1, n_cert), 5) if n_cert > 0 else None,
                "cond_err_cp95": [round(cpr_lo, 5), round(cpr_hi, 5)] if n_cert > 0 else None,
                "mean_runtime_s": round(float(gdf["total_runtime_s"].mean()), 4),
            }

        for pol in cdf["policy"].unique():
            ge = cdf[(cdf["policy"] == pol) & (cdf["stopping_rule"] == "full_ellipsoid")]
            gs = cdf[(cdf["policy"] == pol) & (cdf["stopping_rule"] == "summed_tails")]
            if len(ge) == len(gs) and len(ge) > 0:
                rm, rlo, rhi = _b_ratio(
                    gs.sort_values(["template_id", "seed"])["n_evaluations"].to_numpy(dtype=np.float64),
                    ge.sort_values(["template_id", "seed"])["n_evaluations"].to_numpy(dtype=np.float64),
                    rng,
                    n_boot=5000,
                )
                hm, hlo, hhi = _hier_ratio_ci(gs, ge, rng, n_boot=5000)
                c_out["paired_st_vs_ell"][pol] = {
                    "ratio_st_over_ell": round(rm, 4),
                    "paired_ci95": [round(rlo, 4), round(rhi, 4)],
                    "hier_template_ci95": [round(hlo, 4), round(hhi, 4)],
                }

        for srule in ("full_ellipsoid", "summed_tails", "direct_posterior_risk"):
            ref = cdf[(cdf["policy"] == "cd_joint") & (cdf["stopping_rule"] == srule)]
            if len(ref) == 0:
                continue
            for pol in cdf["policy"].unique():
                if pol == "cd_joint":
                    continue
                cand = cdf[(cdf["policy"] == pol) & (cdf["stopping_rule"] == srule)]
                if len(cand) == len(ref) and len(ref) > 0:
                    rm, rlo, rhi = _b_ratio(
                        cand.sort_values(["template_id", "seed"])["n_evaluations"].to_numpy(dtype=np.float64),
                        ref.sort_values(["template_id", "seed"])["n_evaluations"].to_numpy(dtype=np.float64),
                        rng,
                        n_boot=5000,
                    )
                    hm, hlo, hhi = _hier_ratio_ci(cand, ref, rng, n_boot=5000)
                    c_out["paired_vs_cd_joint"][f"{pol}__{srule}"] = {
                        "ratio_over_cd_joint": round(rm, 4),
                        "paired_ci95": [round(rlo, 4), round(rhi, 4)],
                        "hier_template_ci95": [round(hlo, 4), round(hhi, 4)],
                    }
        out["datasets"][cname] = c_out
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v24: Measured GB1/TmTrpB Localized Stopping + Expanded GB1 Adaptive LMA-CD")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(56, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    orig_set = set(ORIG_GB1_TEMPLATES)

    tasks: list[tuple] = []
    v15_pols = ("kg", "gp_os", "gp_root_info", "cd_joint")
    if args.smoke:
        for pol in POLICIES:
            rfe = pol in ("adaptive_lma_cd",)
            tasks.append(("gb1", ORIG_GB1_TEMPLATES[0], pol, list(EXPANDED_GB1_SEEDS[:2]), 2000, orig_set, rfe, True))
            tasks.append(("trpb", TRPB_TEMPLATES[0], pol, list(EXPANDED_TRPB_SEEDS[:2]), 2000, orig_set, rfe, True))
    else:
        gb1_50 = predeclared_gb1_50_templates()
        audit_gb1 = set(gb1_50[:10])
        audit_trpb = set(TRPB_TEMPLATES[:10])
        # For {kg, gp_os, gp_root_info, cd_joint}, trajectories are 100% bit-identical to archived v15:
        # run summed_tails fresh across all 2,050 campaigns, run direct_posterior_risk on a 160-pair
        # parity-audit subset to assert 100.00% bit-exact agreement with v15, and join archived v15
        # full_ellipsoid + direct_posterior_risk rows cleanly (zero duplicate rows!).
        # For adaptive_lma_cd, run ALL THREE rules (summed_tails, direct_posterior_risk, full_ellipsoid
        # cap=25,000) across all 1,000 GB1 + 1,050 TmTrpB campaigns (completing expanded GB1 of v18!).
        # For adaptive_lma_cd_tail_coupled, run summed_tails + direct_posterior_risk across all 2,050!
        for seq in gb1_50:
            for pol in POLICIES:
                rfe = pol == "adaptive_lma_cd"
                if pol in v15_pols:
                    if seq in audit_gb1:
                        tasks.append(("gb1", seq, pol, list(EXPANDED_GB1_SEEDS[:2]), CAP_ASSAYS, orig_set, False, True))
                        tasks.append(("gb1", seq, pol, list(EXPANDED_GB1_SEEDS[2:10]), CAP_ASSAYS, orig_set, False, False))
                        tasks.append(("gb1", seq, pol, list(EXPANDED_GB1_SEEDS[10:]), CAP_ASSAYS, orig_set, False, False))
                    else:
                        for start in range(0, len(EXPANDED_GB1_SEEDS), 10):
                            tasks.append(
                                ("gb1", seq, pol, list(EXPANDED_GB1_SEEDS[start : start + 10]), CAP_ASSAYS, orig_set, False, False)
                            )
                else:
                    chunk_sz = 5 if rfe else 10
                    for start in range(0, len(EXPANDED_GB1_SEEDS), chunk_sz):
                        tasks.append(
                            ("gb1", seq, pol, list(EXPANDED_GB1_SEEDS[start : start + chunk_sz]), CAP_ASSAYS, orig_set, rfe, True)
                        )
        for seq in TRPB_TEMPLATES:
            for pol in POLICIES:
                rfe = pol == "adaptive_lma_cd"
                if pol in v15_pols:
                    if seq in audit_trpb:
                        tasks.append(("trpb", seq, pol, list(EXPANDED_TRPB_SEEDS[:2]), CAP_ASSAYS, orig_set, False, True))
                        tasks.append(("trpb", seq, pol, list(EXPANDED_TRPB_SEEDS[2:10]), CAP_ASSAYS, orig_set, False, False))
                        for start in range(10, len(EXPANDED_TRPB_SEEDS), 10):
                            tasks.append(
                                ("trpb", seq, pol, list(EXPANDED_TRPB_SEEDS[start : start + 10]), CAP_ASSAYS, orig_set, False, False)
                            )
                    else:
                        for start in range(0, len(EXPANDED_TRPB_SEEDS), 10):
                            tasks.append(
                                ("trpb", seq, pol, list(EXPANDED_TRPB_SEEDS[start : start + 10]), CAP_ASSAYS, orig_set, False, False)
                            )
                else:
                    for start in range(0, len(EXPANDED_TRPB_SEEDS), 10):
                        tasks.append(
                            ("trpb", seq, pol, list(EXPANDED_TRPB_SEEDS[start : start + 10]), CAP_ASSAYS, orig_set, rfe, True)
                        )

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v24, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            all_rows.extend(fut.result())
            if idx % 50 == 0 or idx == len(futs):
                print(
                    f"[v24] {idx}/{len(futs)} chunks done ({len(all_rows)} rows, {time.perf_counter()-t0:.1f}s)",
                    flush=True,
                )

    df = pd.DataFrame(all_rows)
    parity_info: dict[str, Any] = {}
    # Join bit-identical archived v15 full_ellipsoid + direct_posterior_risk rows for {kg, gp_os, gp_root_info, cd_joint}
    if not args.smoke:
        if not V15_PROTEIN_PARQUET.is_file():
            raise FileNotFoundError(f"Expected archived v15 parquet at {V15_PROTEIN_PARQUET}")
        v15 = pd.read_parquet(V15_PROTEIN_PARQUET)

        # 1. Verify 100% bit-exact parity on the 160-pair fresh direct_posterior_risk audit slice!
        v15_mc_all = v15[
            (v15["stopping_rule"] == "direct_posterior_risk")
            & (v15["acquisition_method"].isin(list(v15_pols)))
        ].copy()
        v24_mc_audit = df[
            (df["stopping_rule"] == "direct_posterior_risk")
            & (df["policy"].isin(list(v15_pols)))
        ][["dataset", "template_id", "seed", "policy", "n_evaluations", "recommended_root", "certified"]]
        v15_mc_key = v15_mc_all[
            ["dataset", "template_id", "seed", "acquisition_method", "n_evaluations", "recommended_root", "certified"]
        ].rename(
            columns={
                "acquisition_method": "policy",
                "n_evaluations": "v15_evals",
                "recommended_root": "v15_root",
                "certified": "v15_cert",
            }
        )
        chk = v24_mc_audit.merge(v15_mc_key, on=["dataset", "template_id", "seed", "policy"], how="inner")
        exact_match = (
            float(
                np.mean(
                    (chk["n_evaluations"] == chk["v15_evals"])
                    & (chk["recommended_root"] == chk["v15_root"])
                    & (chk["certified"] == chk["v15_cert"])
                )
            )
            if len(chk)
            else 0.0
        )
        print(f"[v24] Parity audit vs archived v15 direct_posterior_risk: {exact_match*100:.2f}% over {len(chk)} pairs", flush=True)
        parity_info = {"v15_parity_exact_match": exact_match, "v15_parity_n_pairs": int(len(chk))}
        if len(chk) == 0 or exact_match < 1.0 - 1e-12:
            raise RuntimeError(f"v15 parity check failed: {exact_match} over {len(chk)} pairs")

        # Drop audit MC rows for v15_pols before joining complete v15 MC + full_ellipsoid tables cleanly
        df = df[~((df["stopping_rule"] == "direct_posterior_risk") & (df["policy"].isin(list(v15_pols))))].copy()

        v15_both = v15[
            (v15["stopping_rule"].isin(["credible_ellipsoid_chi95", "direct_posterior_risk"]))
            & (v15["acquisition_method"].isin(list(v15_pols)))
        ].copy()
        v15_joined = pd.DataFrame(
            {
                "dataset": v15_both["dataset"].astype(str),
                "condition": v15_both["condition"].astype(str),
                "template_id": v15_both["template_id"].astype(str),
                "is_orig_10_gb1": v15_both["template_id"].isin(orig_set),
                "seed": v15_both["seed"].astype(int),
                "policy": v15_both["acquisition_method"].astype(str),
                "stopping_rule": v15_both["stopping_rule"].replace({"credible_ellipsoid_chi95": "full_ellipsoid"}).astype(str),
                "n_evaluations": v15_both["n_evaluations"].astype(int),
                "certified": v15_both["certified"].astype(bool),
                "recommended_root": v15_both["recommended_root"].astype(int),
                "true_root_regret": v15_both["true_root_regret"].astype(float),
                "false_certificate": v15_both["false_certificate"].astype(bool),
                "acq_time_s": v15_both["acquisition_time_s"].astype(float),
                "cert_time_s": v15_both["certificate_time_s"].astype(float),
                "total_runtime_s": v15_both["total_runtime_s"].astype(float),
            }
        )
        df = pd.concat([df, v15_joined], ignore_index=True)
    csv_path = args.out_dir / "v24_measured_proteins_localized_runs.csv"
    pq_path = args.out_dir / "v24_measured_proteins_localized_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v24(df)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    summary.update(parity_info)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v24_measured_proteins_localized",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/protein_engineering/exp_v24_measured_proteins_localized_and_gb1.py", "policies": list(POLICIES), "cap": CAP_ASSAYS, "eps": PRIMARY_EPS, "delta": DELTA},
    )
    print(f"[v24] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
