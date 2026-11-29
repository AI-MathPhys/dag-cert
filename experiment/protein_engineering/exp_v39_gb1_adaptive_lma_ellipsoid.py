"""Experiment v39: Expanded 50-Template GB1 Fresh-Dual Adaptive LMA-CD Ellipsoidal Benchmark.

Completes the one missing acquisition entry in the consistent 8-method matched ellipsoidal
benchmark across all domains (v15 7-method baseline + v18 fresh conic-dual Adaptive LMA-CD):
  - Cohort: exact predeclared 50-template GB1 cohort x 20 seeds (801001..801020) = 1,000 paired
    campaigns (strictly nesting the original 10-template / 200-campaign cohort).
  - Stopping rules evaluated simultaneously on every fresh-dual Adaptive LMA-CD trajectory:
      1. `credible_ellipsoid_chi95` (primary; beta = sqrt(chi2_{r, 0.95}), eps = 0.015, delta = 0.05,
         cap = 25,000 — 100% matched to v15_protein_7method & v18_adaptive_cd_joint).
      2. `summed_tails` (localized Bayesian summed-tail certificate — 100% matched to v24).
      3. `direct_posterior_risk` (anytime union-bound MC posterior risk, N_MC = 4096, eta = 0.01,
         delta_post = 0.04 — 100% matched to v15 & v24).
  - Acquisition: exact frozen v18 Adaptive LMA-CD (`objective="lma_cubic"`, `gamma=0.75`,
    `kappa_scale=0.5`, `gate_mode="credit"`, `credit_cap=4.0`, `cd_stop_if_above_eps=True`,
    `cached_root_cert=None` [FRESH conic duals at every step!], `root_selection_mode="mean_tiebreak"`).

Directly reconciles v24's cached-dual GB1 run (`24,072`, `13.6%` cert) against fresh-dual
Adaptive LMA-CD and pairs all 1,000 campaigns against archived v15 (`gp_ucb`, `gp_ts`, `gp_ei`,
`kg`, `gp_os`, `gp_root_info`, `cd_joint`) with paired & hierarchical template-level 95% CIs
(10,000 resamples) plus exact certification-probability curve checkpoints F_cert(b) = Pr(tau <= b).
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
import shutil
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
    contrast_ellipsoid_coverage,
    eval_direct_posterior_risk_valid,
    mc_postrisk_schedule,
    select_adaptive_ma_query,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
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
from experiment.protein_engineering.exp_real_world_applications import (
    GB1_TEMPLATES as ORIG_GB1_TEMPLATES,
)
from experiment.protein_engineering.exp_v15_protein_7method import (
    EXPANDED_GB1_SEEDS,
    _load_protein_problem,
    predeclared_gb1_50_templates,
)

DEST = ROOT / "results/bayesian_ucd_v1/v39_gb1_adaptive_lma_fresh"
V15_PROTEIN_PARQUET = ROOT / "results/bayesian_ucd_v1/v15_protein_7method/v15_protein_7method_records.parquet"
V24_PROTEIN_PARQUET = ROOT / "results/bayesian_ucd_v1/v24_measured_proteins_localized/v24_measured_proteins_localized_runs.parquet"

MC_DRAWS = 4096
MC_ETA = 0.01
MC_DELTA_POST = 0.04
POL_TAG = 404  # Matches v24 adaptive_lma_cd RNG tag for direct fresh-vs.-cached MC parity
BUDGET_GRID: tuple[int, ...] = (2500, 5000, 7500, 10000, 12500, 15000, 17500, 20000, 22500, 25000)


@lru_cache(maxsize=64)
def _cached_gb1_problem(start_seq: str) -> tuple:
    return _load_protein_problem("gb1", start_seq)


def _worker_gb1_seed(task: tuple[str, int, int, bool, str | None]) -> list[dict[str, Any]]:
    start_seq, seed, cap, is_orig, ckpt_dir_s = task
    ckpt_path: Path | None = None
    if ckpt_dir_s is not None:
        ckpt_path = Path(ckpt_dir_s) / f"{start_seq}__{seed}.json"
        if ckpt_path.is_file():
            return json.loads(ckpt_path.read_text(encoding="utf-8"))

    t_start = time.perf_counter()
    prob, ss, l2a, kernel, prior_m, obs_s, regrets, true_means_vec, _, r_rank, regime_tag = (
        _cached_gb1_problem(start_seq)
    )
    post = SharedGaussianPosterior(kernel, prior_m, obs_s, delta=DELTA, contrast_rank=r_rank)
    beta_95 = float(post.beta())
    ell_cert = JointEllipsoidCertifier(ss, epsilon=PRIMARY_EPS, solver="colgen_lazy", exact_linear_mean=False)
    st_cert = SummedTailCertifier(
        ss, epsilon=PRIMARY_EPS, delta=DELTA, max_pool=24, max_qp_outsiders=20, optimize_qp=True, check_singular=False
    )
    pstate = AdaptiveProgressState()
    oracle = prob.oracle(seed)
    mc_rng = np.random.default_rng((int(seed) * 1000003 + POL_TAG * 7919 + 42) & 0xFFFFFFFFFFFFFFFF)

    rec_ell: dict[str, Any] | None = None
    rec_st: dict[str, Any] | None = None
    rec_mc: dict[str, Any] | None = None
    acq_s = 0.0
    cert_s_ell = 0.0
    cert_s_st = 0.0
    cert_s_mc = 0.0
    mc_idx = 0
    in_queries = 0
    sg_count = 0
    ma_count = 0
    leaves = ss.leaves

    def _pack(srule: str, steps: int, ok: bool, act: int, ct: float, check_cov: bool = False) -> dict[str, Any]:
        tr = float(regrets[act])
        cov_bool = True
        mahal = 0.0
        if check_cov:
            cov_b, q_sqrt = contrast_ellipsoid_coverage(post.mean, post.sigma_mat, beta_95, true_means_vec)
            cov_bool = bool(cov_b)
            mahal = round(float(q_sqrt), 4)
        return {
            "dataset": "gb1",
            "condition": regime_tag,
            "template_id": start_seq,
            "is_orig_10_gb1": bool(is_orig),
            "seed": int(seed),
            "acquisition_method": "adaptive_lma_cd_fresh",
            "stopping_rule": srule,
            "epsilon": float(PRIMARY_EPS),
            "delta": float(DELTA),
            "budget": int(cap),
            "n_evaluations": int(steps) if ok else int(cap),
            "certified": bool(ok),
            "recommended_root": int(act),
            "true_root_regret": round(tr, 6),
            "false_certificate": bool(ok and tr > PRIMARY_EPS + 1e-12),
            "joint_coverage": cov_bool if check_cov else None,
            "contrast_mahal": mahal if check_cov else None,
            "inside_query_frac": round(float(in_queries) / max(1, int(steps)), 4),
            "safeguard_frac": round(float(sg_count) / max(1, int(steps)), 4),
            "ma_used_frac": round(float(ma_count) / max(1, int(steps)), 4),
            "acq_time_s": round(acq_s, 4),
            "cert_time_s": round(ct, 4),
            "total_runtime_s": round(acq_s + ct, 4),
        }

    for step in range(1, int(cap) + 1):
        t_done = step - 1
        if t_done > 0 and _bayes_check_schedule(t_done, int(cap)):
            if rec_st is None:
                ts0 = time.perf_counter()
                ok_s, act_s, _, _ = check_summed_tail_stopping(st_cert, post.mean, post.sigma_mat)
                cert_s_st += time.perf_counter() - ts0
                if ok_s:
                    rec_st = _pack("summed_tails", t_done, True, act_s, cert_s_st, check_cov=False)
            if rec_ell is None:
                te0 = time.perf_counter()
                ok_e, act_e, _ = check_ellipsoid_stopping(
                    ell_cert, ss, post.mean, post.sigma_mat, beta_95, PRIMARY_EPS
                )
                cert_s_ell += time.perf_counter() - te0
                if ok_e:
                    rec_ell = _pack("credible_ellipsoid_chi95", t_done, True, act_e, cert_s_ell, check_cov=True)

        if t_done > 0 and rec_mc is None and mc_postrisk_schedule(t_done, int(cap)):
            mc_idx += 1
            tm0 = time.perf_counter()
            ok_m, act_m, _, _ = eval_direct_posterior_risk_valid(
                post.mean, post.sigma_mat, ss.supports, PRIMARY_EPS, mc_idx,
                n_mc=MC_DRAWS, eta=MC_ETA, delta_post=MC_DELTA_POST, rng=mc_rng,
            )
            cert_s_mc += time.perf_counter() - tm0
            if ok_m:
                rec_mc = _pack("direct_posterior_risk", t_done, True, act_m, cert_s_mc, check_cov=False)

        if rec_ell is not None and rec_st is not None and rec_mc is not None:
            break

        ta0 = time.perf_counter()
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
            cached_root_cert=None,  # FRESH conic duals at every step (exact v18/v33 spec)
            root_selection_mode="mean_tiebreak",
            use_cpp=True,
        )
        acq_s += time.perf_counter() - ta0

        arm = int(sel.arm)
        if sel.inside_support:
            in_queries += 1
        if sel.safeguard_triggered:
            sg_count += 1
        if sel.used_ma_query:
            ma_count += 1
        post.observe(arm, float(oracle.sample(leaves[arm])))

    # Final check at cap if uncensored right on the boundary
    if rec_ell is None:
        te0 = time.perf_counter()
        ok_e, act_e, _ = check_ellipsoid_stopping(ell_cert, ss, post.mean, post.sigma_mat, beta_95, PRIMARY_EPS)
        cert_s_ell += time.perf_counter() - te0
        rec_ell = _pack("credible_ellipsoid_chi95", int(cap), bool(ok_e), act_e, cert_s_ell, check_cov=True)
    emp_act = int(max(range(ss.k), key=lambda a: (float(np.max(post.mean[ss.supports[a]])), -a)))
    if rec_st is None:
        rec_st = _pack("summed_tails", int(cap), False, emp_act, cert_s_st, check_cov=False)
    if rec_mc is None:
        rec_mc = _pack("direct_posterior_risk", int(cap), False, emp_act, cert_s_mc, check_cov=False)

    out_rows = [rec_ell, rec_st, rec_mc]
    if ckpt_path is not None:
        tmp = ckpt_path.with_suffix(".tmp")
        tmp.write_text(json.dumps(out_rows), encoding="utf-8")
        tmp.replace(ckpt_path)
    return out_rows


def _paired_and_hier_ratio(
    df_new: pd.DataFrame,
    df_ref: pd.DataFrame,
    *,
    rng: np.random.Generator,
    n_boot: int = 10000,
) -> dict[str, Any]:
    """Compute paired & hierarchical template-level 95% bootstrap ratio CIs on exact (template_id, seed) pairs."""
    m = df_new[["template_id", "seed", "n_evaluations", "certified"]].merge(
        df_ref[["template_id", "seed", "n_evaluations", "certified"]],
        on=["template_id", "seed"],
        suffixes=("_new", "_ref"),
    )
    if len(m) == 0:
        return {}
    x = m["n_evaluations_new"].to_numpy(dtype=np.float64)
    y = m["n_evaluations_ref"].to_numpy(dtype=np.float64)
    n = len(m)
    ratio = float(np.mean(x) / max(1e-12, float(np.mean(y))))
    speedup = float(np.mean(y) / max(1e-12, float(np.mean(x))))

    # Paired bootstrap
    idx_p = rng.integers(0, n, size=(n_boot, n))
    p_rats = np.mean(x[idx_p], axis=1) / np.maximum(1e-12, np.mean(y[idx_p], axis=1))
    p_lo, p_hi = float(np.quantile(p_rats, 0.025)), float(np.quantile(p_rats, 0.975))

    # Hierarchical template-level bootstrap
    tmpls = m["template_id"].astype(str).to_numpy()
    h_idx = _hierarchical_template_boot_indices(tmpls, n_boot, rng)
    h_rats = np.mean(x[h_idx], axis=1) / np.maximum(1e-12, np.mean(y[h_idx], axis=1))
    h_lo, h_hi = float(np.quantile(h_rats, 0.025)), float(np.quantile(h_rats, 0.975))

    cert_diff_pp = 100.0 * (float(m["certified_new"].mean()) - float(m["certified_ref"].mean()))
    return {
        "n_pairs": int(n),
        "mean_new": round(float(np.mean(x)), 1),
        "mean_ref": round(float(np.mean(y)), 1),
        "ratio_new_over_ref": round(ratio, 4),
        "speedup_ref_over_new": round(speedup, 4),
        "paired_ratio_ci95": [round(p_lo, 4), round(p_hi, 4)],
        "hier_ratio_ci95": [round(h_lo, 4), round(h_hi, 4)],
        "cert_rate_new_pct": round(100.0 * float(m["certified_new"].mean()), 2),
        "cert_rate_ref_pct": round(100.0 * float(m["certified_ref"].mean()), 2),
        "cert_gain_pp": round(cert_diff_pp, 2),
    }


def _cert_curve(df: pd.DataFrame) -> dict[str, float]:
    ev = df["n_evaluations"].to_numpy(dtype=np.float64)
    ok = df["certified"].to_numpy(dtype=bool)
    return {str(b): round(100.0 * float(np.mean(ok & (ev <= b))), 2) for b in BUDGET_GRID}


def _summarize_v39(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {"cohorts": {}, "paired_comparisons": {}, "cert_curves_full50": {}}

    def _agg(sub: pd.DataFrame) -> dict[str, Any]:
        ev = sub["n_evaluations"].to_numpy(dtype=np.float64)
        m_ev, lo_ev, hi_ev = _boot_mean_ci(ev, rng.integers(0, len(ev), size=(5000, len(ev))))
        n_fc = int(sub["false_certificate"].sum())
        fc_lo, fc_hi = cp_two_sided_95(n_fc, len(sub))
        d = {
            "n": int(len(sub)),
            "n_templates": int(sub["template_id"].nunique()),
            "restricted_mean": round(m_ev, 1),
            "median_evals": round(float(np.median(ev)), 1),
            "ci95": [round(lo_ev, 1), round(hi_ev, 1)],
            "cert_rate_pct": round(100.0 * float(sub["certified"].mean()), 2),
            "false_cert_count": n_fc,
            "emp_error_pct": round(100.0 * float(n_fc) / len(sub), 3),
            "emp_error_cp95_pct": [round(100.0 * fc_lo, 3), round(100.0 * fc_hi, 3)],
            "mean_inside_frac": round(float(sub["inside_query_frac"].mean()), 4),
            "mean_safeguard_frac": round(float(sub["safeguard_frac"].mean()), 4),
            "mean_ma_used_frac": round(float(sub["ma_used_frac"].mean()), 4),
            "mean_runtime_s": round(float(sub["total_runtime_s"].mean()), 2),
        }
        cov_vals = sub["joint_coverage"].dropna()
        if len(cov_vals) > 0:
            d["joint_coverage_pct"] = round(100.0 * float(cov_vals.astype(bool).mean()), 2)
        return d

    slices = (
        ("full50", df),
        ("orig10", df[df["is_orig_10_gb1"]]),
        ("single_peak", df[df["condition"] == "single_peak"]),
        ("epistatic_ridge", df[df["condition"] == "epistatic_ridge"]),
    )
    for sname, sdf in slices:
        if len(sdf) == 0:
            continue
        out["cohorts"][sname] = {}
        for sr, g in sdf.groupby("stopping_rule"):
            out["cohorts"][sname][str(sr)] = _agg(g)

    # Exact paired comparisons against archived v15 (7 methods) & v24 (cached Adaptive LMA-CD)
    if V15_PROTEIN_PARQUET.is_file() and V24_PROTEIN_PARQUET.is_file():
        df15 = pd.read_parquet(V15_PROTEIN_PARQUET)
        df15_gb1 = df15[df15["dataset"] == "gb1"]
        df24 = pd.read_parquet(V24_PROTEIN_PARQUET)
        df24_gb1 = df24[df24["dataset"] == "gb1"]

        # 1. Primary credible_ellipsoid_chi95 comparisons on full50, orig10, single_peak, epistatic_ridge
        for sname, sdf in slices:
            ell_new = sdf[sdf["stopping_rule"] == "credible_ellipsoid_chi95"]
            if len(ell_new) == 0:
                continue
            comp_s: dict[str, Any] = {}
            for ref_m in ("cd_joint", "gp_root_info", "gp_os", "kg"):
                ref_df = df15_gb1[
                    (df15_gb1["stopping_rule"] == "credible_ellipsoid_chi95")
                    & (df15_gb1["acquisition_method"] == ref_m)
                ]
                comp_s[f"vs_v15_{ref_m}"] = _paired_and_hier_ratio(ell_new, ref_df, rng=rng)
            ref_v24_ell = df24_gb1[
                (df24_gb1["stopping_rule"] == "full_ellipsoid") & (df24_gb1["policy"] == "adaptive_lma_cd")
            ]
            comp_s["vs_v24_adaptive_lma_cached"] = _paired_and_hier_ratio(ell_new, ref_v24_ell, rng=rng)
            out["paired_comparisons"][f"ellipsoid__{sname}"] = comp_s

        # 2. Localized stopping (summed_tails & direct_posterior_risk) fresh vs. cached & vs. CD-Joint on full50
        for sr_new, sr_v24 in (("summed_tails", "summed_tails"), ("direct_posterior_risk", "direct_posterior_risk")):
            sub_new = df[df["stopping_rule"] == sr_new]
            if len(sub_new) == 0:
                continue
            ref_c = df24_gb1[(df24_gb1["stopping_rule"] == sr_v24) & (df24_gb1["policy"] == "adaptive_lma_cd")]
            ref_cd = df24_gb1[(df24_gb1["stopping_rule"] == sr_v24) & (df24_gb1["policy"] == "cd_joint")]
            out["paired_comparisons"][f"{sr_new}__full50"] = {
                "vs_v24_adaptive_lma_cached": _paired_and_hier_ratio(sub_new, ref_c, rng=rng),
                "vs_v24_cd_joint": _paired_and_hier_ratio(sub_new, ref_cd, rng=rng),
            }

        # 3. Certification-probability curves F_cert(b) on full50 for all 8 ellipsoidal methods + cached v24
        ell_f50 = df[df["stopping_rule"] == "credible_ellipsoid_chi95"]
        out["cert_curves_full50"]["adaptive_lma_cd_fresh"] = _cert_curve(ell_f50)
        for m15 in ("cd_joint", "gp_root_info", "gp_os", "kg", "gp_ucb", "gp_ts", "gp_ei"):
            ref_df = df15_gb1[
                (df15_gb1["stopping_rule"] == "credible_ellipsoid_chi95")
                & (df15_gb1["acquisition_method"] == m15)
            ]
            out["cert_curves_full50"][m15] = _cert_curve(ref_df)
        ref_v24_c = df24_gb1[
            (df24_gb1["stopping_rule"] == "full_ellipsoid") & (df24_gb1["policy"] == "adaptive_lma_cd")
        ]
        out["cert_curves_full50"]["adaptive_lma_cd_cached_v24"] = _cert_curve(ref_v24_c)

    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v39: 50-Template GB1 Fresh-Dual Adaptive LMA-CD")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(56, (os.cpu_count() or 8) - 4)))
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--resume", action="store_true", help="Reuse completed per-seed checkpoints in out-dir/.ckpts")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    orig_set = set(ORIG_GB1_TEMPLATES)

    if args.smoke:
        # 2 fast certifying templates x 2 seeds = 4 campaigns (quick sanity check!)
        tasks = [
            ("FDGV", 801001, 25000, True, None),
            ("FDGV", 801002, 25000, True, None),
            ("ADGV", 801001, 25000, True, None),
            ("ADGV", 801002, 25000, True, None),
        ]
        ckpt_dir: Path | None = None
    else:
        ckpt_dir = args.out_dir / ".ckpts"
        if not args.resume and ckpt_dir.exists():
            shutil.rmtree(ckpt_dir)
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        tmpls = predeclared_gb1_50_templates()
        tasks = [
            (seq, int(seed), int(CAP_ASSAYS), seq in orig_set, str(ckpt_dir))
            for seq in tmpls
            for seed in EXPANDED_GB1_SEEDS
        ]

    rows: list[dict[str, Any]] = []
    done = 0
    total = len(tasks)
    if args.workers <= 1:
        for tk in tasks:
            rows.extend(_worker_gb1_seed(tk))
            done += 1
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_worker_gb1_seed, tk) for tk in tasks]
            for f in as_completed(futs):
                rows.extend(f.result())
                done += 1
                if done % 50 == 0 or done == total:
                    print(f"[v39] Completed {done}/{total} campaigns ({time.perf_counter() - t0:.1f}s)", flush=True)

    df = pd.DataFrame(rows).sort_values(
        ["stopping_rule", "template_id", "seed"]
    ).reset_index(drop=True)
    summary = _summarize_v39(df)
    summary["meta"] = {
        "suite": "v39_gb1_adaptive_lma_fresh",
        "git_commit": git_commit_hash(ROOT),
        "n_campaigns": int(len(tasks)),
        "n_rows": int(len(df)),
        "runtime_s": round(time.perf_counter() - t0, 2),
        "smoke": bool(args.smoke),
    }

    # Remove temporary per-seed checkpoints BEFORE writing manifest.json so archive is clean!
    if ckpt_dir is not None and ckpt_dir.exists():
        shutil.rmtree(ckpt_dir)

    df.to_parquet(args.out_dir / "v39_gb1_adaptive_lma_fresh_records.parquet", index=False)
    df.to_csv(args.out_dir / "v39_gb1_adaptive_lma_fresh_records.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    write_manifest(
        args.out_dir,
        experiment_name="v39_gb1_adaptive_lma_fresh",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/protein_engineering/exp_v39_gb1_adaptive_lma_ellipsoid.py"},
    )

    print(f"[v39] Done {len(df)} rows ({len(tasks)} campaigns) in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for sname, sdict in summary["cohorts"].items():
        for sr, st in sdict.items():
            print(
                f"  [{sname:15s} | {sr:24s}] n={st['n']:4d} mean={st['restricted_mean']:7.1f} "
                f"med={st['median_evals']:7.1f} cert={st['cert_rate_pct']:5.2f}% err={st['emp_error_pct']:5.2f}%"
            )
    if "ellipsoid__full50" in summary["paired_comparisons"]:
        print("\nPaired & hierarchical comparisons (full50 ellipsoid):")
        for k, v in summary["paired_comparisons"]["ellipsoid__full50"].items():
            print(f"  {k:28s}: {v}")


if __name__ == "__main__":
    main()
