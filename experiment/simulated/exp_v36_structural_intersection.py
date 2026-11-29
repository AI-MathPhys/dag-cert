"""Experiment v36 (Objective 5 — Complementary): Structural Intersection Posterior Risk
Certification on Growing Resource-Constrained Commuting DAGs.

Uses the exact ``ResourceConstrainedCommutingDAG`` family from ``v31`` across 100 paired
campaigns per setting to evaluate whether multi-policy structural intersection probability
bounds compensate for their numerical integration cost:

  - **Part A (Controlled Growing-DAG Comparison — 100 paired campaigns/setting):**
      Compares 4 growing certificates under identical posterior & acquisition logic:
        1. ``conic_envelope``               (worst-case chi2_d joint ellipsoid + E V12 exchange)
        2. ``scalar_summed_tails``          (one QP-optimized scalar mixture per cell)
        3. ``structural_intersection``      (M_pol in {2, 4, 6} matching policies per cell!)
        4. ``exact_posterior_risk``         (small-DAG enumerated exact MC reference on D in {3, 4})
      Varies depth ``D in {3, 4, 5}``, contrast rank ``d in {4, 6, 10}``, and matching policy
      count ``M_pol in {2, 4, 6}``, auditing 100% upper-bound soundness against enumerated
      exact posterior risk AND quantifying search cost vs. numerical integration runtime!
  - **Part B (Direct Multi-Policy Cell-Level Probability Tightness Audit — 1,000 posterior cells):**
      Measures exact probability-bound tightness ratio ``P_scalar / P_intersection`` and verified
      upper-bound soundness vs. 100,000-draw MC ground truth across ``M_pol in {1, 2, 3, 4, 6}``
      and margin regimes (zero-margin, tight-margin, moderate-margin), alongside exact per-call
      integration latency!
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

from dagcert.localized_cert import solve_margin_optimal_qp
from dagcert.structural_intersection import (
    run_matched_growing_certificates_campaign,
    verified_mvn_orthant_upper,
)
from dagcert.symbolic_exchange import ResourceConstrainedCommutingDAG
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v36_structural_intersection"


def _make_v36_dag(depth: int, feat_dim: int, seed: int) -> ResourceConstrainedCommutingDAG:
    """Parameterized v31 A1 coupled 2-resource commuting DAG with tunable contrast rank ``feat_dim``."""
    rng = np.random.default_rng(int(seed) * 1009 + int(depth) * 97 + int(feat_dim) * 37 + 19)
    n_sites = 2 * depth
    n_vars = 2
    d = int(feat_dim)

    theta_star = rng.normal(size=d)
    theta_star /= max(1e-9, float(np.linalg.norm(theta_star)))

    move_feats = rng.normal(scale=0.40, size=(n_sites, n_vars, d))
    # Moderate margin (~0.24) so all 4 growing certificates actively trade off statistical uncertainty vs expansions!
    for s in range(n_sites):
        for v in range(n_vars):
            proj = float(move_feats[s, v] @ theta_star)
            move_feats[s, v] += (float(rng.uniform(0.02, 0.14)) - proj) * theta_star
    move_feats[0, 1] += (-0.08 - float(move_feats[0, 1] @ theta_star)) * theta_star
    move_feats[0, 0] += (0.38 - float(move_feats[0, 0] @ theta_star)) * theta_star

    move_res = np.ones((n_sites, n_vars, 2), dtype=np.float64)
    move_res[0, 0] = [2.0, 0.5]
    move_res[0, 1] = [1.0, 1.0]
    for s in range(1, n_sites):
        move_res[s, 0] = [1.0, 1.0]
        move_res[s, 1] = [2.0, 2.0]
    budget = np.array([float(depth) + 2.15, float(depth) + 1.05], dtype=np.float64)
    root_moves = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]
    return ResourceConstrainedCommutingDAG(
        move_features=move_feats,
        move_resources=move_res,
        budget=budget,
        depth=depth,
        theta_star=theta_star,
        lipschitz_L=0.0,
        root_moves=root_moves,
    )


def _worker_part_a(task: tuple) -> list[dict[str, Any]]:
    depth, feat_dim, m_grid, include_exact, seeds = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        dag = _make_v36_dag(depth, feat_dim, s)
        res_map = run_matched_growing_certificates_campaign(
            dag,
            m_policies_grid=tuple(m_grid),
            include_exact=bool(include_exact),
            epsilon=0.08,
            delta=0.05,
            obs_std=0.18,
            prior_lambda=0.25,
            c_meas=1.0,
            c_exp=2.0,
            max_evaluations=300,
            max_expansions=140,
            verify_exact_risk=(depth <= 4),
            seed=s,
        )
        for lbl, res in res_map.items():
            rows.append(
                dict(
                    depth=int(depth),
                    feature_dim=int(feat_dim),
                    seed=int(s),
                    method=lbl,
                    certificate_mode=res.certificate_mode,
                    max_policies=int(res.max_policies),
                    certified=res.certified,
                    n_evaluations=res.n_evaluations,
                    n_expansions=res.n_expansions,
                    total_cost=res.total_cost,
                    true_root_regret=res.true_root_regret,
                    false_certificate=res.false_certificate,
                    cert_prob_at_stop=res.cert_prob_at_stop,
                    exact_post_risk_at_stop=res.exact_post_risk_at_stop,
                    sound_upper_bound=res.sound_upper_bound,
                    integration_time_s=res.integration_time_s,
                    total_runtime_s=res.total_runtime_s,
                )
            )
    return rows


def _worker_part_b(task: tuple) -> list[dict[str, Any]]:
    margin_regime, m_pol, seeds = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        rng = np.random.default_rng(int(s) * 10007 + m_pol * 97 + (1 if margin_regime == "zero" else (2 if margin_regime == "tight" else 3)))
        # Random PSD contrast covariance with realistic moderate positive/negative correlation across M_pol matching policies
        a_mat = rng.normal(0.0, 1.0, size=(m_pol, m_pol + 2))
        sig = (a_mat @ a_mat.T) / float(m_pol + 2)
        # Normalize marginal variances to ~0.04 (std ~ 0.20)
        d_sc = np.sqrt(np.diag(sig))
        corr = sig / np.outer(d_sc, d_sc)
        # Blend mildly toward independent contrasts (realistic diverse site exchanges!)
        corr = 0.35 * corr + 0.65 * np.eye(m_pol)
        sig_g = 0.04 * corr
        eps = 0.05
        if margin_regime == "zero":
            mu_g = np.full(m_pol, eps, dtype=np.float64)
        elif margin_regime == "tight":
            mu_g = np.full(m_pol, eps - 0.08, dtype=np.float64) + rng.normal(0.0, 0.02, size=m_pol)
        else:
            mu_g = np.full(m_pol, eps - 0.20, dtype=np.float64) + rng.normal(0.0, 0.03, size=m_pol)

        # 1. Scalar QP summed-tail upper bound
        ts0 = time.perf_counter()
        qp = solve_margin_optimal_qp(eps - mu_g, sig_g, check_singular=False)
        p_scalar = float(qp.tail)
        t_scalar = time.perf_counter() - ts0

        # 2. Verified Structural Intersection MVN orthant upper bound
        p_inter, t_inter = verified_mvn_orthant_upper(mu_g, sig_g, np.full(m_pol, eps), abseps=5e-5)

        # 3. 100,000-draw exact MC reference
        chol = np.linalg.cholesky(sig_g + 1e-13 * np.eye(m_pol))
        draws = mu_g[None, :] + rng.standard_normal((100000, m_pol)) @ chol.T
        p_mc = float(np.mean(np.all(draws > eps, axis=1)))
        mc_se = math.sqrt(max(1e-12, p_mc * (1.0 - p_mc) / 100000.0))

        rows.append(
            dict(
                margin_regime=margin_regime,
                m_pol=int(m_pol),
                seed=int(s),
                p_scalar=round(p_scalar, 7),
                p_intersection=round(p_inter, 7),
                p_mc_exact=round(p_mc, 7),
                tightness_ratio=round(p_scalar / max(1e-9, p_inter), 4),
                sound_vs_mc=bool(p_inter + 4.0 * mc_se + 2e-4 >= p_mc),
                scalar_time_ms=round(1000.0 * t_scalar, 4),
                inter_time_ms=round(1000.0 * t_inter, 4),
            )
        )
    return rows


def _summarize_v36(df_a: pd.DataFrame, df_b: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {"part_a_cells": {}, "part_a_ratios_vs_scalar": {}, "part_b_tightness": {}}

    for (d_val, fdim, meth), g in df_a.groupby(["depth", "feature_dim", "method"]):
        cc = g["total_cost"].to_numpy(dtype=np.float64)
        mc, lo, hi = _boot_mean_ci(cc, rng.integers(0, len(cc), size=(2000, len(cc))))
        n_fc = int(g["false_certificate"].sum())
        sound_vals = g["sound_upper_bound"].dropna()
        out["part_a_cells"][f"D{d_val}_d{fdim}__{meth}"] = dict(
            n=int(len(g)),
            mean_evals=round(float(g["n_evaluations"].mean()), 2),
            mean_expansions=round(float(g["n_expansions"].mean()), 2),
            mean_cost=round(mc, 2),
            cost_ci95=[round(lo, 2), round(hi, 2)],
            cert_rate=round(float(g["certified"].mean()), 4),
            false_cert_count=n_fc,
            false_cert_rate=round(float(n_fc) / len(g), 5),
            sound_verified_frac=round(float(sound_vals.mean()), 4) if len(sound_vals) > 0 else None,
            mean_int_time_s=round(float(g["integration_time_s"].mean()), 4),
            mean_total_time_s=round(float(g["total_runtime_s"].mean()), 4),
        )

    for (d_val, fdim), cdf in df_a.groupby(["depth", "feature_dim"]):
        gs = cdf[cdf["method"] == "scalar_summed_tails"].sort_values("seed")
        if len(gs) == 0:
            continue
        for meth in cdf["method"].unique():
            if meth == "scalar_summed_tails":
                continue
            gm = cdf[cdf["method"] == meth].sort_values("seed")
            if len(gm) == len(gs):
                rm, lo, hi = _boot_ratio_ci(
                    gm["total_cost"].to_numpy(dtype=np.float64),
                    gs["total_cost"].to_numpy(dtype=np.float64),
                    rng.integers(0, len(gm), size=(2000, len(gm))),
                )
                out["part_a_ratios_vs_scalar"][f"D{d_val}_d{fdim}__{meth}"] = dict(
                    cost_ratio=round(rm, 4),
                    ci95=[round(lo, 4), round(hi, 4)],
                )

    for (reg, mp_v), g in df_b.groupby(["margin_regime", "m_pol"]):
        out["part_b_tightness"][f"{reg}__M{mp_v}"] = dict(
            n=int(len(g)),
            mean_p_scalar=round(float(g["p_scalar"].mean()), 6),
            mean_p_inter=round(float(g["p_intersection"].mean()), 6),
            mean_p_mc=round(float(g["p_mc_exact"].mean()), 6),
            median_tightness_ratio=round(float(g["tightness_ratio"].median()), 3),
            mean_tightness_ratio=round(float(g["tightness_ratio"].mean()), 3),
            sound_frac=round(float(g["sound_vs_mc"].mean()), 4),
            mean_scalar_ms=round(float(g["scalar_time_ms"].mean()), 4),
            mean_inter_ms=round(float(g["inter_time_ms"].mean()), 4),
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v36: Structural Intersection Certification on Growing DAGs")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks_a: list[tuple] = []
    tasks_b: list[tuple] = []

    if args.smoke:
        tasks_a.append((3, 6, (2, 4), True, [1, 2, 3]))
        tasks_b.append(("tight", 4, [1, 2, 3, 4, 5]))
    else:
        # Part A: 100 paired matched-trajectory campaigns per setting!
        # 1. Depth sweep D in {3, 4, 5} at d=6 comparing conic, scalar (M=6 QP), intersection M in {2, 4, 6}, and exact (D<=4)
        for depth in (3, 4, 5):
            for st in range(0, 100, 5):
                tasks_a.append((depth, 6, (2, 4, 6), (depth <= 4), list(range(360000 + st, 360000 + st + 5))))
        # 2. Contrast-rank sweep d in {4, 10} at D=4 (100 paired matched-trajectory campaigns each)
        for fdim in (4, 10):
            for st in range(0, 100, 5):
                tasks_a.append((4, fdim, (2, 4, 6), True, list(range(361000 + st, 361000 + st + 5))))
        # Part B: Direct cell-level probability tightness audit (200 cells x 3 regimes x 5 M_pol = 3,000 cells!)
        for reg in ("zero", "tight", "moderate"):
            for mp_v in (1, 2, 3, 4, 6):
                for st in range(0, 200, 40):
                    tasks_b.append((reg, mp_v, list(range(365000 + st, 365000 + st + 40))))

    rows_a: list[dict[str, Any]] = []
    rows_b: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks_a:
            rows_a.extend(_worker_part_a(tk))
        for tk in tasks_b:
            rows_b.extend(_worker_part_b(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            fa = [ex.submit(_worker_part_a, tk) for tk in tasks_a]
            fb = [ex.submit(_worker_part_b, tk) for tk in tasks_b]
            for f in as_completed(fa):
                rows_a.extend(f.result())
            for f in as_completed(fb):
                rows_b.extend(f.result())

    df_a = pd.DataFrame(rows_a).sort_values(["depth", "feature_dim", "method", "seed"]).reset_index(drop=True)
    df_b = pd.DataFrame(rows_b).sort_values(["margin_regime", "m_pol", "seed"]).reset_index(drop=True)
    summary = _summarize_v36(df_a, df_b)
    summary["meta"] = dict(
        suite="v36_structural_intersection",
        git_commit=git_commit_hash(ROOT),
        n_rows_part_a=int(len(df_a)),
        n_rows_part_b=int(len(df_b)),
        runtime_s=round(time.perf_counter() - t0, 2),
        smoke=bool(args.smoke),
    )

    df_a.to_parquet(args.out_dir / "v36_part_a_growing_campaigns.parquet", index=False)
    df_a.to_csv(args.out_dir / "v36_part_a_growing_campaigns.csv", index=False)
    df_b.to_parquet(args.out_dir / "v36_part_b_cell_tightness.parquet", index=False)
    df_b.to_csv(args.out_dir / "v36_part_b_cell_tightness.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v36_structural_intersection",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v36_structural_intersection.py"},
    )

    print(f"[v36] Done Part A ({len(df_a)} rows) + Part B ({len(df_b)} rows) in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for key, val in sorted(summary["part_a_cells"].items()):
        print(
            f"  {key:36s}: eval={val['mean_evals']:5.1f} exp={val['mean_expansions']:4.1f} "
            f"cost={val['mean_cost']:5.1f} cert={100*val['cert_rate']:5.1f}% fc={val['false_cert_count']} "
            f"sound={val['sound_verified_frac']} int={val['mean_int_time_s']:.3f}s tot={val['mean_total_time_s']:.3f}s"
        )


if __name__ == "__main__":
    main()
