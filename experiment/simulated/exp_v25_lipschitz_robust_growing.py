"""Experiment v25 (Program I E2/E3): Local Lipschitz Residual Regularity & Matching Impossibility Phase Transition.

Evaluates 4 matched growing-DAG residual-handling regimes:
  1. ``uncalibrated_linear``   : Assumes b(z) == 0 everywhere (exposes high false-certificate rates!)
  2. ``global_xi``             : Sound global worst-case residual |b(z)| <= xi_bar (over-conservative!)
  3. ``local_lipschitz_cd``    : Program I (E2) local Lipschitz residual propagation + query-span rule
  4. ``exhaustive_model_free`` : Pure model-free leafwise anytime CIs (zero sharing!)

Part A — Lipschitz Regularity Sweep (120 paired runs per regime, |Z*|=128):
  L in {0.0, 0.03, 0.08, 0.20, 0.50, 1.20} plus adversarial unregulated hidden spike (`spike_unreg`, L=inf).

Part B — Sublinear Covering-Number vs. Omega(N) Impossibility Scaling (80 paired runs per N):
  Depth D in {3, 4, 5, 6} (|Z*| in {32, 64, 128, 256}) comparing smooth L=0.05 vs. unregulated hidden spike!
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

from dagcert.lipschitz_growing import ImplicitSpatialGridDAG, run_lipschitz_growing_campaign
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v25_lipschitz_robust_growing"
POLICIES: tuple[str, ...] = (
    "uncalibrated_linear",
    "global_xi",
    "local_lipschitz_cd",
    "exhaustive_model_free",
)
L_SWEEP: tuple[tuple[str, float, bool], ...] = (
    ("L_0.00", 0.0, False),
    ("L_0.03", 0.03, False),
    ("L_0.08", 0.08, False),
    ("L_0.20", 0.20, False),
    ("L_0.50", 0.50, False),
    ("L_1.20", 1.20, False),
    ("spike_unreg", math.inf, True),
)


def _worker_v25(task: tuple) -> list[dict[str, Any]]:
    part, label, lip_L, spike_mode, depth, seeds, max_steps = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        prob = ImplicitSpatialGridDAG(
            k_actions=4,
            depth=depth,
            branch=2,
            d_feat=4,
            lipschitz_L=lip_L,
            xi_bar=0.40,
            spike_mode=spike_mode,
            spike_amp=0.45,
            obs_std=0.04,
            seed=25000 + s * 41 + depth * 7,
        )
        for pol in POLICIES:
            res = run_lipschitz_growing_campaign(
                prob,
                policy=pol,
                epsilon=0.04,
                delta=0.05,
                max_steps=max_steps,
                param_bound_s=1.0,
                seed=950000 + s * 131 + depth * 17,
            )
            rows.append(
                {
                    "part": part,
                    "regime": label,
                    "lipschitz_L": float(lip_L) if math.isfinite(lip_L) else -1.0,
                    "spike_mode": bool(spike_mode),
                    "depth": int(depth),
                    "n_candidate_leaves": int(res.n_candidate_leaves),
                    "seed": int(s),
                    "policy": pol,
                    "certified": bool(res.certified),
                    "recommended_root": int(res.recommended_root),
                    "n_evaluations": int(res.n_evaluations),
                    "n_expansions": int(res.n_expansions),
                    "total_queries": int(res.n_evaluations + res.n_expansions),
                    "n_unique_measured": int(res.n_unique_measured),
                    "n_materialized_nodes": int(res.n_materialized_nodes),
                    "n_materialized_terminals": int(res.n_materialized_terminals),
                    "frac_leaves_materialized": round(res.n_materialized_terminals / float(res.n_candidate_leaves), 5),
                    "true_root_regret": float(res.true_root_regret),
                    "false_certificate": bool(res.false_certificate),
                    "total_runtime_s": float(res.total_runtime_s),
                }
            )
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _summarize_v25(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(202625)
    out: dict[str, Any] = {"part_a_sweep": {}, "part_b_scaling": {}}

    for part_name, key_cols, dest_key in (
        ("sweep", ["regime", "policy"], "part_a_sweep"),
        ("scaling", ["regime", "n_candidate_leaves", "policy"], "part_b_scaling"),
    ):
        pdf = df[df["part"] == part_name]
        for keys, gdf in pdf.groupby(key_cols):
            k_str = "__".join(str(k) for k in keys)
            tq = gdf["total_queries"].to_numpy(dtype=np.float64)
            ev = gdf["n_evaluations"].to_numpy(dtype=np.float64)
            ex = gdf["n_expansions"].to_numpy(dtype=np.float64)
            mt = gdf["n_materialized_terminals"].to_numpy(dtype=np.float64)
            cert = gdf["certified"].to_numpy(dtype=bool)
            fc = gdf["false_certificate"].to_numpy(dtype=bool)
            n_tot = len(gdf)
            n_cert = int(np.sum(cert))
            n_fc = int(np.sum(fc))
            qm, qlo, qhi = _b_mean(tq, rng, n_boot=5000)
            em, elo, ehi = _b_mean(ev, rng, n_boot=5000)
            mm, mlo, mhi = _b_mean(mt, rng, n_boot=5000)
            cp_lo, cp_hi = cp_two_sided_95(n_fc, n_tot)
            out[dest_key][k_str] = {
                "n_total": n_tot,
                "n_certified": n_cert,
                "cert_rate": round(n_cert / max(1, n_tot), 5),
                "n_false_certs": n_fc,
                "false_cert_rate": round(n_fc / max(1, n_tot), 5),
                "false_cert_cp95": [round(cp_lo, 5), round(cp_hi, 5)],
                "mean_total_queries": round(qm, 2),
                "mean_total_queries_ci95": [round(qlo, 2), round(qhi, 2)],
                "mean_evals": round(em, 2),
                "mean_evals_ci95": [round(elo, 2), round(ehi, 2)],
                "mean_expansions": round(float(np.mean(ex)), 2),
                "mean_materialized_terminals": round(mm, 2),
                "mean_materialized_terminals_ci95": [round(mlo, 2), round(mhi, 2)],
                "mean_frac_leaves": round(float(gdf["frac_leaves_materialized"].mean()), 4),
                "mean_runtime_s": round(float(gdf["total_runtime_s"].mean()), 5),
            }
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v25: Local Lipschitz Residual Growing-DAG Phase Transition")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(48, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []

    if args.smoke:
        for lbl, lip, spk in (L_SWEEP[1], L_SWEEP[-1]):
            tasks.append(("sweep", lbl, lip, spk, 4, [0, 1, 2], 400))
        tasks.append(("scaling", "L_0.05", 0.05, False, 3, [0, 1], 400))
    else:
        # Part A: 120 paired runs per regime at depth=5 (|Z*|=128)
        for lbl, lip, spk in L_SWEEP:
            for start in range(0, 120, 15):
                tasks.append(("sweep", lbl, lip, spk, 5, list(range(start, start + 15)), 1200))
        # Part B: 80 paired runs per depth in {3,4,5,6} (|Z*| in {32,64,128,256})
        for depth in (3, 4, 5, 6):
            ms = 1200 if depth <= 5 else 2000
            for start in range(0, 80, 16):
                tasks.append(("scaling", "L_0.05", 0.05, False, depth, list(range(start, start + 16)), ms))
                tasks.append(("scaling", "spike_unreg", math.inf, True, depth, list(range(start, start + 16)), ms))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v25, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            all_rows.extend(fut.result())
            if idx % 20 == 0 or idx == len(futs):
                print(f"[v25] {idx}/{len(futs)} chunks done ({len(all_rows)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)

    df = pd.DataFrame(all_rows)
    csv_path = args.out_dir / "v25_lipschitz_robust_growing_runs.csv"
    pq_path = args.out_dir / "v25_lipschitz_robust_growing_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v25(df)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v25_lipschitz_robust_growing",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v25_lipschitz_robust_growing.py", "policies": list(POLICIES)},
    )
    print(f"[v25] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
