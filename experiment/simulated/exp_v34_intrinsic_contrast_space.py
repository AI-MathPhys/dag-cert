"""Experiment v34 (Objective 3 — High): Intrinsic Contrast-Space Complexity & Nuisance-Aware Certification.

Empirically validates the unified Program B + Program E intrinsic-dimension theorem:
  - **Part A (Primary Ambient-Dimension Sweep — Holding Decision Problem Strictly Fixed):**
      * Ambient dimension ``d in {8, 32, 128, 512}``
      * Intrinsic decision-contrast dimension ``r in {2, 4, 8}``
      * Decision-nuisance coupling ``kappa in {0.0, 0.3, 0.8}`` (both ``cancellable`` and ``unavoidable``)
      * Graph discovery: ``fixed`` vs. ``growing`` (gradually revealed frontier cells!)
      * 4 matched policies (2x2 factorial of Safeguard x Confidence Radius):
          1. ``ambient__common_full_d``     (B V11/V12 ambient floor + standard full-d AY radius)
          2. ``contrast__common_full_d``    (New contrast-space floor + identical full-d AY radius)
          3. ``ambient__local_projected``   (Ambient floor + Program E projected-score localized radius)
          4. ``contrast__local_projected``  (Full Unified Program B + Program E intrinsic-rank contract!)
      Measures: realized union rank ``k_*``, projected info ``log det(I_{C_*,T}/lam)``, ambient info
      ``log det(V_T/lam)``, observation cost, expansions, and safeguard intervention rate!
  - **Part B (Direct Safeguard Isolation Stress-Test Under Identical Common ``beta_t``):**
      Adds ``min(d - r, 24)`` orthogonal nuisance-heavy distractor terminals (``||u|| = 0.04``,
      ``||v|| = 1.0``) with a nuisance-distracted base proposal across ``d in {8, 32, 128, 512}``
      (``r = 4``), cleanly isolating the pure safeguard/acquisition benefit of the contrast-space
      floor over the ambient floor even when both share the exact same ``beta_t``!
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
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

from dagcert.intrinsic_contrast import (
    build_intrinsic_contrast_instance,
    run_intrinsic_contrast_campaign,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    git_commit_hash,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v34_intrinsic_contrast_space"
D_VALUES: tuple[int, ...] = (8, 32, 128, 512)
R_VALUES: tuple[int, ...] = (2, 4, 8)
KAPPA_VALUES: tuple[float, ...] = (0.0, 0.3, 0.8)
POLICIES_4: tuple[tuple[str, str], ...] = (
    ("ambient", "common_full_d"),
    ("contrast", "common_full_d"),
    ("ambient", "local_projected"),
    ("contrast", "local_projected"),
)


def _worker_part_a(task: tuple) -> list[dict[str, Any]]:
    d_val, r_val, kappa, cmode, dmode, seeds, cap = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        inst = build_intrinsic_contrast_instance(
            d=d_val, r_dim=r_val, kappa=kappa, coupling_mode=cmode, discovery_mode=dmode, seed=s
        )
        for gm, bm in POLICIES_4:
            res = run_intrinsic_contrast_campaign(
                inst,
                guard_mode=gm,  # type: ignore[arg-type]
                beta_mode=bm,   # type: ignore[arg-type]
                proposal_mode="cd_joint",
                epsilon=0.04,
                delta=0.05,
                obs_std=0.22,
                prior_lambda=0.5,
                vartheta=0.50,
                cap=cap,
                seed=s,
            )
            rows.append(
                dict(
                    part="A_dim_sweep",
                    seed=int(s),
                    d=res.d,
                    r_dim=res.r_dim,
                    d_nuis=res.d_nuis,
                    kappa=res.kappa,
                    coupling_mode=res.coupling_mode,
                    discovery_mode=res.discovery_mode,
                    policy=res.policy,
                    guard_mode=res.guard_mode,
                    beta_mode=res.beta_mode,
                    certified=res.certified,
                    n_evaluations=res.n_evaluations,
                    n_expansions=res.n_expansions,
                    realized_union_rank=res.realized_union_rank,
                    proj_info_logdet=res.proj_info_logdet,
                    ambient_info_logdet=res.ambient_info_logdet,
                    safeguard_interventions=res.safeguard_interventions,
                    safeguard_rate=res.safeguard_rate,
                    true_root_regret=res.true_root_regret,
                    false_certificate=res.false_certificate,
                    final_beta=res.final_beta,
                    total_runtime_s=res.total_runtime_s,
                )
            )
    return rows


def _worker_part_b(task: tuple) -> list[dict[str, Any]]:
    d_val, r_val, seeds, cap = task
    rows: list[dict[str, Any]] = []
    n_dist = min(d_val - r_val, 32)
    for s in seeds:
        inst = build_intrinsic_contrast_instance(
            d=d_val,
            r_dim=r_val,
            kappa=0.3,
            coupling_mode="cancellable",
            discovery_mode="growing",
            n_nuisance_distractors=n_dist,
            seed=s,
        )
        # Compare ambient vs contrast guard under BOTH common_full_d and local_projected with distracted proposal!
        for gm, bm in POLICIES_4:
            res = run_intrinsic_contrast_campaign(
                inst,
                guard_mode=gm,  # type: ignore[arg-type]
                beta_mode=bm,   # type: ignore[arg-type]
                proposal_mode="nuisance_distracted",
                epsilon=0.04,
                delta=0.05,
                obs_std=0.22,
                prior_lambda=0.5,
                vartheta=0.60,
                cap=cap,
                seed=s,
            )
            rows.append(
                dict(
                    part="B_guard_isolation",
                    seed=int(s),
                    d=res.d,
                    r_dim=res.r_dim,
                    d_nuis=res.d_nuis,
                    kappa=res.kappa,
                    coupling_mode=res.coupling_mode,
                    discovery_mode=res.discovery_mode,
                    policy=res.policy,
                    guard_mode=res.guard_mode,
                    beta_mode=res.beta_mode,
                    certified=res.certified,
                    n_evaluations=res.n_evaluations,
                    n_expansions=res.n_expansions,
                    realized_union_rank=res.realized_union_rank,
                    proj_info_logdet=res.proj_info_logdet,
                    ambient_info_logdet=res.ambient_info_logdet,
                    safeguard_interventions=res.safeguard_interventions,
                    safeguard_rate=res.safeguard_rate,
                    true_root_regret=res.true_root_regret,
                    false_certificate=res.false_certificate,
                    final_beta=res.final_beta,
                    total_runtime_s=res.total_runtime_s,
                )
            )
    return rows


def _summarize_v34(df: pd.DataFrame) -> dict[str, Any]:
    rng = np.random.default_rng(20261129)
    out: dict[str, Any] = {"part_a_cells": {}, "part_b_cells": {}, "part_b_guard_ratios": {}}
    for part_name, dest_key in (("A_dim_sweep", "part_a_cells"), ("B_guard_isolation", "part_b_cells")):
        pdf = df[df["part"] == part_name]
        for (d_v, r_v, kap, cm, dm, pol), g in pdf.groupby(
            ["d", "r_dim", "kappa", "coupling_mode", "discovery_mode", "policy"]
        ):
            ev = g["n_evaluations"].to_numpy(dtype=np.float64)
            m_ev, lo_ev, hi_ev = _boot_mean_ci(ev, rng.integers(0, len(ev), size=(2000, len(ev))))
            n_fc = int(g["false_certificate"].sum())
            fc_lo, fc_hi = cp_two_sided_95(n_fc, len(g))
            key = f"d{d_v}_r{r_v}_k{kap:.1f}_{cm}_{dm}__{pol}"
            out[dest_key][key] = dict(
                n=int(len(g)),
                mean_evals=round(m_ev, 2),
                ci95=[round(lo_ev, 2), round(hi_ev, 2)],
                cert_rate=round(float(g["certified"].mean()), 4),
                mean_expansions=round(float(g["n_expansions"].mean()), 2),
                mean_union_rank=round(float(g["realized_union_rank"].mean()), 2),
                mean_proj_logdet=round(float(g["proj_info_logdet"].mean()), 2),
                mean_amb_logdet=round(float(g["ambient_info_logdet"].mean()), 2),
                mean_sg_count=round(float(g["safeguard_interventions"].mean()), 2),
                mean_sg_rate=round(float(g["safeguard_rate"].mean()), 4),
                mean_final_beta=round(float(g["final_beta"].mean()), 3),
                false_cert_count=n_fc,
                false_cert_cp95=[round(fc_lo, 5), round(fc_hi, 5)],
            )

    # Part B paired ratios: contrast vs ambient at identical beta_mode!
    pb = df[df["part"] == "B_guard_isolation"]
    for (d_v, bm), g in pb.groupby(["d", "beta_mode"]):
        ga = g[g["guard_mode"] == "ambient"].sort_values("seed")
        gc = g[g["guard_mode"] == "contrast"].sort_values("seed")
        if len(ga) == len(gc) and len(ga) > 0:
            rm, lo, hi = _boot_ratio_ci(
                gc["n_evaluations"].to_numpy(dtype=np.float64),
                ga["n_evaluations"].to_numpy(dtype=np.float64),
                rng.integers(0, len(ga), size=(2000, len(ga))),
            )
            out["part_b_guard_ratios"][f"d{d_v}__{bm}"] = dict(
                ratio=round(rm, 4),
                speedup=round(1.0 / max(1e-9, rm), 3),
                ci95=[round(lo, 4), round(hi, 4)],
            )
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v34: Intrinsic Contrast-Space Complexity")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks_a: list[tuple] = []
    tasks_b: list[tuple] = []

    if args.smoke:
        for d_v in (8, 64):
            tasks_a.append((d_v, 4, 0.3, "cancellable", "growing", [1, 2, 3], 400))
            tasks_b.append((d_v, 4, [1, 2, 3], 400))
    else:
        n_rep = 60
        cap_a = 800
        # 1. Core ambient-dimension sweep holding r=4 fixed across d in {8, 32, 128, 512},
        #    kappa in {0.0, 0.3, 0.8}, fixed vs growing (cancellable) + unavoidable at kappa in {0.3, 0.8}!
        for d_v in D_VALUES:
            for kap in KAPPA_VALUES:
                for dm in ("fixed", "growing"):
                    for st in range(0, n_rep, 15):
                        tasks_a.append((d_v, 4, kap, "cancellable", dm, list(range(340000 + st, 340000 + st + 15)), cap_a))
            for kap in (0.3, 0.8):
                for st in range(0, n_rep, 15):
                    tasks_a.append((d_v, 4, kap, "unavoidable", "growing", list(range(341000 + st, 341000 + st + 15)), cap_a))
        # 2. Intrinsic rank sweep r in {2, 4, 8} across d in {8, 32, 128, 512} at kappa=0.3, growing!
        for r_v in (2, 8):
            for d_v in D_VALUES:
                if d_v < r_v:
                    continue
                for st in range(0, n_rep, 15):
                    tasks_a.append((d_v, r_v, 0.3, "cancellable", "growing", list(range(342000 + st, 342000 + st + 15)), cap_a))
        # 3. Part B: Direct safeguard isolation under nuisance-heavy distractors across d in {8, 32, 128, 512} (r=4)
        for d_v in D_VALUES:
            for st in range(0, 80, 16):
                tasks_b.append((d_v, 4, list(range(345000 + st, 345000 + st + 16)), 1000))

    rows: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks_a:
            rows.extend(_worker_part_a(tk))
        for tk in tasks_b:
            rows.extend(_worker_part_b(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_worker_part_a, tk) for tk in tasks_a] + [ex.submit(_worker_part_b, tk) for tk in tasks_b]
            for f in as_completed(futs):
                rows.extend(f.result())

    df = pd.DataFrame(rows).sort_values(
        ["part", "d", "r_dim", "kappa", "coupling_mode", "discovery_mode", "policy", "seed"]
    ).reset_index(drop=True)
    summary = _summarize_v34(df)
    summary["meta"] = dict(
        suite="v34_intrinsic_contrast_space",
        git_commit=git_commit_hash(ROOT),
        n_rows=int(len(df)),
        runtime_s=round(time.perf_counter() - t0, 2),
        smoke=bool(args.smoke),
    )

    df.to_parquet(args.out_dir / "v34_intrinsic_contrast_records.parquet", index=False)
    df.to_csv(args.out_dir / "v34_intrinsic_contrast_records.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v34_intrinsic_contrast_space",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/simulated/exp_v34_intrinsic_contrast_space.py"},
    )

    print(f"[v34] Done {len(df)} rows in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for d_v in D_VALUES:
        c_amb = summary["part_a_cells"].get(f"d{d_v}_r4_k0.3_cancellable_growing__ambient__common_full_d")
        c_loc = summary["part_a_cells"].get(f"d{d_v}_r4_k0.3_cancellable_growing__contrast__local_projected")
        b_rat = summary["part_b_guard_ratios"].get(f"d{d_v}__local_projected")
        if c_amb and c_loc:
            br = f" | PartB guard speedup={b_rat['speedup']:.2f}x" if b_rat else ""
            print(
                f"  d={d_v:3d}: amb_full={c_amb['mean_evals']:6.1f} (cert={100*c_amb['cert_rate']:5.1f}%) | "
                f"contrast_loc={c_loc['mean_evals']:6.1f} (cert={100*c_loc['cert_rate']:5.1f}%, k*={c_loc['mean_union_rank']:.1f}, "
                f"projI={c_loc['mean_proj_logdet']:.1f}, ambI={c_loc['mean_amb_logdet']:.1f}){br}"
            )


if __name__ == "__main__":
    main()
