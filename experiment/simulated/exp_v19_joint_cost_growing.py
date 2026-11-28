"""Experiment v19 (Program A): Joint-Cost Experimental Design Over Measurements & Expansions.

Evaluates ALL 7 requested growing-DAG policies under identical black-box expansion access,
envelopes, posteriors, and explicit normalized expansion-to-measurement cost ratios
``c_exp / c_meas in {0.01, 0.1, 1.0, 10.0, 100.0}``:
  1. ``expand_first``            (eta = 0)
  2. ``measure_first``           (eta = inf)
  3. ``growing_cd_joint``        (original fixed eta = 1.0)
  4. ``tuned_growing_cd_joint``  (fixed eta selected on strictly disjoint pilot seeds per cost ratio!)
  5. ``growing_gp_os``           (root-aware comparator)
  6. ``growing_best_leaf``       (outcome-identification comparator)
  7. ``joint_cost_cd_joint``     (new zero-tuning adaptive expansion-measurement rule)

Domains:
  - 8-Stage Compositional Workflow DAG (``4^8 = 65,536`` possible configurations; exact same
    benchmark family as Suite 4 where fixed ``eta`` sensitivity was starkest!)
  - Commuting Upgrade Growing DAG (``D = 5``, ``|Z*| = 23,985``)

Protocol:
  - Phase 1 (Disjoint pilot, ``n_pilot = 100`` paired seeds per cost ratio): tunes the single
    fixed ``eta*`` for ``tuned_growing_cd_joint`` on ``eta in {0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0}``
    separately per cost ratio (giving the tuned fixed-eta baseline its strongest possible advantage!).
  - Phase 2 (Frozen principal comparison, ``n_main = 500`` paired seeds on 8-stage workflows
    + ``n_main = 200`` on commuting DAGs across all 5 cost ratios): evaluates all 7 policies with
    10,000-resample paired bootstrap 95% CIs on total cost, evaluations, expansions, unique
    discovered terminals, materialized vertices, certification rate, false certs, and runtime.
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

from dagcert.growing import CommutingUpgradeGrowingDAG
from dagcert.joint_cost_growing import run_joint_cost_growing_campaign
from experiment.agentic_workflows.exp_v16_growing_measure_vs_expand import (
    DeepWorkflowGrowingDAG,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    _stratified_boot_indices,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_csv,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v19_joint_cost_growing"
COST_RATIOS: tuple[float, ...] = (0.01, 0.1, 1.0, 10.0, 100.0)
PILOT_ETAS: tuple[float, ...] = (0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 4.0)
SEVEN_POLICIES: tuple[str, ...] = (
    "expand_first",
    "measure_first",
    "growing_cd_joint",
    "tuned_growing_cd_joint",
    "growing_gp_os",
    "growing_best_leaf",
    "joint_cost_cd_joint",
)


def _make_problem(domain: str, seed: int):
    if domain == "workflow_8stage_b4":
        return DeepWorkflowGrowingDAG(n_stages=8, n_levels=4, d=10, root_gap=0.16, seed=190000 + seed)
    if domain == "commuting_d5":
        return CommutingUpgradeGrowingDAG(n_sites=8, depth=5, n_variants=3, n_root_actions=6, d=8, seed=195000 + seed)
    raise ValueError(f"Unknown domain {domain}")


def _pilot_worker(task: tuple) -> list[dict[str, Any]]:
    domain, seeds, eta_val, max_evals, max_exp = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        dag = _make_problem(domain, s)
        res = run_joint_cost_growing_campaign(
            dag, policy="growing_cd_joint", eta=eta_val, c_meas=1.0, c_exp=1.0,
            epsilon=0.05, delta=0.05, obs_std=0.10, prior_lambda=0.10,
            ellipsoid_mode="credible", max_evaluations=max_evals, max_expansions=max_exp, seed=s,
        )
        rows.append(
            {
                "domain": domain,
                "seed": int(s),
                "eta": float(eta_val),
                "certified": bool(res.certified),
                "n_evaluations": int(res.n_evaluations) if res.certified else int(max_evals),
                "n_expansions": int(res.n_expansions),
            }
        )
    return rows


def _eval_worker(task: tuple) -> list[dict[str, Any]]:
    domain, seeds, pol_specs, max_evals, max_exp = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        dag = _make_problem(domain, s)
        for pol_label, pol_code, eta_v, c_exp in pol_specs:
            res = run_joint_cost_growing_campaign(
                dag, policy=pol_code, eta=eta_v, c_meas=1.0, c_exp=c_exp,
                epsilon=0.05, delta=0.05, obs_std=0.10, prior_lambda=0.10,
                ellipsoid_mode="credible", max_evaluations=max_evals, max_expansions=max_exp, seed=s,
            )
            eff_evals = int(res.n_evaluations) if res.certified else int(max_evals)
            eff_total = float(eff_evals) + float(c_exp) * float(res.n_expansions)
            rows.append(
                {
                    "domain": domain,
                    "c_exp": float(c_exp),
                    "policy": pol_label,
                    "eta_used": float(eta_v),
                    "seed": int(s),
                    "certified": bool(res.certified),
                    "false_certificate": bool(res.false_certificate),
                    "true_root_regret": round(float(res.true_root_regret), 6),
                    "n_evaluations": eff_evals,
                    "n_expansions": int(res.n_expansions),
                    "n_unique_terminals": int(res.n_unique_terminals),
                    "n_nodes": int(res.n_nodes),
                    "total_leaf_count": int(res.total_leaf_count),
                    "expanded_frac": res.n_nodes / float(max(1, res.total_leaf_count)),
                    "total_cost": round(eff_total, 4),
                    "total_runtime_s": round(float(res.total_runtime_s), 5),
                }
            )
    return rows


def summarize_v19(rows: list[dict[str, Any]], *, n_boot: int = 10000) -> list[dict[str, Any]]:
    df = pd.DataFrame(rows)
    out: list[dict[str, Any]] = []
    for (dom, c_exp), grp in df.groupby(["domain", "c_exp"], sort=True):
        jc_sub = grp[grp["policy"] == "joint_cost_cd_joint"].set_index("seed")
        cd_sub = grp[grp["policy"] == "growing_cd_joint"].set_index("seed")
        for pol, pgrp in grp.groupby("policy", sort=True):
            n = len(pgrp)
            nc = int(pgrp["certified"].sum())
            fc = int(pgrp["false_certificate"].sum())
            c_lo, c_hi = cp_two_sided_95(nc, n)
            fc_hi = cp_upper_95(fc, n)
            idx = _stratified_boot_indices(np.zeros(n, dtype=np.int32), n_boot, 19101)
            tc = pgrp["total_cost"].to_numpy(dtype=np.float64)
            ev = pgrp["n_evaluations"].to_numpy(dtype=np.float64)
            ex = pgrp["n_expansions"].to_numpy(dtype=np.float64)
            nd = pgrp["n_nodes"].to_numpy(dtype=np.float64)
            uq = pgrp["n_unique_terminals"].to_numpy(dtype=np.float64)
            rt = pgrp["total_runtime_s"].to_numpy(dtype=np.float64)
            tc_m, tc_lo, tc_hi = _boot_mean_ci(tc, idx)
            ev_m, ev_lo, ev_hi = _boot_mean_ci(ev, idx)
            ex_m, ex_lo, ex_hi = _boot_mean_ci(ex, idx)
            nd_m, _, _ = _boot_mean_ci(nd, idx)
            uq_m, _, _ = _boot_mean_ci(uq, idx)
            rt_m, _, _ = _boot_mean_ci(rt, idx)

            p_idx = pgrp.set_index("seed")
            common_jc = p_idx.index.intersection(jc_sub.index)
            if len(common_jc) > 0 and pol != "joint_cost_cd_joint":
                idx_r = _stratified_boot_indices(np.zeros(len(common_jc), dtype=np.int32), n_boot, 19102)
                r_jc, r_jc_lo, r_jc_hi = _boot_ratio_ci(
                    p_idx.loc[common_jc, "total_cost"].to_numpy(dtype=np.float64),
                    jc_sub.loc[common_jc, "total_cost"].to_numpy(dtype=np.float64),
                    idx_r,
                )
            else:
                r_jc = r_jc_lo = r_jc_hi = 1.0

            common_cd = p_idx.index.intersection(cd_sub.index)
            if len(common_cd) > 0 and pol != "growing_cd_joint":
                idx_c = _stratified_boot_indices(np.zeros(len(common_cd), dtype=np.int32), n_boot, 19103)
                r_cd, r_cd_lo, r_cd_hi = _boot_ratio_ci(
                    p_idx.loc[common_cd, "total_cost"].to_numpy(dtype=np.float64),
                    cd_sub.loc[common_cd, "total_cost"].to_numpy(dtype=np.float64),
                    idx_c,
                )
            else:
                r_cd = r_cd_lo = r_cd_hi = 1.0

            out.append(
                {
                    "domain": str(dom),
                    "c_exp": float(c_exp),
                    "policy": str(pol),
                    "eta_used": float(pgrp["eta_used"].iloc[0]),
                    "n_campaigns": int(n),
                    "n_certified": int(nc),
                    "cert_rate": round(nc / float(n), 5),
                    "cert_ci95_lo": round(c_lo, 5),
                    "cert_ci95_hi": round(c_hi, 5),
                    "false_certificates": int(fc),
                    "false_cert_cp95_upper": round(fc_hi, 5),
                    "mean_total_cost": round(tc_m, 2),
                    "total_cost_ci95_lo": round(tc_lo, 2),
                    "total_cost_ci95_hi": round(tc_hi, 2),
                    "restricted_mean_evals": round(ev_m, 2),
                    "evals_ci95_lo": round(ev_lo, 2),
                    "evals_ci95_hi": round(ev_hi, 2),
                    "mean_expansions": round(ex_m, 2),
                    "exp_ci95_lo": round(ex_lo, 2),
                    "exp_ci95_hi": round(ex_hi, 2),
                    "mean_unique_terminals": round(uq_m, 2),
                    "mean_nodes": round(nd_m, 2),
                    "mean_expanded_frac": round(float(pgrp["expanded_frac"].mean()), 6),
                    "cost_ratio_vs_joint_cost": round(r_jc, 4),
                    "cost_ratio_vs_jc_ci95_lo": round(r_jc_lo, 4),
                    "cost_ratio_vs_jc_ci95_hi": round(r_jc_hi, 4),
                    "cost_ratio_vs_fixed_cd": round(r_cd, 4),
                    "cost_ratio_vs_cd_ci95_lo": round(r_cd_lo, 4),
                    "cost_ratio_vs_cd_ci95_hi": round(r_cd_hi, 4),
                    "mean_runtime_s": round(rt_m, 4),
                }
            )
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, default=DEST)
    ap.add_argument("--workers", type=int, default=min(30, max(1, os.cpu_count() or 1)))
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--summarize-only", action="store_true")
    args = ap.parse_args()

    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    rec_pq = out_dir / "v19_joint_cost_records.parquet"
    rec_csv = out_dir / "v19_joint_cost_records.csv"
    sum_csv = out_dir / "v19_joint_cost_summary.csv"
    n_boot = 1000 if args.smoke else 10000

    if args.summarize_only:
        df = pd.read_parquet(rec_pq)
        summary = summarize_v19(df.to_dict(orient="records"), n_boot=n_boot)
        write_csv(sum_csv, summary)
        print(f"Re-summarized {len(df)} records -> {sum_csv}")
        return

    t0 = time.perf_counter()
    domains = ("workflow_8stage_b4", "commuting_d5")
    n_pilot = 6 if args.smoke else 100
    n_main_map = {"workflow_8stage_b4": 8 if args.smoke else 500, "commuting_d5": 8 if args.smoke else 200}
    max_evals, max_exp = (500, 200) if args.smoke else (1500, 450)
    cost_ratios = (0.01, 1.0, 100.0) if args.smoke else COST_RATIOS

    # 1. Independent pilot tuning of fixed eta* per (domain, c_exp) on disjoint seeds [9000..9000+n_pilot)
    pilot_seeds = list(range(9000, 9000 + n_pilot))
    pilot_tasks = []
    for dom in domains:
        for ev in PILOT_ETAS:
            for i in range(0, len(pilot_seeds), 10):
                pilot_tasks.append((dom, pilot_seeds[i : i + 10], ev, max_evals, max_exp))

    pilot_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_pilot_worker, t) for t in pilot_tasks]
        for f in as_completed(futs):
            pilot_rows.extend(f.result())

    df_p = pd.DataFrame(pilot_rows)
    tuned_eta: dict[tuple[str, float], float] = {}
    for dom in domains:
        sub_d = df_p[df_p["domain"] == dom]
        for ce in cost_ratios:
            best_e, best_cost = 1.0, math.inf
            for ev in PILOT_ETAS:
                sub_e = sub_d[sub_d["eta"] == ev]
                mean_c = float((sub_e["n_evaluations"] + ce * sub_e["n_expansions"]).mean())
                if mean_c < best_cost:
                    best_cost = mean_c
                    best_e = ev
            tuned_eta[(dom, ce)] = best_e
    print(f"[v19] Pilot eta* selection ({time.perf_counter()-t0:.1f}s): {tuned_eta}", flush=True)

    # 2. Frozen principal evaluation (note: cost-independent policies only need ONE run per seed!)
    # Run each cost-independent policy once per seed & compute exact paired total_cost at all 5 c_exp,
    # while joint_cost_cd_joint and tuned_growing_cd_joint run specifically per c_exp!
    config = {
        "experiment": "v19_joint_cost_growing",
        "git_commit": git_commit_hash(ROOT),
        "smoke": bool(args.smoke),
        "domains": list(domains),
        "cost_ratios": list(cost_ratios),
        "n_pilot": n_pilot,
        "n_main": n_main_map,
        "pilot_etas": list(PILOT_ETAS),
        "tuned_eta_by_domain_cexp": {f"{d}__c{ce}": v for (d, ce), v in tuned_eta.items()},
        "max_evaluations": max_evals,
        "max_expansions": max_exp,
    }
    (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    # Separate static policies (independent of c_exp) from c_exp-dependent policies to avoid redundant work
    static_tasks = []
    dyn_tasks = []
    for dom in domains:
        main_seeds = list(range(1000, 1000 + n_main_map[dom]))
        # Unique static specs: (pol_label, pol_code, eta_v, placeholder_cexp=1.0)
        static_specs = [
            ("expand_first", "expand_first", 0.0, 1.0),
            ("measure_first", "measure_first", math.inf, 1.0),
            ("growing_cd_joint", "growing_cd_joint", 1.0, 1.0),
            ("growing_gp_os", "growing_gp_os", 1.0, 1.0),
            ("growing_best_leaf", "growing_best_leaf", 1.0, 1.0),
        ]
        # Add unique tuned etas not already in {0, 1, inf}
        unique_tuned = sorted({tuned_eta[(dom, ce)] for ce in cost_ratios if tuned_eta[(dom, ce)] not in (0.0, 1.0, math.inf)})
        for ue in unique_tuned:
            static_specs.append((f"_tuned_eta_{ue}", "growing_cd_joint", ue, 1.0))

        dyn_specs = [("joint_cost_cd_joint", "joint_cost_cd_joint", -1.0, ce) for ce in cost_ratios]
        chunk_sz = 2 if args.smoke else 5
        for i in range(0, len(main_seeds), chunk_sz):
            ch = main_seeds[i : i + chunk_sz]
            static_tasks.append((dom, ch, static_specs, max_evals, max_exp))
            dyn_tasks.append((dom, ch, dyn_specs, max_evals, max_exp))

    raw_static: list[dict[str, Any]] = []
    raw_dyn: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        f_st = [ex.submit(_eval_worker, t) for t in static_tasks]
        f_dy = [ex.submit(_eval_worker, t) for t in dyn_tasks]
        done = 0
        tot = len(f_st) + len(f_dy)
        st_set = set(f_st)
        for fut in as_completed(f_st + f_dy):
            res_rows = fut.result()
            if fut in st_set:
                raw_static.extend(res_rows)
            else:
                raw_dyn.extend(res_rows)
            done += 1
            if done % max(1, tot // 10) == 0 or done == tot:
                print(f"[v19] {done}/{tot} chunks ({time.perf_counter()-t0:.1f}s)", flush=True)

    # Expand static records cleanly across every c_exp (exact identical trajectories, exact total_cost)
    all_rows: list[dict[str, Any]] = list(raw_dyn)
    for r in raw_static:
        pol = r["policy"]
        dom = r["domain"]
        if pol.startswith("_tuned_eta_"):
            continue
        for ce in cost_ratios:
            rc = dict(r)
            rc["c_exp"] = float(ce)
            rc["total_cost"] = round(float(r["n_evaluations"]) + float(ce) * float(r["n_expansions"]), 4)
            all_rows.append(rc)

    # Map tuned_growing_cd_joint per (domain, c_exp) from exact matching static run
    by_dom_eta_seed: dict[tuple[str, float, int], dict[str, Any]] = {}
    for r in raw_static:
        if r["policy"] in ("growing_cd_joint", "expand_first", "measure_first") or r["policy"].startswith("_tuned_eta_"):
            by_dom_eta_seed[(r["domain"], float(r["eta_used"]), int(r["seed"]))] = r

    for dom in domains:
        main_seeds = list(range(1000, 1000 + n_main_map[dom]))
        for ce in cost_ratios:
            e_star = tuned_eta[(dom, ce)]
            for s in main_seeds:
                base_r = by_dom_eta_seed[(dom, float(e_star), int(s))]
                rc = dict(base_r)
                rc["policy"] = "tuned_growing_cd_joint"
                rc["c_exp"] = float(ce)
                rc["total_cost"] = round(float(base_r["n_evaluations"]) + float(ce) * float(base_r["n_expansions"]), 4)
                all_rows.append(rc)

    all_rows.sort(key=lambda r: (r["domain"], r["c_exp"], r["policy"], r["seed"]))
    df_all = pd.DataFrame(all_rows)
    df_all.to_parquet(rec_pq, index=False, compression="snappy")
    df_all.to_csv(rec_csv, index=False)
    summary = summarize_v19(all_rows, n_boot=n_boot)
    write_csv(sum_csv, summary)
    write_manifest(out_dir, "v19_joint_cost_growing", smoke=args.smoke, elapsed_s=time.perf_counter() - t0, extra={"n_rows": len(all_rows)})

    print(f"\n[v19] Complete ({len(all_rows)} rows) in {time.perf_counter()-t0:.1f}s -> {out_dir}")
    for r in summary:
        print(
            f"  {r['domain']:18s} | c_exp={r['c_exp']:6.2f} | {r['policy']:22s} | "
            f"cert={100*r['cert_rate']:5.1f}% | cost={r['mean_total_cost']:8.1f} | "
            f"ev={r['restricted_mean_evals']:6.1f} | exp={r['mean_expansions']:5.1f} | "
            f"vsJC={r['cost_ratio_vs_joint_cost']:.3f}x | fc={r['false_certificates']}"
        )


if __name__ == "__main__":
    main()
