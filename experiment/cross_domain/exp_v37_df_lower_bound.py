"""Experiment v37 (Surgical Addition 1): Exact Instance-Dependent Distribution-Free Lower Bound
``T_DF^*(P; eps, delta)`` Optimality Audit for DF-LCV-SE vs. DF-OS and DF-Root-Info.

Computes certified primal-dual Kelley cutting-plane LP lower bounds for EVERY real benchmark
template evaluated in ``v32`` (71 templates across 4 cohorts):
  1. ``gb1_orig10`` : 10 original GB1 templates (eps = 0.015, delta = 0.05)
  2. ``gb1_conf20`` : 20 strictly disjoint GB1 confirmation templates (eps = 0.015, delta = 0.05)
  3. ``trpb_21``    : All 21 TmTrpB templates (eps = 0.015, delta = 0.05)
  4. ``worfbench``  : 5 domains x 4 base configs = 20 cached WorFBench instances (eps = 0.020, delta = 0.05)

For each template, computes:
  - Exact nonparametric [0, 1] Honda-Takemura (2010) KL_inf lower bounds using the EXACT oracle
    distribution ``P_x`` (1/2-interval uniform mixture on GB1/TmTrpB; exact empirical discrete task
    scores on WorFBench):
      * ``t_ver_np`` : Exact verification / unique-answer bound ``kl(1-delta, delta) * min_{a in A_eps} T_DF^*(P; S(a), eps)``
      * ``t_pac_np`` : 100% rigorous non-asymptotic finite-delta universal PAC lower bound for ANY
        (eps, delta)-PAC algorithm (including randomized multi-answer algorithms when ``|A_eps| > 1``)
      * ``t_out_np`` : Closed-form outsider-only lower bound (treating retained optimum as known)
  - Exact worst-case Bernoulli lower bounds (identical means, maximum [0, 1] variance) for comparison.
  - Direct template-level and cohort-level optimality ratios comparing archived ``v32`` empirical costs
    (``DF-OS``, ``DF-Root-Info``, ``DF-LCV-Hoef-SE``, ``DF-LCV-EB-SE``, ``DF-LCV-Adaptive-SE``) against
    both ``t_ver_np`` and ``t_pac_np``!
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

from dagcert import SupportStructure
from dagcert.benchmarks import WorFBenchWorkflowProblem
from dagcert.df_localized_validation import (
    compute_exact_df_lower_bounds,
    protein_oracle_quadrature,
)
from experiment.analysis_v15_stats import git_commit_hash, write_manifest
from experiment.cross_domain.exp_v32_df_localized_validation import (
    WB_EPS,
    disjoint_gb1_conf_20_templates,
)
from experiment.protein_engineering.exp_matched_bed_vs_kg import DELTA, PRIMARY_EPS
from experiment.protein_engineering.exp_real_world_applications import (
    GB1_TEMPLATES as ORIG_GB1_TEMPLATES,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
)
from experiment.protein_engineering.exp_real_world_validation import TRPB_TEMPLATES
from experiment.protein_engineering.exp_v15_protein_7method import _load_protein_problem

DEST = ROOT / "results/bayesian_ucd_v1/v37_df_lower_bound"
V32_PARQUET = ROOT / "results/bayesian_ucd_v1/v32_df_localized_validation/v32_part_a_real_benchmarks.parquet"


def _worker_template(task: tuple) -> dict[str, Any]:
    cohort, tmpl_id, eps, delta, spec = task
    if cohort in ("gb1_orig10", "gb1_conf20", "trpb_21"):
        bm = "gb1" if cohort.startswith("gb1") else "trpb"
        prob, ss, _, _, _, _, regrets, *_ = _load_protein_problem(bm, str(spec))
        means = np.array([float(prob.means[lf]) for lf in ss.leaves], dtype=np.float64)
        pts_l, wts_l = zip(
            *[protein_oracle_quadrature(prob.means[lf], prob._lam[lf], prob._hw[lf]) for lf in ss.leaves]
        )
    else:
        dom, bname, bcfg, bmax = spec
        prob = WorFBenchWorkflowProblem(domain=dom, base_config=bcfg, max_upgrades=bmax)
        ss = SupportStructure(prob.graph)
        means = np.array([float(prob.means[lf]) for lf in ss.leaves], dtype=np.float64)
        vals = prob.graph.optimal_values(prob.means)
        opt_mu = float(vals[prob.graph.root])
        regrets = [max(0.0, opt_mu - float(vals[c])) for c in prob.graph.children[prob.graph.root]]
        pts_l = [np.asarray(prob.leaf_scores[lf], dtype=np.float64) for lf in ss.leaves]
        wts_l = [np.full(len(p), 1.0 / float(len(p)), dtype=np.float64) for p in pts_l]

    lb = compute_exact_df_lower_bounds(
        ss, means, pts_l, wts_l, regrets, epsilon=float(eps), delta=float(delta)
    )
    return dict(
        cohort=str(cohort),
        template_id=str(tmpl_id),
        n_leaves=int(ss.m),
        n_actions=int(ss.k),
        epsilon=float(eps),
        delta=float(delta),
        n_eps_optimal_actions=lb.n_eps_optimal_actions,
        n_outsiders_best_action=lb.n_outsiders_best_action,
        n_common_outsiders=lb.n_common_outsiders,
        t_ver_np_lb=lb.t_ver_np_lb,
        t_ver_np_ub=lb.t_ver_np_ub,
        t_pac_np_lb=lb.t_pac_np_lb,
        t_out_only_np_lb=lb.t_out_only_np_lb,
        t_ver_bern_lb=lb.t_ver_bern_lb,
        t_ver_bern_ub=lb.t_ver_bern_ub,
        t_pac_bern_lb=lb.t_pac_bern_lb,
        t_out_only_bern_lb=lb.t_out_only_bern_lb,
        duality_gap_np_pct=round(
            100.0 * max(0.0, lb.t_ver_np_ub - lb.t_ver_np_lb) / max(1e-9, lb.t_ver_np_ub), 4
        ),
        solve_time_s=lb.solve_time_s,
    )


def _summarize_v37(df_lb: pd.DataFrame) -> dict[str, Any]:
    out: dict[str, Any] = {"cohorts": {}}
    v32_df = pd.read_parquet(V32_PARQUET) if V32_PARQUET.is_file() else None

    for coh, g in df_lb.groupby("cohort"):
        entry: dict[str, Any] = dict(
            n_templates=int(len(g)),
            mean_eps_opt_actions=round(float(g["n_eps_optimal_actions"].mean()), 2),
            mean_outsiders=round(float(g["n_outsiders_best_action"].mean()), 1),
            mean_common_outsiders=round(float(g["n_common_outsiders"].mean()), 1),
            mean_t_ver_np_lb=round(float(g["t_ver_np_lb"].mean()), 1),
            median_t_ver_np_lb=round(float(g["t_ver_np_lb"].median()), 1),
            mean_t_pac_np_lb=round(float(g["t_pac_np_lb"].mean()), 1),
            median_t_pac_np_lb=round(float(g["t_pac_np_lb"].median()), 1),
            mean_t_out_only_np_lb=round(float(g["t_out_only_np_lb"].mean()), 1),
            outsider_share_of_ver_pct=round(
                100.0 * float(g["t_out_only_np_lb"].sum()) / max(1e-9, float(g["t_ver_np_lb"].sum())), 1
            ),
            mean_t_ver_bern_lb=round(float(g["t_ver_bern_lb"].mean()), 1),
            mean_t_pac_bern_lb=round(float(g["t_pac_bern_lb"].mean()), 1),
            max_duality_gap_np_pct=round(float(g["duality_gap_np_pct"].max()), 4),
            methods_vs_lb={},
        )
        if v32_df is not None:
            sub32 = v32_df[v32_df["cohort"] == coh]
            lb_map_ver = dict(zip(g["template_id"], g["t_ver_np_lb"]))
            lb_map_pac = dict(zip(g["template_id"], g["t_pac_np_lb"]))
            for meth in ("df_os", "df_root_info", "df_lcv_hoef_se", "df_lcv_eb_se", "df_lcv_adaptive_se"):
                gm = sub32[sub32["method"] == meth]
                if len(gm) == 0:
                    continue
                # Template-level mean evals joined strictly to each template's own exact lower bound!
                tmeans = gm.groupby("template_id")["n_evaluations"].mean()
                common_t = [t for t in tmeans.index if t in lb_map_ver and lb_map_ver[t] > 0]
                if not common_t:
                    continue
                ev_arr = np.array([float(tmeans[t]) for t in common_t])
                ver_arr = np.array([float(lb_map_ver[t]) for t in common_t])
                pac_arr = np.array([float(lb_map_pac[t]) for t in common_t])
                entry["methods_vs_lb"][meth] = dict(
                    mean_evals=round(float(np.mean(ev_arr)), 1),
                    median_evals=round(float(np.median(gm["n_evaluations"].to_numpy(dtype=np.float64))), 1),
                    ratio_mean_vs_t_ver_np=round(float(np.mean(ev_arr) / np.mean(ver_arr)), 2),
                    median_tmpl_ratio_vs_t_ver_np=round(float(np.median(ev_arr / ver_arr)), 2),
                    ratio_mean_vs_t_pac_np=round(float(np.mean(ev_arr) / np.mean(pac_arr)), 2),
                    median_tmpl_ratio_vs_t_pac_np=round(float(np.median(ev_arr / pac_arr)), 2),
                )
        out["cohorts"][str(coh)] = entry
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v37: Exact Distribution-Free Lower Bound Audit")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(32, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []

    if args.smoke:
        tasks.append(("gb1_orig10", ORIG_GB1_TEMPLATES[0], PRIMARY_EPS, DELTA, ORIG_GB1_TEMPLATES[0]))
        tasks.append(("trpb_21", TRPB_TEMPLATES[0], PRIMARY_EPS, DELTA, TRPB_TEMPLATES[0]))
        bname, bcfg, bmax = WORFBENCH_BASES[0]
        tasks.append(("worfbench", f"all__{bname}", WB_EPS, DELTA, ("all", bname, bcfg, bmax)))
    else:
        for seq in ORIG_GB1_TEMPLATES:
            tasks.append(("gb1_orig10", seq, PRIMARY_EPS, DELTA, seq))
        for seq in disjoint_gb1_conf_20_templates():
            tasks.append(("gb1_conf20", seq, PRIMARY_EPS, DELTA, seq))
        for seq in TRPB_TEMPLATES:
            tasks.append(("trpb_21", seq, PRIMARY_EPS, DELTA, seq))
        for dom in WORFBENCH_DOMAINS:
            for bname, bcfg, bmax in WORFBENCH_BASES:
                tasks.append(("worfbench", f"{dom}__{bname}", WB_EPS, DELTA, (dom, bname, bcfg, bmax)))

    rows: list[dict[str, Any]] = []
    if args.workers <= 1:
        for tk in tasks:
            rows.append(_worker_template(tk))
    else:
        ctx = mp.get_context("spawn")
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
            futs = [ex.submit(_worker_template, tk) for tk in tasks]
            for f in as_completed(futs):
                rows.append(f.result())

    df = pd.DataFrame(rows).sort_values(["cohort", "template_id"]).reset_index(drop=True)
    summary = _summarize_v37(df)
    summary["meta"] = dict(
        suite="v37_df_lower_bound",
        git_commit=git_commit_hash(ROOT),
        n_templates=int(len(df)),
        runtime_s=round(time.perf_counter() - t0, 2),
        smoke=bool(args.smoke),
    )

    df.to_parquet(args.out_dir / "v37_df_lower_bounds.parquet", index=False)
    df.to_csv(args.out_dir / "v37_df_lower_bounds.csv", index=False)
    (args.out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_manifest(
        args.out_dir,
        experiment_name="v37_df_lower_bound",
        smoke=bool(args.smoke),
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/cross_domain/exp_v37_df_lower_bound.py"},
    )

    print(f"[v37] Done {len(df)} templates in {summary['meta']['runtime_s']:.1f}s -> {args.out_dir}")
    for coh, c in summary["cohorts"].items():
        m_ad = c["methods_vs_lb"].get("df_lcv_adaptive_se", {})
        m_os = c["methods_vs_lb"].get("df_os", {})
        print(
            f"  {coh:12s} (n={c['n_templates']:2d}): NP T_ver*={c['mean_t_ver_np_lb']:7.1f} (med {c['median_t_ver_np_lb']:6.1f}, "
            f"out-share={c['outsider_share_of_ver_pct']:4.1f}%) | T_pac*={c['mean_t_pac_np_lb']:7.1f} | "
            f"Bern T_ver*={c['mean_t_ver_bern_lb']:7.1f} | "
            f"Adaptive-SE/T_ver*={m_ad.get('ratio_mean_vs_t_ver_np','-')}x (med {m_ad.get('median_tmpl_ratio_vs_t_ver_np','-')}x) vs "
            f"DF-OS/T_ver*={m_os.get('ratio_mean_vs_t_ver_np','-')}x (med {m_os.get('median_tmpl_ratio_vs_t_ver_np','-')}x)"
        )


if __name__ == "__main__":
    main()
