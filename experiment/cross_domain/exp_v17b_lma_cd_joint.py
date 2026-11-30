"""Experiment v17b: Linearized Margin-Aware CD-Joint (LMA-CD-Joint) & Active-Challenger Ablation.

Companion additive suite paired 1-to-1 with the archived ``v17_ma_cd_joint_phasea`` and
``v17_ma_cd_joint_phaseb`` cohorts (identical seeds, problem instances, observation tapes,
posteriors, and exact conic stopping rules — zero modification to archived v17 manifests).

Evaluates:
  - Phase A (disjoint dev, 505 paired campaigns/policy): ``lma_cd_joint`` & ``ac_ma_cd_joint``
  - Phase B (full expanded, 5,050 paired campaigns/policy): ``lma_cd_joint``

Computes exact 10,000-resample stratified paired (+ hierarchical template) bootstrap 95% CIs
comparing ``lma_cd_joint`` against all archived comparators (``cd_joint``, ``ma_cd_joint_safe``,
``gp_os``, ``gp_root_info``, ``cd_joint_single_witness``), including the nested 10-template
GB1 cohort (``gb1_orig10``) and full checkpoint trajectories.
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
import shutil
import sys
import time
from typing import Any, Sequence

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_median_ci,
    _boot_ratio_ci,
    _hierarchical_template_boot_indices,
    _stratified_boot_indices,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_csv,
    write_manifest,
)
from experiment.cross_domain.exp_v17_margin_aware import (
    ALL_BENCHMARKS,
    CHECKPOINTS,
    DEST_BASE,
    ORIG_GB1_TEMPLATES,
    PHASE_B_GB1_SEEDS,
    PHASE_B_TRPB_SEEDS,
    PROT_CAP,
    SYN_CAP,
    SYN_CONDITIONS,
    TRPB_TEMPLATES,
    WF_CAP,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
    _protein_worker,
    _synthetic_worker,
    _worfbench_worker,
    predeclared_gb1_50_templates,
)


def _write_union_csv(path: Path, rows: Sequence[dict[str, Any]]) -> None:
    if not rows:
        return
    import csv as _csv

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


def summarize_lma_against_v17(
    new_rows: Sequence[dict[str, Any]],
    v17_rows: Sequence[dict[str, Any]],
    new_methods: Sequence[str],
    *,
    phase: str,
    dataset: str,
    scope: str,
    stratum_key: str,
    unit_keys: tuple[str, ...],
    hierarchical_key: str | None = None,
    include_workflow: bool = False,
    n_boot: int = 10000,
    boot_seed: int = 2026172,
) -> list[dict[str, Any]]:
    """Compute summary metrics + exact paired (+ hierarchical) 95% CIs vs. all 5 references:
    ``cd_joint``, ``ma_cd_joint_safe``, ``gp_os``, ``gp_root_info``, and ``cd_joint_single_witness``."""
    by_m: dict[str, dict[tuple, dict]] = {}
    for r in list(v17_rows) + list(new_rows):
        m = str(r["acquisition_method"])
        k = tuple(r[uk] for uk in unit_keys)
        by_m.setdefault(m, {})[k] = r

    ref_names = ("cd_joint", "ma_cd_joint_safe", "gp_os", "gp_root_info", "cd_joint_single_witness")
    present_refs = [m for m in ref_names if m in by_m]
    all_methods = [m for m in new_methods if m in by_m]
    if not all_methods:
        return []

    common_keys = sorted(set.intersection(*(set(by_m[m].keys()) for m in (*all_methods, *present_refs))))
    if not common_keys:
        common_keys = sorted(set.intersection(*(set(by_m[m].keys()) for m in all_methods)))

    strata = np.asarray([str(by_m[all_methods[0]][k][stratum_key]) for k in common_keys], dtype=object)
    m_boot = _stratified_boot_indices(strata, n_boot=n_boot, seed=boot_seed)
    hier_idx = None
    if hierarchical_key is not None:
        h_labels = np.asarray([str(by_m[all_methods[0]][k][hierarchical_key]) for k in common_keys], dtype=object)
        if len(set(h_labels.tolist())) >= 2:
            hier_idx = _hierarchical_template_boot_indices(h_labels, n_boot=n_boot, seed=boot_seed + 11)

    ref_evals = {
        ref: np.array([float(by_m[ref][k]["n_evaluations"]) for k in common_keys], dtype=np.float64)
        for ref in present_refs
    }

    out: list[dict[str, Any]] = []
    for m in all_methods:
        rows_m = [by_m[m][k] for k in common_keys]
        n = len(rows_m)
        evals = np.array([float(r["n_evaluations"]) for r in rows_m], dtype=np.float64)
        certs = np.array([bool(r["certified"]) for r in rows_m], dtype=bool)
        fcs = np.array([bool(r["false_certificate"]) for r in rows_m], dtype=bool)
        regs = np.array([float(r["true_root_regret"]) for r in rows_m], dtype=np.float64)
        jcovs = np.array([bool(r["joint_coverage"]) for r in rows_m], dtype=bool)
        in_fr = np.array([float(r["inside_query_frac"]) for r in rows_m], dtype=np.float64)
        sg_r = np.array([float(r["safeguard_rate"]) for r in rows_m], dtype=np.float64)
        ma_r = np.array([float(r["ma_query_frac"]) for r in rows_m], dtype=np.float64)
        supp = np.array([float(r["mean_mixture_support"]) for r in rows_m], dtype=np.float64)
        acq_ms = np.array([float(r["acq_ms_per_query"]) for r in rows_m], dtype=np.float64)
        rts = np.array([float(r["total_runtime_s"]) for r in rows_m], dtype=np.float64)

        rm, rm_lo, rm_hi = _boot_mean_ci(evals, m_boot)
        med, med_lo, med_hi = _boot_median_ci(evals, m_boot)
        reg_m, reg_lo, reg_hi = _boot_mean_ci(regs, m_boot)
        rt_m, rt_lo, rt_hi = _boot_mean_ci(rts, m_boot)
        n_cert = int(np.sum(certs))
        n_fc = int(np.sum(fcs))
        c_lo, c_hi = cp_two_sided_95(n_cert, n)

        row: dict[str, Any] = {
            "phase": phase,
            "dataset": dataset,
            "scope": scope,
            "acquisition_method": m,
            "n_campaigns": n,
            "n_certified": n_cert,
            "cert_rate": round(n_cert / float(n), 5),
            "cert_ci95_lo": round(c_lo, 5),
            "cert_ci95_hi": round(c_hi, 5),
            "restricted_mean": round(rm, 2),
            "rm_ci95_lo": round(rm_lo, 2),
            "rm_ci95_hi": round(rm_hi, 2),
            "capped_median": round(med, 2),
            "med_ci95_lo": round(med_lo, 2),
            "med_ci95_hi": round(med_hi, 2),
            "false_certificates": n_fc,
            "false_cert_cp95_upper": round(cp_upper_95(n_fc, n), 5),
            "mean_root_regret": round(reg_m, 6),
            "regret_ci95_lo": round(reg_lo, 6),
            "regret_ci95_hi": round(reg_hi, 6),
            "joint_coverage": round(float(np.mean(jcovs)), 5),
            "mean_inside_query_frac": round(float(np.mean(in_fr)), 5),
            "mean_safeguard_rate": round(float(np.mean(sg_r)), 5),
            "mean_ma_query_frac": round(float(np.mean(ma_r)), 5),
            "mean_mixture_support": round(float(np.mean(supp)), 3),
            "mean_acq_ms_per_query": round(float(np.mean(acq_ms)), 4),
            "mean_total_runtime_s": round(rt_m, 4),
            "runtime_ci95_lo": round(rt_lo, 4),
            "runtime_ci95_hi": round(rt_hi, 4),
        }

        for ref, tag in (
            ("cd_joint", "vs_cd"),
            ("ma_cd_joint_safe", "vs_masafe"),
            ("gp_os", "vs_gpos"),
            ("gp_root_info", "vs_gri"),
            ("cd_joint_single_witness", "vs_cd_single"),
        ):
            if ref in ref_evals:
                rat, r_lo, r_hi = _boot_ratio_ci(evals, ref_evals[ref], m_boot)
                row[f"ratio_{tag}"] = round(rat, 4)
                row[f"ratio_{tag}_ci95_lo"] = round(r_lo, 4)
                row[f"ratio_{tag}_ci95_hi"] = round(r_hi, 4)
                if hier_idx is not None:
                    _, hr_lo, hr_hi = _boot_ratio_ci(evals, ref_evals[ref], hier_idx)
                    row[f"hier_ratio_{tag}_ci95_lo"] = round(hr_lo, 4)
                    row[f"hier_ratio_{tag}_ci95_hi"] = round(hr_hi, 4)

        if include_workflow:
            toks = np.array([float(r["total_tokens"]) for r in rows_m], dtype=np.float64)
            hf1 = np.array([float(r["heldout_f1"]) for r in rows_m], dtype=np.float64)
            tm, tm_lo, tm_hi = _boot_mean_ci(toks, m_boot)
            f1_m, f1_lo, f1_hi = _boot_mean_ci(hf1, m_boot)
            row.update(
                {
                    "mean_tokens": round(tm, 1),
                    "mean_tokens_ci95_lo": round(tm_lo, 1),
                    "mean_tokens_ci95_hi": round(tm_hi, 1),
                    "heldout_f1_mean": round(f1_m, 5),
                    "heldout_f1_ci95_lo": round(f1_lo, 5),
                    "heldout_f1_ci95_hi": round(f1_hi, 5),
                }
            )
        out.append(row)
    return out


def summarize_lma_trajectories(
    traj_rows: Sequence[dict[str, Any]], dataset: str, methods: Sequence[str]
) -> list[dict[str, Any]]:
    if not traj_rows:
        return []
    df = pd.DataFrame(traj_rows)
    out: list[dict[str, Any]] = []
    for pol in methods:
        sub_p = df[df["acquisition_method"] == pol]
        if sub_p.empty:
            continue
        for ck in CHECKPOINTS:
            sub = sub_p[sub_p["checkpoint"] == ck]
            if sub.empty:
                continue
            fit_vals = sub["best_eval_retained_fitness"].dropna().to_numpy(dtype=np.float64)
            marg_vals = sub["retained_witness_margin"].dropna().to_numpy(dtype=np.float64)
            var_vals = sub["active_contrast_var"].dropna().to_numpy(dtype=np.float64)
            std_m = sub["std_cert_margin"].dropna().to_numpy(dtype=np.float64)
            out.append(
                {
                    "dataset": dataset,
                    "acquisition_method": pol,
                    "checkpoint": int(ck),
                    "n_active": int(len(sub)),
                    "mean_best_eval_retained_fitness": round(float(np.mean(fit_vals)), 6) if len(fit_vals) else None,
                    "mean_retained_witness_margin": round(float(np.mean(marg_vals)), 6) if len(marg_vals) else None,
                    "mean_active_contrast_var": round(float(np.mean(var_vals)), 8) if len(var_vals) else None,
                    "mean_std_cert_margin": round(float(np.mean(std_m)), 5) if len(std_m) else None,
                    "mean_std_cert_progress": round(float(sub["std_cert_progress"].mean()), 5),
                    "mean_inside_query_frac": round(float(sub["inside_query_frac"].mean()), 5),
                    "mean_safeguard_rate": round(float(sub["safeguard_rate"].mean()), 5),
                    "mean_ma_query_frac": round(float(sub["ma_query_frac"].mean()), 5),
                }
            )
    return out


def _run_bench(
    *,
    bench: str,
    phase: str,
    policies: tuple[str, ...],
    out_dir: Path,
    v17_dir: Path,
    workers: int,
    smoke: bool,
    n_boot: int,
) -> list[dict[str, Any]]:
    ctx = mp.get_context("spawn")
    tasks: list[tuple] = []
    worker_fn: Any = None
    is_phase_a = phase == "A"

    if bench in ("synthetic_main64", "synthetic_confirm_freq_d8"):
        worker_fn = _synthetic_worker
        cap = 1500 if smoke else SYN_CAP
        if is_phase_a:
            n_s = 3 if smoke else 25
            base_s = 9500 if bench == "synthetic_confirm_freq_d8" else 9000
        else:
            n_s = 4 if smoke else 250
            base_s = 5000 if bench == "synthetic_confirm_freq_d8" else 2000
        seeds = list(range(base_s, base_s + n_s))
        chunk = 2 if smoke else 5
        for cid, om, rh in SYN_CONDITIONS:
            for pol in policies:
                for i in range(0, len(seeds), chunk):
                    s_ch = seeds[i : i + chunk]
                    tid = f"{bench}_{cid}_{pol}_{s_ch[0]}_{s_ch[-1]}"
                    tasks.append((tid, bench, cid, om, rh, s_ch, (pol,), cap, True))

    elif bench == "worfbench_cached":
        worker_fn = _worfbench_worker
        cap = 2000 if smoke else WF_CAP
        seeds = list(
            range(790001, 790001 + (2 if smoke else 5))
            if is_phase_a
            else range(780001, 780001 + (2 if smoke else 50))
        )
        chunk = 2 if smoke else 5
        for dom in WORFBENCH_DOMAINS:
            for bname, bcfg, max_u in WORFBENCH_BASES:
                for pol in policies:
                    for i in range(0, len(seeds), chunk):
                        s_ch = seeds[i : i + chunk]
                        tid = f"wf_{dom}_{bname}_{pol}_{s_ch[0]}_{s_ch[-1]}"
                        tasks.append((tid, dom, bname, bcfg, max_u, s_ch, (pol,), cap, True))

    elif bench == "trpb":
        worker_fn = _protein_worker
        cap = 2000 if smoke else PROT_CAP
        tmpls = TRPB_TEMPLATES[:3] if smoke else TRPB_TEMPLATES
        seeds = (
            list(range(892001, 892001 + (2 if smoke else 5)))
            if is_phase_a
            else list(PHASE_B_TRPB_SEEDS[:2] if smoke else PHASE_B_TRPB_SEEDS)
        )
        chunk = 2 if smoke else 5
        for seq in tmpls:
            for pol in policies:
                for i in range(0, len(seeds), chunk):
                    s_ch = seeds[i : i + chunk]
                    tid = f"trpb_{seq}_{pol}_{s_ch[0]}_{s_ch[-1]}"
                    tasks.append((tid, "trpb", seq, (pol,), s_ch, cap, True))

    elif bench == "gb1":
        worker_fn = _protein_worker
        cap = 2000 if smoke else PROT_CAP
        if is_phase_a:
            tmpls = ORIG_GB1_TEMPLATES[:2] if smoke else ORIG_GB1_TEMPLATES
            seeds = list(range(891001, 891001 + (2 if smoke else 10)))
        else:
            tmpls = predeclared_gb1_50_templates()[:2] if smoke else predeclared_gb1_50_templates()
            seeds = list(PHASE_B_GB1_SEEDS[:2] if smoke else PHASE_B_GB1_SEEDS)
        chunk = 2 if smoke else 5
        for seq in tmpls:
            for pol in policies:
                for i in range(0, len(seeds), chunk):
                    s_ch = seeds[i : i + chunk]
                    tid = f"gb1_{seq}_{pol}_{s_ch[0]}_{s_ch[-1]}"
                    tasks.append((tid, "gb1", seq, (pol,), s_ch, cap, True))

    t0 = time.perf_counter()
    print(f"[v17b Phase {phase} | {bench}] {len(tasks)} chunks ({policies}) on {workers} workers...", flush=True)
    done_rows: list[dict[str, Any]] = []
    done_trajs: list[dict[str, Any]] = []
    completed = 0
    with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
        futs = [ex.submit(worker_fn, t) for t in tasks]
        for fut in as_completed(futs):
            _, r_ch, tr_ch = fut.result()
            done_rows.extend(r_ch)
            done_trajs.extend(tr_ch)
            completed += 1
            if completed % max(1, len(tasks) // 5) == 0 or completed == len(tasks):
                print(
                    f"  [{bench}] {completed}/{len(tasks)} chunks ({len(done_rows)} rows, {time.perf_counter()-t0:.1f}s)",
                    flush=True,
                )

    df_rec = pd.DataFrame(done_rows)
    df_rec.to_parquet(out_dir / f"v17b_{bench}_records.parquet", index=False, compression="snappy")
    df_rec.to_csv(out_dir / f"v17b_{bench}_records.csv", index=False)
    if done_trajs:
        df_tr = pd.DataFrame(done_trajs)
        df_tr.to_parquet(out_dir / f"v17b_{bench}_trajectories.parquet", index=False, compression="snappy")
        write_csv(
            out_dir / f"v17b_{bench}_trajectory_summary.csv",
            summarize_lma_trajectories(done_trajs, bench, policies),
        )

    # Load paired v17 archived records (when not smoke) for exact paired bootstrap CIs
    v17_pq = v17_dir / f"v17_{bench}_records.parquet"
    v17_rows = pd.read_parquet(v17_pq).to_dict(orient="records") if (v17_pq.is_file() and not smoke) else []

    is_syn = bench.startswith("synthetic_")
    is_prot = bench in ("gb1", "trpb")
    is_wf = bench == "worfbench_cached"
    stratum_k = "condition" if is_syn else "template_id"
    unit_k = ("condition", "seed") if is_syn else ("template_id", "seed")
    hier_k = "template_id" if is_prot else None

    sum_rows: list[dict[str, Any]] = []
    scopes = ("ALL", *[c[0] for c in SYN_CONDITIONS]) if is_syn else ("ALL",)
    for sc in scopes:
        nr = done_rows if sc == "ALL" else [r for r in done_rows if r["condition"] == sc]
        vr = v17_rows if sc == "ALL" else [r for r in v17_rows if r["condition"] == sc]
        sum_rows.extend(
            summarize_lma_against_v17(
                nr,
                vr,
                policies,
                phase=phase,
                dataset=bench,
                scope=sc,
                stratum_key=stratum_k,
                unit_keys=unit_k,
                hierarchical_key=hier_k,
                include_workflow=is_wf,
                n_boot=n_boot,
                boot_seed=2026172,
            )
        )
    write_csv(out_dir / f"v17b_{bench}_summary.csv", sum_rows)

    # Nested original 10-template GB1 cohort in Phase B
    if bench == "gb1" and not is_phase_a and not smoke:
        orig_set = set(ORIG_GB1_TEMPLATES)
        nr_o = [r for r in done_rows if r["template_id"] in orig_set]
        vr_o = [r for r in v17_rows if r["template_id"] in orig_set]
        orig_sum = summarize_lma_against_v17(
            nr_o,
            vr_o,
            policies,
            phase=phase,
            dataset="gb1_orig10",
            scope="ORIG10",
            stratum_key="template_id",
            unit_keys=("template_id", "seed"),
            hierarchical_key="template_id",
            include_workflow=False,
            n_boot=n_boot,
            boot_seed=2026179,
        )
        write_csv(out_dir / "v17b_gb1_orig10_summary.csv", orig_sum)
        sum_rows.extend(orig_sum)

    for sr in [r for r in sum_rows if r["scope"] in ("ALL", "ORIG10")]:
        print(
            f"  [SUMMARY {sr['dataset']:25s}] {sr['acquisition_method']:16s} | "
            f"cert={100*sr['cert_rate']:5.1f}% | RM={sr['restricted_mean']:7.1f} "
            f"[{sr['rm_ci95_lo']:.1f},{sr['rm_ci95_hi']:.1f}] | "
            f"vsCD={sr.get('ratio_vs_cd', float('nan')):.3f}x "
            f"[{sr.get('ratio_vs_cd_ci95_lo', float('nan')):.3f},{sr.get('ratio_vs_cd_ci95_hi', float('nan')):.3f}] | "
            f"vsMASafe={sr.get('ratio_vs_masafe', float('nan')):.3f}x | "
            f"vsOS={sr.get('ratio_vs_gpos', float('nan')):.3f}x | "
            f"vsGRI={sr.get('ratio_vs_gri', float('nan')):.3f}x | "
            f"in={100*sr['mean_inside_query_frac']:4.1f}% | fc={sr['false_certificates']}",
            flush=True,
        )
    return sum_rows


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--phase", choices=("A", "B"), required=True)
    ap.add_argument("--benchmarks", nargs="+", choices=ALL_BENCHMARKS, default=list(ALL_BENCHMARKS))
    ap.add_argument("--workers", type=int, default=min(24, max(1, os.cpu_count() or 1)))
    ap.add_argument("--out-dir", type=Path, default=None)
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--summarize-only", action="store_true")
    args = ap.parse_args()

    out_dir = (
        args.out_dir
        if args.out_dir is not None
        else DEST_BASE / f"v17b_lma_cd_joint_phase{args.phase.lower()}"
    )
    v17_dir = DEST_BASE / f"v17_ma_cd_joint_phase{args.phase.lower()}"
    out_dir.mkdir(parents=True, exist_ok=True)
    policies: tuple[str, ...] = ("lma_cd_joint", "ac_ma_cd_joint") if args.phase == "A" else ("lma_cd_joint",)
    n_boot = 1000 if args.smoke else 10000

    if args.summarize_only:
        master: list[dict[str, Any]] = []
        for b in ALL_BENCHMARKS:
            rp = out_dir / f"v17b_{b}_records.parquet"
            if not rp.is_file():
                continue
            nr_all = pd.read_parquet(rp).to_dict(orient="records")
            vp = v17_dir / f"v17_{b}_records.parquet"
            vr_all = pd.read_parquet(vp).to_dict(orient="records") if vp.is_file() else []
            is_syn = b.startswith("synthetic_")
            is_prot = b in ("gb1", "trpb")
            is_wf = b == "worfbench_cached"
            sk = "condition" if is_syn else "template_id"
            uk = ("condition", "seed") if is_syn else ("template_id", "seed")
            hk = "template_id" if is_prot else None
            b_rows: list[dict[str, Any]] = []
            for sc in (("ALL", *[c[0] for c in SYN_CONDITIONS]) if is_syn else ("ALL",)):
                nr = nr_all if sc == "ALL" else [r for r in nr_all if r["condition"] == sc]
                vr = vr_all if sc == "ALL" else [r for r in vr_all if r["condition"] == sc]
                b_rows.extend(
                    summarize_lma_against_v17(
                        nr, vr, policies, phase=args.phase, dataset=b, scope=sc,
                        stratum_key=sk, unit_keys=uk, hierarchical_key=hk, include_workflow=is_wf, n_boot=n_boot,
                    )
                )
            write_csv(out_dir / f"v17b_{b}_summary.csv", b_rows)
            master.extend(b_rows)
        if master:
            _write_union_csv(out_dir / f"v17b_phase{args.phase.lower()}_all_benchmarks_summary.csv", master)
        print(f"Re-summarized v17b Phase {args.phase} -> {out_dir}")
        return

    config = {
        "experiment": f"v17b_lma_cd_joint_phase{args.phase.lower()}",
        "phase": args.phase,
        "paired_with": str(v17_dir.relative_to(ROOT)),
        "git_commit": git_commit_hash(ROOT),
        "smoke": bool(args.smoke),
        "policies": list(policies),
        "benchmarks": list(args.benchmarks),
        "algorithmic_settings": {
            "potential": "Cubic certification-deficit potential Phi_t^(3)(a) = (1/3) sum_{z notin S(a)} (beta_t - H_t(z))_+^3",
            "linearized_weights": "lambda_t(z) proportional to (beta_t - H_t(z))_+^2 (exact gradient of -Phi_t^(3))",
            "utility": "Uncapped standardized margin H_{t+1}^{(x,xi)}(z, w) (zero concave-min_z and zero concave-cap Jensen drag)",
            "witness_pool": "current conic mixture + top-4 posterior mean + top-4 UCB (deduplicated)",
            "quadrature": "9-point standard-normal Gauss-Hermite (native C++17 lma_cd_joint_quadrature)",
            "safeguard": "original mean_contrast > eps/2 safeguard overrides lookahead",
            "alternation": "none (q=None, zero periodic alternation)",
            "zero_per_domain_tuning": True,
        },
    }
    (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    t0 = time.perf_counter()
    master_rows: list[dict[str, Any]] = []
    for bench in args.benchmarks:
        master_rows.extend(
            _run_bench(
                bench=bench,
                phase=args.phase,
                policies=policies,
                out_dir=out_dir,
                v17_dir=v17_dir,
                workers=args.workers,
                smoke=args.smoke,
                n_boot=n_boot,
            )
        )
    if master_rows:
        _write_union_csv(out_dir / f"v17b_phase{args.phase.lower()}_all_benchmarks_summary.csv", master_rows)

    write_manifest(
        out_dir,
        f"v17b_lma_cd_joint_phase{args.phase.lower()}",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"phase": args.phase, "policies": list(policies), "benchmarks": list(args.benchmarks)},
    )
    print(f"\n[v17b Phase {args.phase}] Complete in {time.perf_counter()-t0:.1f}s -> {out_dir}", flush=True)


if __name__ == "__main__":
    main()
