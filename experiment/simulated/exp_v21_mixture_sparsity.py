"""Experiment v21 (Program E): Controlled Mixture-Complexity Factorial & Adaptive-k CD-Joint.

Investigates what structural properties make multi-vertex conic witness mixtures indispensable
(e.g. TmTrpB 3.42x collapse under single-witness vs. slight advantage on full-rank M=64):
  1. **Focused Factorial Sweep (5 axes without full Cartesian explosion):**
       - Feature dimension d in {2, 4, 8, 16, 32}
       - Number of competing retained witnesses W in {1, 2, 4, 8, 16}
       - Covariance rank in {low, intermediate, full}
       - Support overlap rho in {0.0, 0.25, 0.5, 0.75}
       - Within-support fitness spread in {tight_ties (0.005), moderate (0.04), dominant_leader (0.15)}
  2. **Witness Sparsity Comparison (under identical exact conic stopping!):**
       ``k in {1, 2, 4, 8, unrestricted}`` + ``adaptive_k`` (expanding k=1->2->4->full on demand).
  3. **Exact Maurey / Approximate Caratheodory Certificate-Gap Audit:**
       Measures exact ``D_t^{(k)}(z, S) - D_t(z, S)`` across k=1..16 vs. theoretical upper bound
       ``beta * min(sigma_wit / sqrt(k), sigma_wit^2 / (2*k*s_*))`` across 200 posterior snapshots!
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

from dagcert._core.v7_bayesian_ucd import JointEllipsoidCertifier, SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior, default_check_schedule
from dagcert.certificates import check_ellipsoid_stopping
from dagcert.graph import SearchDAG
from dagcert.mixture_sparsity import (
    compute_maurey_witness_variance,
    select_k_sparse_cd_joint_arm,
    solve_k_sparse_challenger,
)
from dagcert.posteriors import contrast_rank_of_kernel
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

DEST = ROOT / "results/bayesian_ucd_v1/v21_mixture_sparsity"


def _build_mixture_problem(
    *,
    d: int,
    n_competing: int,
    rank_mode: str,
    overlap: float,
    spread: float,
    seed: int,
) -> tuple[SupportStructure, np.ndarray, np.ndarray, np.ndarray]:
    """Construct controlled DAG exposing witness diversity, covariance rank, overlap, and spread."""
    rng = np.random.default_rng(seed)
    k_act = 4
    n_in = max(16, n_competing + 4)
    n_shared = int(round(overlap * n_in))
    n_priv = n_in - n_shared
    m = n_shared + k_act * n_priv
    supports = []
    shared_ids = np.arange(n_shared, dtype=np.int64)
    for a in range(k_act):
        priv_ids = np.arange(n_shared + a * n_priv, n_shared + (a + 1) * n_priv, dtype=np.int64)
        supports.append(np.concatenate([shared_ids, priv_ids]))
    ss = SupportStructure(SearchDAG.from_supports([s.tolist() for s in supports]), costs=np.ones(m, dtype=np.float64))

    # Properly specified Gaussian linear feature geometry matching Theorem M.6!
    # Coordinate 0 is the fitness axis (theta_0 = 0.30); coordinates 1..r_eff-1 are orthogonal
    # nuisance/uncertainty axes (theta_1.. = 0) with strong prior variance!
    # Action 0's W competing retained witnesses sit at (1.0 - spread_i, e_i), while rival
    # challengers sit at the exact barycenter (0.50, (1/W) sum e_i) -> under low rank,
    # an unrestricted conic witness cancels ALL W orthogonal axes identically, whereas any
    # k-sparse witness incurs exact Theorem M.6 residual variance ~(1/k - 1/W)!
    if rank_mode == "low":
        r_eff = 1 + max(2, min(d, max(4, n_competing)))
        nug = 0.0
    elif rank_mode == "intermediate":
        r_eff = 1 + max(2, min(d, max(4, d // 2)))
        nug = 0.004
    else:
        r_eff = 1 + d
        nug = 0.045

    feats = np.zeros((m, r_eff), dtype=np.float64)
    # Random unit directions in nuisance subspace 1..r_eff-1
    nuis = rng.normal(0.0, 1.0, size=(m, r_eff - 1))
    nuis /= np.maximum(1e-8, np.linalg.norm(nuis, axis=1, keepdims=True))
    feats[:, 1:] = nuis
    feats[:, 0] = rng.uniform(-0.20, 0.10, size=m)
    if n_shared > 0:
        feats[:n_shared, 0] = rng.uniform(0.15, 0.35, size=n_shared)

    priv0 = supports[0][n_shared:]
    n_c_eff = min(n_competing, len(priv0))
    for idx_i, arm_i in enumerate(priv0):
        if idx_i == 0:
            feats[arm_i, 0] = 0.90
        elif idx_i < n_c_eff:
            feats[arm_i, 0] = 0.90 - (spread / 0.30) * (idx_i / float(max(1, n_c_eff - 1)))
        else:
            feats[arm_i, 0] = -0.10
        if idx_i < n_c_eff and n_c_eff >= 2:
            v = np.zeros(r_eff - 1, dtype=np.float64)
            v[idx_i % (r_eff - 1)] = 1.0
            if idx_i >= (r_eff - 1):
                v += 0.25 * rng.normal(size=r_eff - 1)
                v /= max(1e-8, float(np.linalg.norm(v)))
            feats[arm_i, 1:] = v

    c0 = np.mean(feats[priv0[:n_c_eff], 1:], axis=0) if n_c_eff >= 1 else feats[priv0[0], 1:]
    for a in range(1, k_act):
        pa = supports[a][n_shared:]
        feats[pa, 0] = rng.uniform(0.05, 0.28, size=len(pa))
        if len(pa) > 0 and n_c_eff >= 2:
            for j_r in range(min(2, len(pa))):
                feats[pa[j_r], 0] = 0.42 - 0.04 * j_r
                feats[pa[j_r], 1:] = 0.96 * c0 + 0.04 * feats[pa[j_r], 1:]

    # Exact properly-specified mean in span(feats) so joint credible coverage is exact (0 false certs!)
    # Prior covariance: 0.14 * feats @ feats.T + nug * I; theta_star has ||theta_star||_Sigma0 <= 1.1
    theta_star = np.zeros(r_eff, dtype=np.float64)
    theta_star[0] = 0.30
    true_m = 0.50 + feats @ theta_star
    if nug > 0.0:
        # Small properly-specified draw on the diagonal component so full/mid rank is well-specified too
        true_m = true_m + rng.normal(0.0, 0.15 * math.sqrt(nug), size=m)
        # Keep action 0 cleanly optimal by >= 0.10
        best_out = max(float(np.max(true_m[supports[a][n_shared:]])) for a in range(1, k_act))
        if true_m[priv0[0]] < best_out + 0.12:
            true_m[priv0[:n_c_eff]] += (best_out + 0.12 - true_m[priv0[0]])
    kern = 0.16 * (feats @ feats.T) + nug * np.eye(m)
    root_vals = np.array([float(np.max(true_m[s])) for s in ss.supports])
    root_regs = float(np.max(root_vals)) - root_vals
    return ss, kern, true_m, root_regs


def _run_v21_worker(task: tuple) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    axis, cfg_name, d, n_comp, rmode, ov, spr, seeds, cap = task
    obs_std = 0.10
    eps = 0.03
    delta = 0.05
    pol_specs: tuple[tuple[str, int | None, bool], ...] = (
        ("k1_single", 1, False),
        ("k2", 2, False),
        ("k4", 4, False),
        ("k8", 8, False),
        ("unrestricted", None, False),
        ("adaptive_k", None, True),
    )
    rows: list[dict[str, Any]] = []
    audit_rows: list[dict[str, Any]] = []

    for s in seeds:
        ss, kern, true_m, root_regs = _build_mixture_problem(
            d=d, n_competing=n_comp, rank_mode=rmode, overlap=ov, spread=spr, seed=210000 + s
        )
        m = ss.m
        l2a: list[list[int]] = [[] for _ in range(m)]
        for a, sup in enumerate(ss.supports):
            for z in sup:
                l2a[int(z)].append(a)
        r_rank = contrast_rank_of_kernel(kern)
        rng_t = np.random.default_rng(s * 10007 + 71)
        tapes = true_m[:, None] + obs_std * rng_t.standard_normal(size=(m, cap))

        for pname, klim, is_adapt in pol_specs:
            t0 = time.perf_counter()
            post = SharedGaussianPosterior(
                kern, prior_mean=0.50, obs_std=obs_std, beta_mode="posterior_credible", delta=delta, contrast_rank=r_rank
            )
            cert = JointEllipsoidCertifier(ss, epsilon=eps, solver="colgen_lazy", exact_linear_mean=False)
            counts = np.zeros(m, dtype=np.int64)
            certified = False
            rec_a = 0
            supps: list[int] = []
            acq_s = 0.0

            for step in range(1, cap + 1):
                td = step - 1
                if td > 0 and default_check_schedule(td, full_every_step=False):
                    ok, act_b, _ = check_ellipsoid_stopping(cert, ss, post.mean, post.sigma_mat, post.beta(), eps)
                    if ok:
                        certified = True
                        rec_a = int(act_b)
                        break
                arm, ssz, _, dt_a = select_k_sparse_cd_joint_arm(
                    supports=ss, leaf_to_actions=l2a, posterior=post, certifier=cert,
                    beta=post.beta(), epsilon=eps, k_max=klim, adaptive_k=is_adapt,
                )
                acq_s += dt_a
                supps.append(ssz)
                ci = int(counts[arm])
                counts[arm] = ci + 1
                post.observe(arm, float(tapes[arm, ci]))

                # At t=15 on unrestricted run, log exact Maurey k-sparse certificate gap audit!
                if pname == "unrestricted" and step == 15 and axis in ("witness_count", "cov_rank"):
                    b_now = post.beta()
                    sup0 = ss.supports[0]
                    comp0 = ss.complements[0]
                    z0 = int(comp0[0])
                    full_r = solve_k_sparse_challenger(z_idx=z0, sup=sup0, means=post.mean, sigma_mat=post.sigma_mat, beta=b_now, k_max=len(sup0))
                    sig_w = math.sqrt(compute_maurey_witness_variance(full_r.inside_indices, full_r.inside_weights, post.sigma_mat))
                    s_st = math.sqrt(max(1e-18, float(full_r.contrast @ (post.sigma_mat @ full_r.contrast))))
                    for ka in (1, 2, 4, 8):
                        rk = solve_k_sparse_challenger(z_idx=z0, sup=sup0, means=post.mean, sigma_mat=post.sigma_mat, beta=b_now, k_max=ka)
                        audit_rows.append(
                            {
                                "axis": axis,
                                "config": cfg_name,
                                "seed": int(s),
                                "k_max": int(ka),
                                "full_support": int(full_r.support_size),
                                "excess_gap": round(max(0.0, rk.upper_bound - full_r.upper_bound), 6),
                                "maurey_sqrt_bound": round(b_now * sig_w / math.sqrt(ka), 6),
                                "maurey_sharp_bound": round(b_now * min(sig_w / math.sqrt(ka), (sig_w * sig_w) / (2.0 * ka * s_st)), 6),
                            }
                        )

            if not certified:
                ok, act_b, _ = check_ellipsoid_stopping(cert, ss, post.mean, post.sigma_mat, post.beta(), eps)
                if ok:
                    certified = True
                    rec_a = int(act_b)
                else:
                    rec_a = int(np.argmax([float(np.max(post.mean[sp])) for sp in ss.supports]))
            t_reg = float(root_regs[rec_a])
            n_obs_tot = int(np.sum(post.arm_counts))
            rows.append(
                {
                    "axis": axis,
                    "config": cfg_name,
                    "d": int(d),
                    "n_competing": int(n_comp),
                    "rank_mode": rmode,
                    "overlap": float(ov),
                    "spread": float(spr),
                    "seed": int(s),
                    "policy": pname,
                    "certified": certified,
                    "false_certificate": bool(certified and t_reg > eps + 1e-9),
                    "n_evaluations": n_obs_tot if certified else int(cap),
                    "mean_support": round(float(np.mean(supps)) if supps else 1.0, 3),
                    "acq_ms": round(1000.0 * acq_s / float(max(1, n_obs_tot)), 4),
                    "total_runtime_s": round(time.perf_counter() - t0, 4),
                }
            )
    return rows, audit_rows


def summarize_v21(rows: list[dict[str, Any]], *, n_boot: int = 10000) -> list[dict[str, Any]]:
    df = pd.DataFrame(rows)
    out: list[dict[str, Any]] = []
    for (axis, cfg), grp in df.groupby(["axis", "config"], sort=True):
        unr = grp[grp["policy"] == "unrestricted"].set_index("seed")
        for pol, pgrp in grp.groupby("policy", sort=True):
            n = len(pgrp)
            nc = int(pgrp["certified"].sum())
            fc = int(pgrp["false_certificate"].sum())
            c_lo, c_hi = cp_two_sided_95(nc, n)
            idx = _stratified_boot_indices(np.zeros(n, dtype=np.int32), n_boot, 21101)
            ev = pgrp["n_evaluations"].to_numpy(dtype=np.float64)
            ev_m, ev_lo, ev_hi = _boot_mean_ci(ev, idx)
            p_idx = pgrp.set_index("seed")
            common = p_idx.index.intersection(unr.index)
            if len(common) > 0 and pol != "unrestricted":
                idx_r = _stratified_boot_indices(np.zeros(len(common), dtype=np.int32), n_boot, 21102)
                rr, rlo, rhi = _boot_ratio_ci(
                    p_idx.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                    unr.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                    idx_r,
                )
            else:
                rr = rlo = rhi = 1.0
            out.append(
                {
                    "axis": str(axis), "config": str(cfg), "policy": str(pol),
                    "n_campaigns": int(n), "cert_rate": round(nc / float(n), 5),
                    "cert_ci95_lo": round(c_lo, 5), "cert_ci95_hi": round(c_hi, 5),
                    "false_certificates": int(fc), "false_cert_cp95_upper": round(cp_upper_95(fc, n), 5),
                    "restricted_mean": round(ev_m, 2), "rm_ci95_lo": round(ev_lo, 2), "rm_ci95_hi": round(ev_hi, 2),
                    "ratio_vs_unrestricted": round(rr, 4), "ratio_ci95_lo": round(rlo, 4), "ratio_ci95_hi": round(rhi, 4),
                    "mean_support": round(float(pgrp["mean_support"].mean()), 3),
                    "mean_acq_ms": round(float(pgrp["acq_ms"].mean()), 4),
                    "mean_runtime_s": round(float(pgrp["total_runtime_s"].mean()), 4),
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
    rec_pq = out_dir / "v21_mixture_sparsity_records.parquet"
    sum_csv = out_dir / "v21_mixture_sparsity_summary.csv"
    aud_csv = out_dir / "v21_maurey_bound_audit.csv"
    n_boot = 1000 if args.smoke else 10000

    if args.summarize_only:
        df = pd.read_parquet(rec_pq)
        write_csv(sum_csv, summarize_v21(df.to_dict(orient="records"), n_boot=n_boot))
        return

    t0 = time.perf_counter()
    # Focused 18-configuration factorial around canonical anchor (d=8, W=8, low-rank, overlap=0.25, spread=0.005)
    factorial = [
        # Axis 1: Competing retained witnesses W in {1, 2, 4, 8, 16}
        ("witness_count", "W=1",  8,  1, "low", 0.25, 0.005),
        ("witness_count", "W=2",  8,  2, "low", 0.25, 0.005),
        ("witness_count", "W=4",  8,  4, "low", 0.25, 0.005),
        ("witness_count", "W=8",  8,  8, "low", 0.25, 0.005),
        ("witness_count", "W=16", 8, 16, "low", 0.25, 0.005),
        # Axis 2: Feature dimension d in {2, 4, 8, 16, 32}
        ("feature_dim", "d=2",   2, 8, "low", 0.25, 0.005),
        ("feature_dim", "d=4",   4, 8, "low", 0.25, 0.005),
        ("feature_dim", "d=16", 16, 8, "low", 0.25, 0.005),
        ("feature_dim", "d=32", 32, 8, "low", 0.25, 0.005),
        # Axis 3: Covariance rank
        ("cov_rank", "rank=low",  8, 8, "low",          0.25, 0.005),
        ("cov_rank", "rank=mid",  8, 8, "intermediate", 0.25, 0.005),
        ("cov_rank", "rank=full", 8, 8, "full",         0.25, 0.005),
        # Axis 4: Support overlap rho in {0.0, 0.25, 0.5, 0.75}
        ("overlap", "rho=0.00", 8, 8, "low", 0.00, 0.005),
        ("overlap", "rho=0.50", 8, 8, "low", 0.50, 0.005),
        ("overlap", "rho=0.75", 8, 8, "low", 0.75, 0.005),
        # Axis 5: Within-support fitness spread
        ("spread", "spread=0.005_tie",  8, 8, "low", 0.25, 0.005),
        ("spread", "spread=0.040_mod",  8, 8, "low", 0.25, 0.040),
        ("spread", "spread=0.150_lead", 8, 8, "low", 0.25, 0.150),
    ]
    if args.smoke:
        factorial = [factorial[0], factorial[3], factorial[11], factorial[17]]

    n_seeds = 4 if args.smoke else 40
    cap = 1500 if args.smoke else 4000
    seeds = list(range(1, n_seeds + 1))

    config = {
        "experiment": "v21_mixture_sparsity",
        "git_commit": git_commit_hash(ROOT),
        "smoke": bool(args.smoke),
        "n_configs": len(factorial),
        "n_seeds_per_config": n_seeds,
        "cap": cap,
    }
    (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    tasks = []
    for axis, cname, d, nc, rm, ov, spr in factorial:
        for i in range(0, len(seeds), 5):
            tasks.append((axis, cname, d, nc, rm, ov, spr, seeds[i : i + 5], cap))

    all_rows: list[dict[str, Any]] = []
    all_aud: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_run_v21_worker, t) for t in tasks]
        for f in as_completed(futs):
            r_c, a_c = f.result()
            all_rows.extend(r_c)
            all_aud.extend(a_c)

    all_rows.sort(key=lambda r: (r["axis"], r["config"], r["policy"], r["seed"]))
    df_all = pd.DataFrame(all_rows)
    df_all.to_parquet(rec_pq, index=False, compression="snappy")
    df_all.to_csv(out_dir / "v21_mixture_sparsity_records.csv", index=False)
    summary = summarize_v21(all_rows, n_boot=n_boot)
    write_csv(sum_csv, summary)
    if all_aud:
        write_csv(aud_csv, all_aud)
    write_manifest(out_dir, "v21_mixture_sparsity", smoke=args.smoke, elapsed_s=time.perf_counter() - t0, extra={"n_rows": len(all_rows)})

    print(f"\n[v21] Complete ({len(all_rows)} runs) in {time.perf_counter()-t0:.1f}s -> {out_dir}")
    for r in summary:
        if r["policy"] in ("k1_single", "k2", "k4", "unrestricted", "adaptive_k"):
            print(
                f"  {r['axis']:14s} | {r['config']:16s} | {r['policy']:12s} | "
                f"cert={100*r['cert_rate']:5.1f}% | RM={r['restricted_mean']:6.1f} | "
                f"vsUnr={r['ratio_vs_unrestricted']:.3f}x | supp={r['mean_support']:.2f} | fc={r['false_certificates']}"
            )


if __name__ == "__main__":
    main()
