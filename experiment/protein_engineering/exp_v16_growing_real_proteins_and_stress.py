"""Experiment v16-5: Unsubsampled Real Wet-Lab GB1 (149,361) & TmTrpB (159,129) Growing DAGs
and Controlled Epistatic-Residual (bar_xi) Stress Sweep.

Addresses two complementary empirical questions for Appendix N:
  - **Part 5A (Controlled bar_xi Stress Frontier on 10-Site Deep Proteins):**
      Sweeps the true bounded higher-order epistatic residual ``bar_xi`` across
      ``{0.0, 0.002, 0.004, 0.008, 0.015, 0.025}`` on ``DeepProteinMutagenesisDAG``
      (``k=6``, ``|Z*| = 2,303,725`` variants; both GB1-calibrated and TrpB-calibrated noise)
      under strict Theorem N.4(a) ``bar_xi * sqrt(t)`` inflation, mapping the exact operating
      frontier where bounded-residual linear envelopes certify (100%, 0 false certs) versus
      where strong unstructured higher-order epistasis conservatively saturates the budget.
  - **Part 5B (Full Unsubsampled 20-AA Real Wet-Lab GB1 & TmTrpB Growing-DAG Audit):**
      Runs directly on the complete measured combinatorial datasets (``gb1_wu2016_measured.npz``,
      149,361 variants; ``trpb_johnston2024_measured.npz``, 159,129 variants) with ALL 20 amino
      acids at every site across ``max_edits in {2, 3, 4}`` (``|Z*| ~ 2.2k, 29k, 149k/159k`` —
      where tabular O(M^3) finite-DAG GP/KG requires >178 GB RAM and is physically impossible),
      using zero-leakage physicochemical site embeddings (d=13) across 10 real starting templates
      per landscape. Compares uncalibrated additive working models (``bar_xi = 0.0``) against
      residual-guarded working models (``bar_xi = 0.05``), transparently reporting certification
      rates, false-certificate rates, true root regrets, assays, and materialized node fractions.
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
from typing import Any, Hashable

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert.benchmarks import (
    GB1_NPZ_PATH,
    GB1_TEMPLATES,
    TRPB_NPZ_PATH,
    TRPB_TEMPLATES,
)
from dagcert._core.v6_real_world import (
    GB1_ASSAY_OFFSET,
    GB1_ASSAY_SPAN,
    GB1_FITNESS_MAX,
    TRPB_FITNESS_MAX,
)
from dagcert.growing import (
    ImplicitDAG,
    SubtreeEnvelope,
    run_growing_campaign,
    vectorized_group_sparse_opt_stats,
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
from experiment.protein_engineering.exp_v16_growing_deep_proteins import (
    DeepProteinMutagenesisDAG,
    _AA_LIST,
    _AA_PROPS,
)

DEST = ROOT / "results/bayesian_ucd_v1/v16_growing_real_proteins_and_stress"

_AA_IDX = {ch: i for i, ch in enumerate(_AA_LIST)}

# Leak-free 3-PC physicochemical descriptor (hydrophobicity, steric volume, polarity/charge)
_U_AA, _S_AA, _ = np.linalg.svd(_AA_PROPS, full_matrices=False)
_AA_PC3 = _U_AA[:, :3] * _S_AA[:3]
_AA_PC3 = _AA_PC3 / np.maximum(1e-8, np.linalg.norm(_AA_PC3, axis=1, keepdims=True))

# Process-local cache for the measured 150k lookup tables
_TABLE_CACHE: dict[str, dict[str, float]] = {}


def _load_measured_table(landscape: str) -> dict[str, float]:
    tbl = _TABLE_CACHE.get(landscape)
    if tbl is not None:
        return tbl
    path = GB1_NPZ_PATH if landscape == "gb1" else TRPB_NPZ_PATH
    fmax = GB1_FITNESS_MAX if landscape == "gb1" else TRPB_FITNESS_MAX
    arch = np.load(path, allow_pickle=True)
    vars_ = arch["variants"]
    fit = arch["fitness"].astype(np.float64)
    mu = GB1_ASSAY_OFFSET + GB1_ASSAY_SPAN * (fit / fmax)
    tbl = {str(vars_[i]): float(mu[i]) for i in range(len(vars_))}
    _TABLE_CACHE[landscape] = tbl
    return tbl


class RealMeasuredProteinGrowingDAG(ImplicitDAG):
    """Full 20-AA x 4-site real wet-lab GB1 (149,361) or TmTrpB (159,129) growing DAG.

    - Root actions: Round-1 single-site anchor mutations (from a 6-AA anchor panel across all
      4 sites, yielding K ~ 20-24 zero-containment roots).
    - Continuations: ALL 20 amino acids at every remaining unmutated site up to ``max_edits``
      in {2, 3, 4}, with canonical transposition merging of mutation order (|Z*| up to 159,128).
    - Features (d=13): intercept + 4 site blocks x 3 leak-free physicochemical PCs, with
      exact linear-time ``GroupSparse`` capped-simplex subtree envelopes.
    """

    def __init__(
        self,
        *,
        landscape: str,
        start_seq: str,
        max_edits: int = 4,
        working_xi: float = 0.0,
    ) -> None:
        self.landscape = str(landscape)
        self.start_seq = str(start_seq)
        self.max_edits = int(max_edits)
        self.working_xi = float(working_xi)
        self.table = _load_measured_table(self.landscape)

        self.wt_idx = [_AA_IDX[c] for c in start_seq]
        self.non_wt_aas = [[a for a in range(20) if a != self.wt_idx[p]] for p in range(4)]

        # d = 1 + 4 * 3 = 13: intercept + 4 sites x 3 standardized physicochemical PCs
        self._d = 13
        phi_wt = np.zeros(self._d, dtype=np.float64)
        phi_wt[0] = 1.0
        for p in range(4):
            phi_wt[1 + p * 3 : 1 + (p + 1) * 3] = _AA_PC3[self.wt_idx[p]] / 2.0
        self.phi_wt = phi_wt

        # 20 choices per site (WT choice has 0 shift, enabling exact_count=True envelopes)
        self.site_vecs = np.zeros((4, 20, self._d), dtype=np.float64)
        for p in range(4):
            for a in range(20):
                self.site_vecs[p, a, 1 + p * 3 : 1 + (p + 1) * 3] = (
                    _AA_PC3[a] - _AA_PC3[self.wt_idx[p]]
                ) / 2.0

        cand_aas = list("ACFGWY" if self.landscape == "gb1" else "ACGIKL")
        roots: list[tuple[int, int]] = []
        for p in range(4):
            for ch in cand_aas:
                if ch == start_seq[p]:
                    continue
                a = _AA_IDX[ch]
                if self._seq_of(((p, a),)) in self.table:
                    roots.append((p, a))
        self.root_moves = roots

        # Exact true root values across ALL reachable measured wet-lab variants (<= max_edits)
        best_by_pa: dict[tuple[int, int], float] = {}
        n_reach = 0
        wt = start_seq
        for s, val in self.table.items():
            hd = (s[0] != wt[0]) + (s[1] != wt[1]) + (s[2] != wt[2]) + (s[3] != wt[3])
            if 1 <= hd <= self.max_edits:
                n_reach += 1
                for p in range(4):
                    if s[p] != wt[p]:
                        key = (p, _AA_IDX[s[p]])
                        prev = best_by_pa.get(key)
                        if prev is None or val > prev:
                            best_by_pa[key] = val
        self._root_vals = np.array([best_by_pa.get(mv, -math.inf) for mv in roots], dtype=np.float64)
        self._total_leaves = int(n_reach)
        self._state_meta: dict[Hashable, tuple[np.ndarray, np.ndarray, int]] = {}

    def _seq_of(self, edits: tuple[tuple[int, int], ...]) -> str:
        ch = list(self.start_seq)
        for p, a in edits:
            ch[p] = _AA_LIST[a]
        return "".join(ch)

    @property
    def feature_dim(self) -> int:
        return self._d

    @property
    def n_root_actions(self) -> int:
        return len(self.root_moves)

    @property
    def total_leaf_count(self) -> int:
        return self._total_leaves

    def root_state(self) -> Hashable:
        return ()

    def root_children(self) -> list[Hashable]:
        return [(mv,) for mv in self.root_moves]

    def is_terminal(self, state: Hashable) -> bool:
        if len(state) == 2 and state[0] == "STOP":
            return True
        return len(state) >= self.max_edits and (len(state) == 0 or state[0] != "STOP")

    def _edits(self, state: Hashable) -> tuple[tuple[int, int], ...]:
        if len(state) == 2 and state[0] == "STOP":
            return state[1]  # type: ignore[return-value]
        return state  # type: ignore[return-value]

    def expand(self, state: Hashable) -> list[Hashable]:
        if state == ():
            return self.root_children()
        if self.is_terminal(state):
            return []
        eds = self._edits(state)
        used = {p for p, _ in eds}
        out: list[Hashable] = []
        if self._seq_of(eds) in self.table:
            out.append(("STOP", eds))
        if len(eds) < self.max_edits:
            for p in range(4):
                if p in used:
                    continue
                for a in self.non_wt_aas[p]:
                    nxt = tuple(sorted(eds + ((p, a),)))
                    if len(nxt) == self.max_edits:
                        if self._seq_of(nxt) in self.table:
                            out.append(nxt)
                    else:
                        out.append(nxt)
        return out

    def _get_meta(self, state: Hashable) -> tuple[np.ndarray, np.ndarray, int]:
        m = self._state_meta.get(state)
        if m is not None:
            return m
        eds = self._edits(state)
        base = self.phi_wt.copy()
        used = np.zeros(4, dtype=bool)
        for p, a in eds:
            base += self.site_vecs[p, a]
            used[p] = True
        rem = 0 if self.is_terminal(state) else (self.max_edits - len(eds))
        m = (base, used, rem)
        self._state_meta[state] = m
        return m

    def greedy_child_hint(self, state: Hashable, children: list[Hashable], theta_hat: np.ndarray) -> Hashable:
        sb = np.max(self.site_vecs @ theta_hat, axis=1)
        best_c = children[0]
        best_v = -math.inf
        for c in children:
            base, used, rem = self._get_meta(c)
            val = float(base @ theta_hat)
            if rem > 0:
                val += float(np.sum(sb[~used]))
            if val > best_v:
                best_v = val
                best_c = c
        return best_c

    def envelope(self, state: Hashable) -> SubtreeEnvelope:
        base, used, rem = self._get_meta(state)
        if rem <= 0:
            return SubtreeEnvelope.point(base, residual=self.working_xi)
        groups = [self.site_vecs[p] for p in range(4) if not used[p]]
        return SubtreeEnvelope.group_sparse(
            base=base, groups=groups, max_groups=rem, exact_count=True, residual=self.working_xi
        )

    def batch_optimistic_stats(
        self,
        states: list[Hashable],
        theta_hat: np.ndarray,
        l_t: np.ndarray,
        v_inv_diag_sqrt: np.ndarray,
        beta: float,
        step_cache: dict[str, Any],
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray] | None:
        metas = [self._get_meta(st) for st in states]
        bases = np.stack([m[0] for m in metas], axis=0)
        used = np.stack([m[1] for m in metas], axis=0)
        rems = np.array([m[2] for m in metas], dtype=np.int64)
        return vectorized_group_sparse_opt_stats(
            self.site_vecs, bases, used, rems, theta_hat, l_t, beta, step_cache, cache_key="real_prot_pc3"
        )

    def true_mean(self, state: Hashable) -> float:
        return self.table[self._seq_of(self._edits(state))]

    def true_root_values(self) -> np.ndarray:
        return self._root_vals.copy()


def _stress_worker(task: tuple) -> list[dict[str, Any]]:
    landscape, k_mut, obs_std, xi_val, seeds, max_evals, max_exp = task
    rows: list[dict[str, Any]] = []
    for s in seeds:
        dag = DeepProteinMutagenesisDAG(
            landscape=landscape,
            n_sites=10,
            n_mut_per_site=5,
            k_mut=k_mut,
            n_root_actions=8,
            d=10,
            epi_residual_bound=xi_val,
            root_gap=0.22,
            seed=16500 + k_mut * 1000 + (0 if landscape == "gb1_calibrated" else 500) + s,
        )
        for pol in ("growing_cd_joint", "growing_best_leaf"):
            res = run_growing_campaign(
                dag,
                policy=pol,
                epsilon=0.05,
                delta=0.05,
                obs_std=obs_std,
                prior_lambda=0.05,
                theta_norm_bound=2.0,
                ellipsoid_mode="credible",
                eta=1.0,
                max_evaluations=max_evals,
                max_expansions=max_exp,
                seed=s,
            )
            rows.append(
                {
                    "part": "5A_xi_stress",
                    "landscape": landscape,
                    "depth_or_k": int(k_mut),
                    "template": f"seed_{s}",
                    "working_xi": float(xi_val),
                    "total_leaf_count": int(dag.total_leaf_count),
                    "seed": int(s),
                    "policy": pol,
                    "certified": bool(res.certified),
                    "n_evaluations": int(res.n_evaluations) if res.certified else int(max_evals),
                    "n_expansions": int(res.n_expansions),
                    "n_nodes": int(res.n_nodes),
                    "expanded_frac": res.n_nodes / float(max(1, dag.total_leaf_count)),
                    "true_root_regret": round(float(res.true_root_regret), 6),
                    "false_certificate": bool(res.false_certificate),
                    "total_runtime_s": round(float(res.total_runtime_s), 4),
                }
            )
    return rows


def _real_worker(task: tuple) -> list[dict[str, Any]]:
    landscape, start_seq, max_edits, obs_std, xi_val, seeds, policies, max_evals, max_exp = task
    dag = RealMeasuredProteinGrowingDAG(
        landscape=landscape,
        start_seq=start_seq,
        max_edits=max_edits,
        working_xi=xi_val,
    )
    pm = np.zeros(dag.feature_dim, dtype=np.float64)
    pm[0] = 0.25
    rows: list[dict[str, Any]] = []
    for s in seeds:
        for pol in policies:
            res = run_growing_campaign(
                dag,
                policy=pol,
                epsilon=0.03,
                delta=0.05,
                obs_std=obs_std,
                prior_lambda=0.10,
                prior_mean=pm,
                ellipsoid_mode="credible",
                eta=0.5,
                max_evaluations=max_evals,
                max_expansions=max_exp,
                seed=s,
            )
            rows.append(
                {
                    "part": "5B_real_unsubsampled",
                    "landscape": landscape,
                    "depth_or_k": int(max_edits),
                    "template": start_seq,
                    "working_xi": float(xi_val),
                    "total_leaf_count": int(dag.total_leaf_count),
                    "seed": int(s),
                    "policy": pol,
                    "certified": bool(res.certified),
                    "n_evaluations": int(res.n_evaluations) if res.certified else int(max_evals),
                    "n_expansions": int(res.n_expansions),
                    "n_nodes": int(res.n_nodes),
                    "expanded_frac": res.n_nodes / float(max(1, dag.total_leaf_count)),
                    "true_root_regret": round(float(res.true_root_regret), 6),
                    "false_certificate": bool(res.false_certificate),
                    "total_runtime_s": round(float(res.total_runtime_s), 4),
                }
            )
    return rows


def summarize_suite5(rows: list[dict[str, Any]], *, n_boot: int = 10000) -> list[dict[str, Any]]:
    df = pd.DataFrame(rows)
    out: list[dict[str, Any]] = []
    for (part, ls, dk, xi), grp in df.groupby(["part", "landscape", "depth_or_k", "working_xi"], sort=True):
        cd_sub = grp[grp["policy"] == "growing_cd_joint"].set_index(["template", "seed"])
        for pol, pgrp in grp.groupby("policy", sort=True):
            n = len(pgrp)
            nc = int(pgrp["certified"].sum())
            fc = int(pgrp["false_certificate"].sum())
            c_lo, c_hi = cp_two_sided_95(nc, n)
            fc_hi = cp_upper_95(fc, n)
            ev = pgrp["n_evaluations"].to_numpy(dtype=np.float64)
            nd = pgrp["n_nodes"].to_numpy(dtype=np.float64)
            ex = pgrp["n_expansions"].to_numpy(dtype=np.float64)
            reg = pgrp["true_root_regret"].to_numpy(dtype=np.float64)
            strata_p = (
                np.zeros(n, dtype=np.int32)
                if str(part) == "5A_xi_stress"
                else pgrp["template"].astype(str).to_numpy()
            )
            idx_p = _stratified_boot_indices(strata_p, n_boot, 16501)
            ev_m, ev_lo, ev_hi = _boot_mean_ci(ev, idx_p)
            nd_m, nd_lo, nd_hi = _boot_mean_ci(nd, idx_p)
            ex_m, _, _ = _boot_mean_ci(ex, idx_p)
            reg_m, _, _ = _boot_mean_ci(reg, idx_p)

            p_idx = pgrp.set_index(["template", "seed"])
            common = p_idx.index.intersection(cd_sub.index)
            if len(common) > 0 and pol != "growing_cd_joint":
                strata_c = (
                    np.zeros(len(common), dtype=np.int32)
                    if str(part) == "5A_xi_stress"
                    else np.array([str(k[0]) for k in common], dtype=object)
                )
                idx_c = _stratified_boot_indices(strata_c, n_boot, 16505)
                ev_r, ev_r_lo, ev_r_hi = _boot_ratio_ci(
                    p_idx.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                    cd_sub.loc[common, "n_evaluations"].to_numpy(dtype=np.float64),
                    idx_c,
                )
                nd_r, nd_r_lo, nd_r_hi = _boot_ratio_ci(
                    p_idx.loc[common, "n_nodes"].to_numpy(dtype=np.float64),
                    cd_sub.loc[common, "n_nodes"].to_numpy(dtype=np.float64),
                    idx_c,
                )
            else:
                ev_r = ev_r_lo = ev_r_hi = 1.0
                nd_r = nd_r_lo = nd_r_hi = 1.0

            out.append(
                {
                    "part": str(part),
                    "landscape": str(ls),
                    "depth_or_k": int(dk),
                    "working_xi": float(xi),
                    "policy": str(pol),
                    "mean_total_leaves": round(float(pgrp["total_leaf_count"].mean()), 1),
                    "n_campaigns": int(n),
                    "n_certified": int(nc),
                    "cert_rate": round(nc / float(n), 5),
                    "cert_ci95_lo": round(c_lo, 5),
                    "cert_ci95_hi": round(c_hi, 5),
                    "false_certificates": int(fc),
                    "false_cert_rate": round(fc / float(n), 5),
                    "false_cert_cp95_upper": round(fc_hi, 5),
                    "restricted_mean_evals": round(ev_m, 2),
                    "evals_ci95_lo": round(ev_lo, 2),
                    "evals_ci95_hi": round(ev_hi, 2),
                    "mean_expansions": round(ex_m, 2),
                    "mean_nodes": round(nd_m, 2),
                    "nodes_ci95_lo": round(nd_lo, 2),
                    "nodes_ci95_hi": round(nd_hi, 2),
                    "mean_expanded_frac": round(float(pgrp["expanded_frac"].mean()), 6),
                    "mean_root_regret": round(reg_m, 5),
                    "eval_ratio_vs_cd": round(ev_r, 4),
                    "eval_ratio_ci95_lo": round(ev_r_lo, 4),
                    "eval_ratio_ci95_hi": round(ev_r_hi, 4),
                    "node_ratio_vs_cd": round(nd_r, 4),
                    "node_ratio_ci95_lo": round(nd_r_lo, 4),
                    "node_ratio_ci95_hi": round(nd_r_hi, 4),
                    "mean_runtime_s": round(float(pgrp["total_runtime_s"].mean()), 4),
                }
            )
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, default=DEST)
    ap.add_argument("--workers", type=int, default=min(24, max(1, os.cpu_count() or 1)))
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--summarize-only", action="store_true")
    args = ap.parse_args()

    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    rec_csv = out_dir / "v16_growing_real_proteins_and_stress_records.csv"
    rec_pq = out_dir / "v16_growing_real_proteins_and_stress_records.parquet"
    sum_csv = out_dir / "v16_growing_real_proteins_and_stress_summary.csv"
    n_boot = 1000 if args.smoke else 10000

    if args.summarize_only:
        df = pd.read_csv(rec_csv)
        summary = summarize_suite5(df.to_dict(orient="records"), n_boot=n_boot)
        write_csv(sum_csv, summary)
        write_manifest(
            out_dir,
            "v16_growing_real_proteins_and_stress",
            smoke=args.smoke,
            elapsed_s=0.0,
            extra={"n_runs": len(df)},
        )
        print(f"Re-summarized {len(df)} records -> {sum_csv}")
        for r in summary:
            print(
                f"  {r['part']:20s} | {r['landscape']:15s} | k={r['depth_or_k']} | xi={r['working_xi']:.3f} | "
                f"{r['policy']:18s} | cert={100*r['cert_rate']:5.1f}% | fc={r['false_certificates']:2d}/{r['n_campaigns']:2d} | "
                f"ev={r['restricted_mean_evals']:6.1f} | nd={r['mean_nodes']:7.1f} ({100*r['mean_expanded_frac']:5.2f}%) | "
                f"reg={r['mean_root_regret']:.4f} | t={r['mean_runtime_s']:.2f}s"
            )
        return

    t0 = time.perf_counter()
    xi_grid = (0.0, 0.004, 0.015) if args.smoke else (0.0, 0.002, 0.004, 0.008, 0.015, 0.025)
    stress_seeds = list(range(2)) if args.smoke else list(range(20))
    real_gb1_tmpls = list(GB1_TEMPLATES[:2]) if args.smoke else list(GB1_TEMPLATES[:10])
    real_trpb_tmpls = list(TRPB_TEMPLATES[:2]) if args.smoke else list(TRPB_TEMPLATES[:10])
    real_seeds = [101] if args.smoke else [101, 102, 103]
    real_depths = (2, 4) if args.smoke else (2, 3, 4)
    real_xis = (0.0, 0.05)

    config = {
        "experiment": "v16_growing_real_proteins_and_stress",
        "git_commit": git_commit_hash(ROOT),
        "smoke": bool(args.smoke),
        "part_5A_xi_stress": {
            "landscapes": ["gb1_calibrated", "trpb_calibrated"],
            "k_mut": 6,
            "total_leaves": 2303725,
            "xi_grid": list(xi_grid),
            "n_seeds": len(stress_seeds),
            "max_evals": 2000,
            "max_expansions": 1000,
        },
        "part_5B_real_unsubsampled": {
            "gb1_templates": real_gb1_tmpls,
            "trpb_templates": real_trpb_tmpls,
            "max_edits": list(real_depths),
            "working_xis": list(real_xis),
            "seeds_per_template": real_seeds,
            "feature_dim": 13,
            "epsilon": 0.03,
            "max_evals": 1200,
            "max_expansions": 350,
        },
    }
    (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    stress_tasks = []
    for ls, osd in (("gb1_calibrated", 0.10), ("trpb_calibrated", 0.07)):
        for xv in xi_grid:
            for i in range(0, len(stress_seeds), 2):
                stress_tasks.append((ls, 6, osd, xv, stress_seeds[i : i + 2], 2000, 1000))

    real_tasks = []
    for ls, tmpls, osd in (("gb1", real_gb1_tmpls, 0.08), ("trpb", real_trpb_tmpls, 0.046)):
        for me in real_depths:
            pols = ("growing_cd_joint", "growing_best_leaf", "growing_gp_os") if me == 2 else (
                "growing_cd_joint",
                "growing_best_leaf",
            )
            for xv in real_xis:
                for tmpl in tmpls:
                    for s in real_seeds:
                        for pol in pols:
                            real_tasks.append((ls, tmpl, me, osd, xv, [s], (pol,), 1200, 350))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_stress_worker, t) for t in stress_tasks] + [
            ex.submit(_real_worker, t) for t in real_tasks
        ]
        done = 0
        for f in as_completed(futs):
            all_rows.extend(f.result())
            done += 1
            if done % 20 == 0 or done == len(futs):
                print(
                    f"[v16-5] {done}/{len(futs)} tasks ({len(all_rows)} runs, {time.perf_counter() - t0:.1f}s)",
                    flush=True,
                )

    all_rows.sort(
        key=lambda r: (r["part"], r["landscape"], r["depth_or_k"], r["working_xi"], r["template"], r["seed"], r["policy"])
    )
    write_csv(rec_csv, all_rows)
    pd.DataFrame(all_rows).to_parquet(rec_pq, index=False)
    summary = summarize_suite5(all_rows, n_boot=n_boot)
    write_csv(sum_csv, summary)

    write_manifest(
        out_dir,
        "v16_growing_real_proteins_and_stress",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"n_runs": len(all_rows)},
    )
    print(f"\n[v16-5] Complete ({len(all_rows)} runs) in {time.perf_counter() - t0:.1f}s -> {out_dir}")
    for r in summary:
        print(
            f"  {r['part']:20s} | {r['landscape']:15s} | k={r['depth_or_k']} | xi={r['working_xi']:.3f} | "
            f"{r['policy']:18s} | cert={100*r['cert_rate']:5.1f}% | fc={r['false_certificates']:2d}/{r['n_campaigns']:2d} | "
            f"ev={r['restricted_mean_evals']:6.1f} | nd={r['mean_nodes']:7.1f} ({100*r['mean_expanded_frac']:5.2f}%) | "
            f"reg={r['mean_root_regret']:.4f}"
        )


if __name__ == "__main__":
    main()
