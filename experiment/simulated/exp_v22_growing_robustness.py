"""Experiment v22 (Program F): Robustness of Growing-DAG Certification Under Misspecification & Hidden Spikes.

Sweeps the exact requested misspecification ratios ``xi / eps in {0.0, 0.1, 0.25, 0.5, 1.0, 2.0}``
(with ``eps = 0.05``) PLUS an adversarial **Hidden High-Value Spike** stress regime (planting a
hidden terminal violating the optimistic linear prediction by ``+5 * eps = +0.25`` inside an
unexpanded rival subtree, flipping the true optimal root action!).

Compares three certificates under identical black-box expansion & measurement access:
  1. ``model_based``:      uncalibrated linear ellipsoid (bar_xi = 0)
  2. ``robust_global``:    Theorem N.4(a) worst-case ``bar_xi * sqrt(t)`` inflation
  3. ``hybrid_safeguard``: linear feature ellipsoid intersected with per-terminal anytime-valid
                           Empirical Bernstein bounds + online residual-violation detector and
                           adaptive frontier refinement!
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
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

from dagcert.growing import CommutingUpgradeGrowingDAG, ImplicitDAG, SubtreeEnvelope
from dagcert.joint_cost_growing import run_hybrid_growing_campaign
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _stratified_boot_indices,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_csv,
    write_manifest,
)

DEST = ROOT / "results/bayesian_ucd_v1/v22_growing_robustness"
XI_RATIOS: tuple[float, ...] = (0.0, 0.1, 0.25, 0.5, 1.0, 2.0)


class MisspecifiedGrowingDAG(ImplicitDAG):
    """Wrapper around CommutingUpgradeGrowingDAG injecting controlled bounded residual ``true_xi``
    and/or a planted adversarial hidden spike inside an unexpanded rival subtree!"""

    def __init__(
        self,
        *,
        n_sites: int = 6,
        depth: int = 3,
        n_variants: int = 3,
        d: int = 6,
        true_xi: float = 0.0,
        plant_hidden_spike: bool = False,
        spike_boost: float = 0.35,
        seed: int = 0,
    ) -> None:
        self.base = CommutingUpgradeGrowingDAG(
            n_sites=n_sites, depth=depth, n_variants=n_variants, n_root_actions=4, d=d, seed=seed
        )
        self.true_xi = float(true_xi)
        self.plant_hidden_spike = bool(plant_hidden_spike)
        self.spike_boost = float(spike_boost)
        self.seed = int(seed)

        # Find base optimal root action and runner-up rival action for realistic epistatic stress
        base_rv = self.base.true_root_values()
        order_rv = np.argsort(-base_rv)
        self._base_best = int(order_rv[0])
        self._rival_a = int(order_rv[1])
        # Collect terminals exclusively reachable from runner-up rival vs. base leader
        def _terms_of(root_child: Hashable) -> set[Hashable]:
            st_s = [root_child]
            seen = {root_child}
            out_t: set[Hashable] = set()
            while st_s:
                cur = st_s.pop()
                if self.base.is_terminal(cur):
                    out_t.add(cur)
                else:
                    for ch in self.base.expand(cur):
                        if ch not in seen:
                            seen.add(ch)
                            st_s.append(ch)
            return out_t

        best_t = _terms_of(self.base.root_children()[self._base_best])
        rival_t = _terms_of(self.base.root_children()[self._rival_a])
        self._rival_only = rival_t - best_t
        self._best_only = best_t - rival_t

        self._spike_states: set[Hashable] = set()
        if self.plant_hidden_spike:
            # Plant adversarial hidden epistatic spike on the rival's top 6 linear terminals
            # (strictly exclusive to _rival_a so it reliably flips the true optimal root action!)
            riv_sorted = sorted(self._rival_only, key=lambda st: self.base.true_mean(st), reverse=True)
            self._spike_states = set(riv_sorted[:6])
            # Also include the greedy-zero-theta first-child leaf of _rival_a if exclusive
            cur = self.base.root_children()[self._rival_a]
            while not self.base.is_terminal(cur):
                cur = self.base.expand(cur)[0]
            if cur in self._rival_only:
                self._spike_states.add(cur)

        # Compute exact perturbed true root values by enumerating depth-3 DAG (~640 leaves)
        self._true_rv = self._compute_true_root_values()

    def _residual_of(self, state: Hashable) -> float:
        if state in self._spike_states:
            return self.spike_boost
        if self.true_xi <= 0.0:
            return 0.0
        # Structured adversarial epistasis bounded strictly in [-true_xi, +true_xi]:
        # positive synergy on runner-up rival subtree, negative epistasis on linear leader!
        if state in self._rival_only:
            return float(+self.true_xi)
        if state in self._best_only:
            return float(-self.true_xi)
        h = hashlib.blake2b(f"v22|{self.seed}|{state!r}".encode("utf-8"), digest_size=8).digest()
        u = (int.from_bytes(h, "little") / float(1 << 64)) * 2.0 - 1.0
        return float(0.5 * self.true_xi * u)

    def _compute_true_root_values(self) -> np.ndarray:
        vals = np.full(self.base.n_root_actions, -math.inf, dtype=np.float64)
        for a, rc in enumerate(self.base.root_children()):
            stack = [rc]
            seen = {rc}
            best = -math.inf
            while stack:
                st = stack.pop()
                if self.base.is_terminal(st):
                    v = self.true_mean(st)
                    if v > best:
                        best = v
                else:
                    for c in self.base.expand(st):
                        if c not in seen:
                            seen.add(c)
                            stack.append(c)
            vals[a] = best
        return vals

    @property
    def feature_dim(self) -> int:
        return self.base.feature_dim

    @property
    def n_root_actions(self) -> int:
        return self.base.n_root_actions

    @property
    def total_leaf_count(self) -> int:
        return self.base.total_leaf_count

    def root_state(self) -> Hashable:
        return self.base.root_state()

    def root_children(self) -> list[Hashable]:
        return self.base.root_children()

    def is_terminal(self, state: Hashable) -> bool:
        return self.base.is_terminal(state)

    def expand(self, state: Hashable) -> list[Hashable]:
        return self.base.expand(state)

    def envelope(self, state: Hashable) -> SubtreeEnvelope:
        return self.base.envelope(state)

    def true_mean(self, state: Hashable) -> float:
        return float(self.base.true_mean(state) + self._residual_of(state))

    def true_root_values(self) -> np.ndarray:
        return self._true_rv.copy()


def _worker_v22(task: tuple) -> list[dict[str, Any]]:
    regime, xi_ratio, plant_spike, seeds, max_evals, max_exp = task
    eps = 0.05
    # For smooth misspecification, inject bounded structured epistasis |xi(z)| <= xi_ratio * eps.
    # For adversarial hidden spike, keep true_xi = 0 everywhere EXCEPT a localized +0.55 epistatic
    # spike on the runner-up rival branch (violating working_xi = 0.005!).
    true_xi = 0.0 if plant_spike else float(xi_ratio) * eps
    rows: list[dict[str, Any]] = []
    for s in seeds:
        dag = MisspecifiedGrowingDAG(
            n_sites=5, depth=3, n_variants=3, d=5, true_xi=true_xi,
            plant_hidden_spike=plant_spike, spike_boost=0.65, seed=220000 + s,
        )
        w_xi = 0.005 if plant_spike else true_xi
        for mode in ("model_based", "robust_global", "hybrid_safeguard"):
            res = run_hybrid_growing_campaign(
                dag, cert_mode=mode, working_xi=w_xi, global_payoff_upper=3.0,
                epsilon=eps, delta=0.05, obs_std=0.06, prior_lambda=0.10,
                eta=0.5, max_evaluations=max_evals, max_expansions=max_exp, seed=s,
            )
            rows.append(
                {
                    "regime": regime,
                    "xi_over_eps": float(xi_ratio),
                    "plant_spike": bool(plant_spike),
                    "seed": int(s),
                    "cert_mode": mode,
                    "certified": bool(res.certified),
                    "false_certificate": bool(res.false_certificate),
                    "misspec_detected": bool(res.misspec_detected),
                    "true_root_regret": round(float(res.true_root_regret), 6),
                    "n_evaluations": int(res.n_evaluations) if res.certified else int(max_evals),
                    "n_expansions": int(res.n_expansions),
                    "n_unique_terminals": int(res.n_unique_terminals),
                    "n_nodes": int(res.n_nodes),
                    "total_cost": round(float(res.n_evaluations if res.certified else max_evals) + float(res.n_expansions), 2),
                    "total_runtime_s": round(float(res.total_runtime_s), 4),
                }
            )
    return rows


def summarize_v22(rows: list[dict[str, Any]], *, n_boot: int = 10000) -> list[dict[str, Any]]:
    df = pd.DataFrame(rows)
    out: list[dict[str, Any]] = []
    for (reg, xr), grp in df.groupby(["regime", "xi_over_eps"], sort=True):
        for mode, mgrp in grp.groupby("cert_mode", sort=True):
            n = len(mgrp)
            nc = int(mgrp["certified"].sum())
            fc = int(mgrp["false_certificate"].sum())
            md = int(mgrp["misspec_detected"].sum())
            c_lo, c_hi = cp_two_sided_95(nc, n)
            idx = _stratified_boot_indices(np.zeros(n, dtype=np.int32), n_boot, 22101)
            ev_m, ev_lo, ev_hi = _boot_mean_ci(mgrp["n_evaluations"].to_numpy(dtype=np.float64), idx)
            ex_m, _, _ = _boot_mean_ci(mgrp["n_expansions"].to_numpy(dtype=np.float64), idx)
            tc_m, tc_lo, tc_hi = _boot_mean_ci(mgrp["total_cost"].to_numpy(dtype=np.float64), idx)
            out.append(
                {
                    "regime": str(reg), "xi_over_eps": float(xr), "cert_mode": str(mode),
                    "n_campaigns": int(n), "cert_rate": round(nc / float(n), 5),
                    "cert_ci95_lo": round(c_lo, 5), "cert_ci95_hi": round(c_hi, 5),
                    "false_certificates": int(fc), "false_cert_rate": round(fc / float(n), 5),
                    "false_cert_cp95_upper": round(cp_upper_95(fc, n), 5),
                    "misspec_detect_rate": round(md / float(n), 5),
                    "restricted_mean_evals": round(ev_m, 2), "evals_ci95_lo": round(ev_lo, 2), "evals_ci95_hi": round(ev_hi, 2),
                    "mean_expansions": round(ex_m, 2),
                    "mean_unique_terminals": round(float(mgrp["n_unique_terminals"].mean()), 2),
                    "mean_nodes": round(float(mgrp["n_nodes"].mean()), 2),
                    "mean_total_cost": round(tc_m, 2), "cost_ci95_lo": round(tc_lo, 2), "cost_ci95_hi": round(tc_hi, 2),
                    "mean_root_regret": round(float(mgrp["true_root_regret"].mean()), 5),
                    "mean_runtime_s": round(float(mgrp["total_runtime_s"].mean()), 4),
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
    rec_pq = out_dir / "v22_growing_robustness_records.parquet"
    sum_csv = out_dir / "v22_growing_robustness_summary.csv"
    n_boot = 1000 if args.smoke else 10000

    if args.summarize_only:
        df = pd.read_parquet(rec_pq)
        write_csv(sum_csv, summarize_v22(df.to_dict(orient="records"), n_boot=n_boot))
        return

    t0 = time.perf_counter()
    ratios = (0.0, 0.25, 1.0) if args.smoke else XI_RATIOS
    n_seeds = 4 if args.smoke else 50
    max_evals, max_exp = (600, 150) if args.smoke else (1200, 250)
    seeds = list(range(1, n_seeds + 1))

    config = {
        "experiment": "v22_growing_robustness",
        "git_commit": git_commit_hash(ROOT),
        "smoke": bool(args.smoke),
        "xi_over_eps_grid": list(ratios),
        "includes_adversarial_hidden_spike": True,
        "n_seeds": n_seeds,
        "max_evaluations": max_evals,
        "max_expansions": max_exp,
    }
    (out_dir / "config.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    tasks = []
    chunk = 1 if args.smoke else 2
    for xr in ratios:
        for i in range(0, len(seeds), chunk):
            tasks.append(("smooth_misspec", xr, False, seeds[i : i + chunk], max_evals, max_exp))
    for i in range(0, len(seeds), chunk):
        tasks.append(("hidden_spike", 7.0, True, seeds[i : i + chunk], max_evals, max_exp))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        for f in as_completed([ex.submit(_worker_v22, t) for t in tasks]):
            all_rows.extend(f.result())

    all_rows.sort(key=lambda r: (r["regime"], r["xi_over_eps"], r["cert_mode"], r["seed"]))
    df_all = pd.DataFrame(all_rows)
    df_all.to_parquet(rec_pq, index=False, compression="snappy")
    df_all.to_csv(out_dir / "v22_growing_robustness_records.csv", index=False)
    summary = summarize_v22(all_rows, n_boot=n_boot)
    write_csv(sum_csv, summary)
    write_manifest(out_dir, "v22_growing_robustness", smoke=args.smoke, elapsed_s=time.perf_counter() - t0, extra={"n_rows": len(all_rows)})

    print(f"\n[v22] Complete ({len(all_rows)} runs) in {time.perf_counter()-t0:.1f}s -> {out_dir}")
    for r in summary:
        print(
            f"  {r['regime']:14s} | xi/eps={r['xi_over_eps']:4.2f} | {r['cert_mode']:16s} | "
            f"cert={100*r['cert_rate']:5.1f}% | fc={r['false_certificates']:2d}/{r['n_campaigns']:2d} | "
            f"det={100*r['misspec_detect_rate']:4.0f}% | ev={r['restricted_mean_evals']:6.1f} | "
            f"exp={r['mean_expansions']:5.1f} | reg={r['mean_root_regret']:.4f}"
        )


if __name__ == "__main__":
    main()
