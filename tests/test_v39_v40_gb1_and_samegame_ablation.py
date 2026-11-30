"""Unit & correctness-audit tests for v39 (GB1 fresh-dual Adaptive LMA-CD) & v40 (SameGame matched-trajectory ablation)."""
from __future__ import annotations

import numpy as np
import pandas as pd

from experiment.protein_engineering.exp_v39_gb1_adaptive_lma_ellipsoid import (
    _cert_curve,
    _paired_and_hier_ratio,
    predeclared_gb1_50_templates,
)
from experiment.protein_engineering.exp_v20_real_implicit_search import (
    _build_150_stratified_boards,
    _prepare_samegame_ground_truth,
)
from experiment.simulated.exp_v40_samegame_policy_indep_cert import (
    POLICIES,
    _build_conf_300_boards,
    _det_bounds,
    _exact_small_board_enumeration_audit,
    _run_matched_samegame_trajectory,
)


def test_v40_samegame_matched_trajectory_pathwise_dominance_and_bfs_audit() -> None:
    """Every policy satisfies R_joint <= R_marg at all checkpoints, tau_joint <= tau_marg, 0 FC, and BFS-verified reachability."""
    val_smoke = _build_150_stratified_boards(smoke=True)
    # Test 3 boards (one per stratum) across all 3 search policies
    test_boards = [val_smoke[0], val_smoke[4], val_smoke[8]]
    for stratum, bid, board, horizon in test_boards:
        true_rv, _, pool_cache, b_norm, scale = _prepare_samegame_ground_truth(board, horizon, n_playouts=12)
        opt_v = float(np.max(true_rv))

        # Every cached playout realization must strictly satisfy deterministic combinatorial bounds [L_det, U_det]!
        for (b_s, sc_s), vals in pool_cache.items():
            lb, ub = _det_bounds(b_s, sc_s, b_norm, scale)
            for y in vals:
                assert lb - 1e-12 <= y <= ub + 1e-12

        for pol in POLICIES:
            res = _run_matched_samegame_trajectory(
                board, horizon, policy=pol, canonical_merge=True,
                pool_cache=pool_cache, b_norm=b_norm, scale=scale,
                epsilon=0.05, delta=0.05, max_evaluations=250, max_expansions=120,
                seed=2026, verify_bfs_reach=True,
            )
            au = res["audit"]
            assert au["n_checkpoints"] > 0
            assert au["n_dominance_violations"] == 0
            assert au["n_bfs_reach_violations"] == 0
            rj, rm = res["joint"], res["marginal"]
            assert rj["n_evaluations"] <= rm["n_evaluations"]
            assert rj["n_expansions"] <= rm["n_expansions"]
            assert rj["n_nodes"] <= rm["n_nodes"]
            if rm["certified"]:
                assert rj["certified"]
            for r in (rj, rm):
                tr = max(0.0, opt_v - float(true_rv[int(r["recommended_root"])]))
                assert r["cert_bound_at_stop"] + 1e-9 >= tr
                if r["certified"]:
                    assert tr <= 0.05 + 1e-9


def test_v40_small_board_exact_enumeration_and_disjoint_confirmation_boards() -> None:
    """Full-expansion exact-mean Joint certificate equals offline exact root regret to < 1e-12,
    and confirmation boards are strictly disjoint from validation boards."""
    val_smoke = _build_150_stratified_boards(smoke=True)
    s1_boards = [x for x in val_smoke if x[0] == "S1_endgame_12_18"]
    n_enum = 0
    for _, _, board, horizon in s1_boards:
        true_rv, _, pool_cache, _, _ = _prepare_samegame_ground_truth(board, horizon, n_playouts=12)
        au = _exact_small_board_enumeration_audit(board, horizon, true_rv, pool_cache)
        if au["enumerated"]:
            n_enum += 1
            assert au["max_abs_err"] < 1e-12
    assert n_enum >= 1

    val_set = {b for _, _, b, _ in val_smoke}
    conf_smoke = _build_conf_300_boards(val_set, smoke=True)
    assert len(conf_smoke) == 12
    conf_set = {b for _, _, b, _ in conf_smoke}
    assert len(conf_set) == 12
    assert len(val_set & conf_set) == 0


def test_v39_gb1_50_templates_and_paired_hier_ratio_helpers() -> None:
    """Verify exact 50-template GB1 cohort construction and paired/hierarchical bootstrap ratio helpers."""
    tmpls = predeclared_gb1_50_templates()
    assert len(tmpls) == 50
    assert len(set(tmpls)) == 50

    df_new = pd.DataFrame({
        "template_id": ["T1", "T1", "T2", "T2", "T3", "T3"],
        "seed": [1, 2, 1, 2, 1, 2],
        "n_evaluations": [100, 120, 200, 220, 300, 320],
        "certified": [True, True, True, True, False, False],
    })
    df_ref = pd.DataFrame({
        "template_id": ["T1", "T1", "T2", "T2", "T3", "T3"],
        "seed": [1, 2, 1, 2, 1, 2],
        "n_evaluations": [200, 240, 400, 440, 600, 640],
        "certified": [True, True, False, False, False, False],
    })
    res = _paired_and_hier_ratio(df_new, df_ref, rng=np.random.default_rng(7), n_boot=500)
    assert res["n_pairs"] == 6
    assert abs(res["ratio_new_over_ref"] - 0.5) < 1e-9
    assert abs(res["speedup_ref_over_new"] - 2.0) < 1e-9
    assert abs(res["cert_gain_pp"] - (100.0 * (4 / 6 - 2 / 6))) < 0.02

    curve = _cert_curve(df_new)
    assert curve["2500"] == round(100.0 * 4 / 6, 2)
    assert curve["25000"] == round(100.0 * 4 / 6, 2)

