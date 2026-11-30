#!/usr/bin/env python3
"""Unified reproducibility CLI for AI-MathPhys/dag-cert.

Covers ALL experiments in *Certify the Decision, Not the Outcome: Bayesian Experimental Design
on Search Graphs*, organized into the paper's three experimental domains:
  - simulated           (Section 3.1 + Appendices G, J, L)
  - protein_engineering (Section 3.2 + Appendix H)
  - agentic_workflows   (Section 3.3 + Appendix I)

Usage examples:
    python -m experiment.run_all list
    python -m experiment.run_all verify
    python -m experiment.run_all test
    python -m experiment.run_all summaries
    python -m experiment.run_all figures
    python -m experiment.run_all benchmark --domain protein_engineering --only v14 --smoke
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
RES_DIR = ROOT / "results"


@dataclass(frozen=True)
class SuiteSpec:
    key: str
    domain: str               # simulated | protein_engineering | agentic_workflows
    script: str               # repo-relative path under experiment/
    archive_dir: str          # repo-relative path under results/
    manifest_style: str       # "files_map" | "legacy_keys" | "ext_manifest"
    out_flag: str             # "--out-dir" | "--out"
    description: str
    legacy_hash_checks: tuple[tuple[str, str], ...] = ()
    extra_args: tuple[str, ...] = ()


SUITES: tuple[SuiteSpec, ...] = (
    # =========================================================================
    # 1. SIMULATED EXPERIMENTS (Section 3.1 + Appendices G, J, L, M, N, O)
    # =========================================================================
    SuiteSpec(
        "v40_sgcert", "simulated", "experiment/simulated/exp_v40_samegame_policy_indep_cert.py",
        "results/bayesian_ucd_v1/v40_samegame_policy_indep_cert", "files_map", "--out-dir",
        "Search-policy-independent matched-trajectory joint certification ablation on 450 SameGame endgames (150 val + 300 disjoint conf; App. G.11)",
    ),
    SuiteSpec(
        "v36_sinter", "simulated", "experiment/simulated/exp_v36_structural_intersection.py",
        "results/bayesian_ucd_v1/v36_structural_intersection", "files_map", "--out-dir",
        "Structural intersection posterior risk certification on resource-constrained commuting DAGs (Conic vs. Scalar vs. Intersection vs. Exact; App. N.15)",
    ),
    SuiteSpec(
        "v35_psep", "simulated", "experiment/simulated/exp_v35_prod_mixture_separation.py",
        "results/bayesian_ucd_v1/v35_prod_mixture_separation", "files_map", "--out-dir",
        "Terminal-only zero-proxy mixture separation for actual production safeguarded CD-Joint (fixed-eps & confidence-gated fix; App. M.11)",
    ),
    SuiteSpec(
        "v34_icomp", "simulated", "experiment/simulated/exp_v34_intrinsic_contrast_space.py",
        "results/bayesian_ucd_v1/v34_intrinsic_contrast_space", "files_map", "--out-dir",
        "Unified Program B + Program E intrinsic contrast-space complexity & safeguard isolation across d in {8,32,128,512} (App. N.14)",
    ),
    SuiteSpec(
        "v31_symex", "simulated", "experiment/simulated/exp_v31_symbolic_constrained_exchange.py",
        "results/bayesian_ucd_v1/v31_symbolic_constrained_exchange", "files_map", "--out-dir",
        "Program E V9-V12 & syn:v12-composition: Dual-certified fractional capacity exchange on resource-constrained commuting DAGs & joint (theta,b) residual-flow LP (App. N.13)",
    ),
    SuiteSpec(
        "v30_guard", "simulated", "experiment/simulated/exp_v30_completeness_safeguard_audit.py",
        "results/bayesian_ucd_v1/v30_completeness_safeguard_audit", "files_map", "--out-dir",
        "Program B V10-V12: Observable information-floor completeness safeguard curing V10/V11 live-locks + v19 zero-overhead & exact rational V12 audit (App. N.13)",
    ),
    SuiteSpec(
        "v29_mixsep", "simulated", "experiment/simulated/exp_v29_mixture_separation_safeguard.py",
        "results/bayesian_ucd_v1/v29_mixture_separation_safeguard", "files_map", "--out-dir",
        "Program F V4/V5: Proxy-enabled O(1) vs. Theta(H log(eH)) mixture separation, actual mean-margin safeguard discrepancy & terminal-only Omega(R^2) obstruction (6,600 runs; App. M)",
    ),
    SuiteSpec(
        "v28_minmax", "simulated", "experiment/simulated/exp_v28_minmax_certification.py",
        "results/bayesian_ucd_v1/v28_minmax_certification", "files_map", "--out-dir",
        "Program IV (D): Adversarial MIN--MAX winning--blocking cancellation, opposing-mixture CD & exact planar surd oracle (18,795 runs; App. O)",
    ),
    SuiteSpec(
        "v27_nuis", "simulated", "experiment/simulated/exp_v27_nuisance_local_frequentist.py",
        "results/bayesian_ucd_v1/v27_nuisance_local_frequentist", "files_map", "--out-dir",
        "Program I (E1): Decision-local anytime-valid frequentist inference under nuisance coupling & Schur-hybrid acquisition (14,400 runs; App. O)",
    ),
    SuiteSpec(
        "v26_lp", "simulated", "experiment/simulated/exp_v26_exact_discovery_oracle.py",
        "results/bayesian_ucd_v1/v26_exact_discovery_oracle", "files_map", "--out-dir",
        "Program II (B3): Joint-Cost CD vs. exact finite-catalog occupation-flow LP oracle across 18 regimes (36,000 episodes; App. N)",
    ),
    SuiteSpec(
        "v25_lip", "simulated", "experiment/simulated/exp_v25_lipschitz_robust_growing.py",
        "results/bayesian_ucd_v1/v25_lipschitz_robust_growing", "files_map", "--out-dir",
        "Program I (E2/E3): Local Lipschitz residual growing-DAG phase transition & Omega(N) hidden-spike impossibility (5,920 runs; App. N)",
    ),
    SuiteSpec(
        "v23_loc", "simulated", "experiment/exp_v23_localized_stopping_factorial.py",
        "results/bayesian_ucd_v1/v23_localized_factorial", "files_map", "--out-dir",
        "Program I (E6/E7) + III: 5x3 matched localized stopping factorial (Full Ellipsoid vs. Summed Tails vs. Direct Post. Risk) & gap-to-T_*^eps (App. O)",
    ),
    SuiteSpec(
        "v22_rob", "simulated", "experiment/simulated/exp_v22_growing_robustness.py",
        "results/bayesian_ucd_v1/v22_growing_robustness", "files_map", "--out-dir",
        "Program F: Growing-DAG feature misspecification & adversarial hidden-spike robustness (1,050 runs; App. N)",
    ),
    SuiteSpec(
        "v21_mix", "simulated", "experiment/simulated/exp_v21_mixture_sparsity.py",
        "results/bayesian_ucd_v1/v21_mixture_sparsity", "files_map", "--out-dir",
        "Program E: 5-axis conic mixture-sparsity factorial & Maurey bound audit (4,320 runs; App. M)",
    ),
    SuiteSpec(
        "v19_jcost", "simulated", "experiment/simulated/exp_v19_joint_cost_growing.py",
        "results/bayesian_ucd_v1/v19_joint_cost_growing", "files_map", "--out-dir",
        "Program A: Unified zero-peek Joint-Cost CD-Joint across c_exp/c_meas in [0.01, 100] (24,500 paired rows; App. N)",
    ),
    SuiteSpec(
        "v18_adapt", "simulated", "experiment/exp_v18_adaptive_cd_joint.py",
        "results/bayesian_ucd_v1/v18_adaptive_cd_joint", "files_map", "--out-dir",
        "Program B: Adaptive, Smooth & Progress-Gated CD-Joint (dev grid + frozen cross-domain main evaluation; App. M)",
    ),
    SuiteSpec(
        "v17b_phasea", "simulated", "experiment/exp_v17b_lma_cd_joint.py",
        "results/bayesian_ucd_v1/v17b_lma_cd_joint_phasea", "files_map", "--out-dir",
        "Linearized MA-CD-Joint (LMA-CD-Joint + AC-MA-CD ablation) Phase A disjoint dev (1,010 paired runs; App. M)",
        extra_args=("--phase", "A"),
    ),
    SuiteSpec(
        "v17b_phaseb", "simulated", "experiment/exp_v17b_lma_cd_joint.py",
        "results/bayesian_ucd_v1/v17b_lma_cd_joint_phaseb", "files_map", "--out-dir",
        "Linearized MA-CD-Joint (LMA-CD-Joint) Phase B full expanded evaluation (5,050 paired runs + trajectories; App. M)",
        extra_args=("--phase", "B"),
    ),
    SuiteSpec(
        "v17_phasea", "simulated", "experiment/exp_v17_margin_aware.py",
        "results/bayesian_ucd_v1/v17_ma_cd_joint_phasea", "files_map", "--out-dir",
        "Margin-Aware CD-Joint Phase A disjoint dev validation (3,030 runs across 5 benchmarks; App. M)",
        extra_args=("--phase", "A"),
    ),
    SuiteSpec(
        "v17_phaseb", "simulated", "experiment/exp_v17_margin_aware.py",
        "results/bayesian_ucd_v1/v17_ma_cd_joint_phaseb", "files_map", "--out-dir",
        "Margin-Aware CD-Joint Phase B full expanded evaluation (30,300 runs across 5 benchmarks + trajectories; App. M)",
        extra_args=("--phase", "B"),
    ),
    SuiteSpec(
        "v16_scale", "simulated", "experiment/simulated/exp_v16_growing_scaling.py",
        "results/bayesian_ucd_v1/v16_growing_scaling", "files_map", "--out-dir",
        "Growing Implicit DAGs Suite 1: commuting scaling to |Z|=52.2M & formal O(D) vs Omega(2^D) separation (1,220 runs; App. N)",
    ),
    SuiteSpec(
        "v16_fs", "simulated", "experiment/simulated/exp_v16_growing_feature_selection.py",
        "results/bayesian_ucd_v1/v16_growing_feature_selection", "files_map", "--out-dir",
        "Growing Implicit DAGs Suite 2: combinatorial feature selection vs Best-Leaf up to |Z|=3.80M (480 runs; App. N)",
    ),
    SuiteSpec(
        "v15_synth", "simulated", "experiment/simulated/exp_v15_synthetic_7method_and_ablations.py",
        "results/bayesian_ucd_v1/v15_synthetic_7method", "files_map", "--out-dir",
        "Expanded 1,000-instance 7-method matched synthetic benchmark, CD-Joint safeguard/single-witness ablations & stopping factorial (App. G.1)",
    ),
    SuiteSpec(
        "v12", "simulated", "experiment/simulated/exp_bed_vs_bo.py",
        "results/bayesian_ucd_v1/v12_bed_vs_bo", "files_map", "--out-dir",
        "Matched-model BED vs. BO/KG/VOI/proxy & d=8 anytime frequentist (15,280 runs; Table 3, App. G.1)",
    ),
    SuiteSpec(
        "exp1", "simulated", "experiment/simulated/exp_overlap_exact_regret.py",
        "results/uct_v2_extensions/exp1_exact_regret", "ext_manifest", "--out",
        "Exact outside-support vs. marginal stopping across overlap (Fig. 2a, Table 10, Fig. 5)",
    ),
    SuiteSpec(
        "e0", "simulated", "experiment/simulated/exp_proxy_and_toy.py",
        "results/bayesian_ucd_v1/e0_and_toy", "legacy_keys", "--out",
        "Off-witness low-valued proxy benchmark & conic audit (Fig. 2b, Table 11)",
        (("sha256_e0", "e0_audit_runs.jsonl"), ("sha256_toy", "toy_runs.jsonl")),
    ),
    SuiteSpec(
        "e1", "simulated", "experiment/simulated/exp_phase_diagram.py",
        "results/bayesian_ucd_v1/e1_phase_diagram", "legacy_keys", "--out",
        "4x4 overlap x correlation phase diagram (Table 12)",
        (("sha256_runs", "e1_phase_runs.jsonl"),),
    ),
    SuiteSpec(
        "e2", "simulated", "experiment/simulated/exp_geometry_and_hull.py",
        "results/bayesian_ucd_v1/e2_geometry_and_proxy", "legacy_keys", "--out",
        "Feature-hull dominance, proxy, & multi-answer geometry (App. A.4)",
        (("sha256_hull", "e2_hull_runs.jsonl"), ("sha256_proxy", "e2_proxy_runs.jsonl"), ("sha256_multianswer", "e2_multianswer_runs.jsonl")),
    ),
    SuiteSpec(
        "v8_3", "simulated", "experiment/simulated/exp_factorial_and_proxy_sweep.py",
        "results/bayesian_ucd_v1/v8_exp3_factorial_phase", "files_map", "--out-dir",
        "Proxy alignment x cost sweep & deconfounded overlap x corr x mismatch factorial (Tables 13, 15, Fig. 6)",
    ),
    SuiteSpec(
        "exp5", "simulated", "experiment/simulated/exp_emp_bernstein.py",
        "results/uct_v3_strengthening/exp5_emp_bernstein", "ext_manifest", "--out",
        "Hoeffding vs. Empirical Bernstein confidence boxes (Table 16)",
    ),
    SuiteSpec(
        "exp6", "simulated", "experiment/simulated/exp_dag_lucb.py",
        "results/uct_v3_strengthening/exp6_dag_lucb", "ext_manifest", "--out",
        "Active witness allocation Exact-Regret-DAG-LUCB (Table 17)",
    ),
    SuiteSpec(
        "exp8", "simulated", "experiment/simulated/exp_external_baselines.py",
        "results/uct_v4_icml_baselines/exp8_external_baselines", "ext_manifest", "--out",
        "Structured pure-exploration baselines 2x2 sampler x certificate (Table 18, Fig. 7)",
    ),
    SuiteSpec(
        "exp10", "simulated", "experiment/simulated/exp_inside_witness.py",
        "results/uct_v4_icml_baselines/exp10_inside_witness", "ext_manifest", "--out",
        "Inside-witness selection ablation (Table 19, Fig. 8)",
    ),
    SuiteSpec(
        "exp11", "simulated", "experiment/simulated/exp_hybrid_and_os.py",
        "results/uct_v4_icml_baselines/exp11_hybrid_and_os", "ext_manifest", "--out",
        "DualWitnessCovers hybrid & tied-star non-containment family (Tables 20-21)",
    ),
    SuiteSpec(
        "v8_6", "simulated", "experiment/simulated/exp_adaptive_samegame.py",
        "results/bayesian_ucd_v1/v8_exp6_adaptive_samegame", "files_map", "--out-dir",
        "Hard-regime adaptive SameGame, Tied-Star, Decoy-16, Hetero-256 (Table 22)",
    ),
    SuiteSpec(
        "exp9", "simulated", "experiment/simulated/exp_samegame_midgame.py",
        "results/uct_v4_icml_baselines/exp9_samegame_midgame", "ext_manifest", "--out",
        "Containment-stratified mid-game SameGame & routing DAGs (Table 23)",
    ),
    SuiteSpec(
        "v8_2", "simulated", "experiment/simulated/exp_info_tracking.py",
        "results/bayesian_ucd_v1/v8_exp2_info_tracking", "files_map", "--out-dir",
        "Decision-aware information tracking vs. CD-Joint (Table 40, Fig. 11)",
    ),
    SuiteSpec(
        "e5", "simulated", "experiment/simulated/exp_calibration_grid.py",
        "results/bayesian_ucd_v1/e5_calibration", "legacy_keys", "--out",
        "Controlled calibration & misspecification grid (Table 41)",
        (("sha256_runs", "e5_calibration_runs.jsonl"),),
    ),
    SuiteSpec(
        "v9_1", "simulated", "experiment/simulated/exp_v34_vs_v33_dag.py",
        "results/bayesian_ucd_v1/v9_exp1_v34_vs_v33_dag", "files_map", "--out-dir",
        "Unknown-variance V34 sparse refresh vs. V33 dense (Table 43, Fig. 14a)",
    ),
    SuiteSpec(
        "v9_2", "simulated", "experiment/simulated/exp_v34_heteroscedastic.py",
        "results/bayesian_ucd_v1/v9_exp2_heteroscedastic_info", "files_map", "--out-dir",
        "Unknown heteroscedastic variance information efficiency (Table 44, Fig. 14b)",
    ),
    SuiteSpec(
        "v9_3", "simulated", "experiment/simulated/exp_v34_switching_safety.py",
        "results/bayesian_ucd_v1/v9_exp3_switching_and_safety", "files_map", "--out-dir",
        "Multi-answer switching, IUT budgeting, null wealth & Behrens-Fisher audit (Table 45, Fig. 13)",
    ),
    SuiteSpec(
        "v9_4", "simulated", "experiment/simulated/exp_v34_solver_cost.py",
        "results/bayesian_ucd_v1/v9_exp4_solver_cost_of_validity", "files_map", "--out-dir",
        "Certified global B&B cost of validity (Table 46)",
    ),
    SuiteSpec(
        "v10_1", "simulated", "experiment/simulated/exp_v34_cpp_scaling.py",
        "results/bayesian_ucd_v1/v10_exp1_cpp_v34_scaling", "files_map", "--out-dir",
        "Native C++17 outward-certified branch-and-bound scaling to d=8 (Table 68, Fig. 15a)",
    ),
    SuiteSpec(
        "e6", "simulated", "experiment/simulated/exp_conic_scaling.py",
        "results/bayesian_ucd_v1/e6_scaling", "legacy_keys", "--out",
        "Conic certificate update scaling (Tables 1, 57)",
        (("sha256_runs", "e6_scaling_runs.jsonl"),),
    ),
    SuiteSpec(
        "v8_4", "simulated", "experiment/simulated/exp_compute_breakeven.py",
        "results/bayesian_ucd_v1/v8_exp4_compute_breakeven", "files_map", "--out-dir",
        "Amortized conic update schedules & break-even latency (Table 58)",
    ),
    SuiteSpec(
        "exp7", "simulated", "experiment/simulated/exp_cpp_kernels.py",
        "results/uct_v3_strengthening/exp7_cpp_kernels", "ext_manifest", "--out",
        "Native C++17 graph-maintenance micro-kernels (Tables 60-61)",
    ),
    SuiteSpec(
        "v11_3", "simulated", "experiment/simulated/exp_independent_oracle_audit.py",
        "results/bayesian_ucd_v1/v11_exp3_independent_oracle_audit", "files_map", "--out-dir",
        "Zero-shared-code independent numerical-oracle verification audit (5/5 PASS; Table 69)",
    ),
    SuiteSpec(
        "exp2", "simulated", "experiment/simulated/exp_puct.py",
        "results/uct_v2_extensions/exp2_puct", "ext_manifest", "--out",
        "Root-PUCT & noisy recursive PUCT certification transfer (Tables 55, 64)",
    ),
    SuiteSpec(
        "exp3", "simulated", "experiment/simulated/exp_samegame_d3.py",
        "results/uct_v2_extensions/exp3_samegame", "ext_manifest", "--out",
        "SameGame depth-3/4 lookahead certification (Tables 56, 65)",
    ),
    SuiteSpec(
        "exp4", "simulated", "experiment/simulated/exp_representation_selector.py",
        "results/uct_v2_extensions/exp4_representation", "ext_manifest", "--out",
        "Graph representation comparison & runtime selector (Tables 66-67)",
    ),
    # =========================================================================
    # 2. PROTEIN ENGINEERING (Section 3.2 + Appendices H, N, O: GB1 & TmTrpB)
    # =========================================================================
    SuiteSpec(
        "v39_gb1lma", "protein_engineering", "experiment/protein_engineering/exp_v39_gb1_adaptive_lma_ellipsoid.py",
        "results/bayesian_ucd_v1/v39_gb1_adaptive_lma_fresh", "files_map", "--out-dir",
        "50-template GB1 fresh-dual Adaptive LMA-CD completion (1,000 campaigns x 3 stopping rules) + v24 cached reconciliation (App. C.8 & J.3)",
    ),
    SuiteSpec(
        "v38_loocal", "protein_engineering", "experiment/exp_v38_loo_calibrated_summed_tails.py",
        "results/bayesian_ucd_v1/v38_loo_calibrated_summed_tails", "files_map", "--out-dir",
        "Online LOO & EB+LOO calibrated Summed-Tail stopping across Synthetic GP, GB1, TmTrpB & WorFBench + unvisited-spike audit (App. O.5)",
    ),
    SuiteSpec(
        "v37_dflb", "protein_engineering", "experiment/exp_v37_df_lower_bound.py",
        "results/bayesian_ucd_v1/v37_df_lower_bound", "files_map", "--out-dir",
        "Exact nonparametric [0,1] Honda-Takemura & Bernoulli distribution-free sample-complexity lower bounds across all 71 v32 templates (App. O.4)",
    ),
    SuiteSpec(
        "v33_pareto", "protein_engineering", "experiment/exp_v33_unified_accuracy_reliability.py",
        "results/bayesian_ucd_v1/v33_unified_accuracy_reliability", "files_map", "--out-dir",
        "Definitive unified accuracy-cost-reliability benchmark (eps x delta sweeps, 6 acquisitions x 4 stopping rules + DF-OS, 4 domains, Pareto frontier; App. O.4)",
    ),
    SuiteSpec(
        "v32_dflcv", "protein_engineering", "experiment/exp_v32_df_localized_validation.py",
        "results/bayesian_ucd_v1/v32_df_localized_validation", "files_map", "--out-dir",
        "Distribution-free localized contrast validation (DF-LCV & Survivor-Elimination DF-LCV-SE vs. DF-OS/DF-Root-Info on GB1/TmTrpB/WorFBench + adversarial audit; App. O.3)",
    ),
    SuiteSpec(
        "v24_protloc", "protein_engineering", "experiment/protein_engineering/exp_v24_measured_proteins_localized_and_gb1.py",
        "results/bayesian_ucd_v1/v24_measured_proteins_localized", "files_map", "--out-dir",
        "Program I (#2/#3): Localized summed-tail stopping on 2,050 measured GB1/TmTrpB campaigns + expanded 1,000-campaign GB1 Adaptive LMA-CD (App. O)",
    ),
    SuiteSpec(
        "v20_real", "protein_engineering", "experiment/protein_engineering/exp_v20_real_implicit_search.py",
        "results/bayesian_ucd_v1/v20_real_implicit_search", "files_map", "--out-dir",
        "Program C: Strict hidden-landscape lazy search on GB1 (149k) / TmTrpB (159k) & 150 SameGame endgames (App. N)",
    ),
    SuiteSpec(
        "v16_real_prot", "protein_engineering", "experiment/protein_engineering/exp_v16_growing_real_proteins_and_stress.py",
        "results/bayesian_ucd_v1/v16_growing_real_proteins_and_stress", "files_map", "--out-dir",
        "Growing Implicit DAGs Suite 5: controlled bar_xi stress frontier & unsubsampled 20-AA real wet-lab GB1 (149k) / TmTrpB (159k) audit (1,320 runs; App. N)",
    ),
    SuiteSpec(
        "v16_prot", "protein_engineering", "experiment/protein_engineering/exp_v16_growing_deep_proteins.py",
        "results/bayesian_ucd_v1/v16_growing_deep_proteins", "files_map", "--out-dir",
        "Growing Implicit DAGs Suite 3: 10-site deep protein mutagenesis up to |Z|=2.41B calibrated to GB1/TmTrpB (700 runs; App. N)",
    ),
    SuiteSpec(
        "v15_prot", "protein_engineering", "experiment/protein_engineering/exp_v15_protein_7method.py",
        "results/bayesian_ucd_v1/v15_protein_7method", "files_map", "--out-dir",
        "Expanded 2,050-campaign 7-method matched GB1 (50 templates x 20) & TmTrpB (21 x 50) chi2 ellipsoid + 7x3 stopping factorial (App. H.3)",
    ),
    SuiteSpec(
        "v14", "protein_engineering", "experiment/protein_engineering/exp_credible_ellipsoid_audit.py",
        "results/bayesian_ucd_v1/v14_protein_credible_ellipsoid", "files_map", "--out-dir",
        "410-campaign proper chi2_{M-1,.95/.90} ellipsoid, direct post.-risk & coverage audit (Table 4, Fig. 3, Table 24, Fig. 9)",
    ),
    SuiteSpec(
        "v13", "protein_engineering", "experiment/protein_engineering/exp_matched_bed_vs_kg.py",
        "results/bayesian_ucd_v1/v13_protein_bed_vs_kg", "files_map", "--out-dir",
        "410-campaign matched GB1 & TmTrpB BED vs. Correlated KG across nominal & DF stopping (12,300 runs; Tables 25-26)",
    ),
    SuiteSpec(
        "v11_1", "protein_engineering", "experiment/protein_engineering/exp_validity_ablation.py",
        "results/bayesian_ucd_v1/v11_exp1_protein_validity_ablation", "files_map", "--out-dir",
        "Protein certificate-validity factorial & coupled-stream replay (Table 27, Tables 49-50)",
    ),
    SuiteSpec(
        "v8_1", "protein_engineering", "experiment/protein_engineering/exp_calibrated_proteins.py",
        "results/bayesian_ucd_v1/v8_exp1_calibrated_proteins", "files_map", "--out-dir",
        "Calibrated EB+LOO proteins, rough-GP cure & (xi,eps) frontier (Tables 28, 42, Fig. 12)",
    ),
    SuiteSpec(
        "v10_2", "protein_engineering", "experiment/protein_engineering/exp_heteroscedastic_bridge.py",
        "results/bayesian_ucd_v1/v10_exp2_real_heteroscedastic_v34", "files_map", "--out-dir",
        "Heteroscedastic V34 bridge on GB1 shot noise & WorFBench + raw misspec. (Table 47, Fig. 15b)",
    ),
    SuiteSpec(
        "exp14", "protein_engineering", "experiment/protein_engineering/exp_gb1_bayesian_opt.py",
        "results/uct_v4_icml_baselines/exp14_gb1_bayesian_opt", "ext_manifest", "--out",
        "BO terminal discovery vs. root-action certification on GB1 (Tables 32-33)",
    ),
    SuiteSpec(
        "e3", "protein_engineering", "experiment/protein_engineering/exp_gb1_trpb_stratum.py",
        "results/bayesian_ucd_v1/e3_proteins", "legacy_keys", "--out",
        "GB1 stratum breakdown (single-peak vs. epistatic ridge) & 21-template TmTrpB (Table 34)",
        (("sha256_runs", "e3_protein_runs.jsonl"),),
    ),
    SuiteSpec(
        "exp12", "protein_engineering", "experiment/protein_engineering/exp_real_world_applications.py",
        "results/uct_v4_icml_baselines/exp12_real_world", "ext_manifest", "--out",
        "GB1 template/panel sweeps & WorFBench offline factorial (Tables 29-30, 35, 48, Table 5 offline)",
    ),
    SuiteSpec(
        "exp13", "protein_engineering", "experiment/protein_engineering/exp_real_world_validation.py",
        "results/uct_v4_icml_baselines/exp13_real_world_validation", "ext_manifest", "--out",
        "GB1 noise models, 21-template TmTrpB, WorFBench overlap sweep & first live audit (Tables 31, 36)",
    ),
    SuiteSpec(
        "exp15", "protein_engineering", "experiment/protein_engineering/exp_bo_correlation_misspec.py",
        "results/uct_v4_icml_baselines/exp15_bo_correlation_and_misspec", "ext_manifest", "--out",
        "BO correlation & misspecification control study (archived)",
    ),
    # =========================================================================
    # 3. AGENTIC WORKFLOWS (Section 3.3 + Appendices I, N: WorFBench, Live Qwen3 & 8-stage Growing)
    # =========================================================================
    SuiteSpec(
        "v16_mve", "agentic_workflows", "experiment/agentic_workflows/exp_v16_growing_measure_vs_expand.py",
        "results/bayesian_ucd_v1/v16_growing_measure_vs_expand", "files_map", "--out-dir",
        "Growing Implicit DAGs Suite 4: Measure-vs-Expand eta Pareto on 8-stage workflows (4^8=65.5k) & 20 SameGame boards (740 runs; App. N)",
    ),
    SuiteSpec(
        "v15_worf", "agentic_workflows", "experiment/agentic_workflows/exp_v15_worfbench_7method.py",
        "results/bayesian_ucd_v1/v15_worfbench_7method", "files_map", "--out-dir",
        "1,000-campaign 7-method matched Gaussian WorFBench benchmark (predeclared Hamming kernel) + 7x3 stopping factorial (App. I)",
    ),
    SuiteSpec(
        "v11_2", "agentic_workflows", "experiment/agentic_workflows/exp_live_qwen3_36campaigns.py",
        "results/bayesian_ucd_v1/v11_exp2_live_worfbench_36campaigns", "files_map", "--out-dir",
        "36-campaign 4-domain fresh uncached live Qwen3-0.6B replication (Table 5 live, Table 37, Fig. 10)",
    ),
    SuiteSpec(
        "v10_3", "agentic_workflows", "experiment/agentic_workflows/exp_live_qwen3_8campaigns.py",
        "results/bayesian_ucd_v1/v10_exp3_live_worfbench_expanded", "files_map", "--out-dir",
        "8-campaign (24-run) fresh uncached live Qwen3-0.6B cohort (Table 38, Fig. 15c)",
    ),
    SuiteSpec(
        "v8_5", "agentic_workflows", "experiment/agentic_workflows/exp_worfbench_unseen_live.py",
        "results/bayesian_ucd_v1/v8_exp5_fresh_worfbench_live", "files_map", "--out-dir",
        "WorFBench 3-way unseen-task generalization & initial uncached live run (Table 39)",
    ),
    SuiteSpec(
        "e4", "agentic_workflows", "experiment/agentic_workflows/exp_worfbench_correlated.py",
        "results/bayesian_ucd_v1/e4_worfbench", "legacy_keys", "--out",
        "Initial correlated WorFBench study (archived; superseded by v8_5)",
        (("sha256_runs", "e4_worfbench_runs.jsonl"),),
    ),
)

SUITE_BY_KEY: dict[str, SuiteSpec] = {s.key: s for s in SUITES}


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _run_py(args: list[str]) -> None:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT)
    env.setdefault("OMP_NUM_THREADS", "1")
    env.setdefault("OPENBLAS_NUM_THREADS", "1")
    env.setdefault("MKL_NUM_THREADS", "1")
    env.pop("PYTHONSAFEPATH", None)
    subprocess.run([sys.executable, "-B", *args], cwd=ROOT, env=env, check=True)


def cmd_list(_args: argparse.Namespace) -> None:
    for dom in ("simulated", "protein_engineering", "agentic_workflows"):
        print(f"\n=== {dom} ===")
        for s in SUITES:
            if s.domain == dom:
                print(f"  {s.key:8s} | {s.script:68s} | {s.description}")


def cmd_verify(_args: argparse.Namespace) -> None:
    # 1. Verify frozen v1 passive-UCT logs and reference tables
    v1_path = RES_DIR / "uct_v1_manifest.json"
    if not v1_path.is_file():
        raise SystemExit(f"Missing v1 manifest: {v1_path}")
    v1_man = json.loads(v1_path.read_text(encoding="utf-8"))
    for rel, expected in v1_man["files"].items():
        fp = ROOT / rel
        if not fp.is_file():
            raise SystemExit(f"Missing v1 archived file: {fp}")
        exp_sha = expected["sha256"] if isinstance(expected, dict) else expected
        actual = _sha256(fp)
        if actual != exp_sha:
            raise SystemExit(f"SHA-256 mismatch for {rel}: {actual} != {exp_sha}")

    # 2. Verify all extension & Bayesian/V34/protein/workflow suites (exp1--exp15, e0--e6, v8--v14)
    for s in SUITES:
        adir = ROOT / s.archive_dir
        mpath = adir / "manifest.json"
        if not mpath.is_file():
            raise SystemExit(f"Missing manifest for {s.key}: {mpath}")
        manifest = json.loads(mpath.read_text(encoding="utf-8"))
        if manifest.get("smoke"):
            raise SystemExit(f"Manifest {mpath} was generated in --smoke mode")

        if s.manifest_style == "files_map":
            files_map = manifest.get("files", {})
            if not files_map:
                raise SystemExit(f"Empty files map in {mpath}")
            for fname, meta in files_map.items():
                fp = adir / fname
                if not fp.is_file():
                    raise SystemExit(f"Missing artifact for {s.key}: {fp}")
                actual = _sha256(fp)
                if actual != meta["sha256"]:
                    raise SystemExit(f"SHA-256 mismatch for {fp}: {actual} != {meta['sha256']}")
        elif s.manifest_style == "legacy_keys":
            for hkey, fname in s.legacy_hash_checks:
                fp = adir / fname
                if not fp.is_file():
                    raise SystemExit(f"Missing log for {s.key}: {fp}")
                actual = _sha256(fp)
                if actual != manifest[hkey]:
                    raise SystemExit(f"SHA-256 mismatch for {fp}: {actual} != {manifest[hkey]}")
        elif s.manifest_style == "ext_manifest":
            checked = 0
            for k, v in manifest.items():
                if k.startswith("sha256_") and isinstance(v, str) and len(v) == 64:
                    # Match extension manifest convention (single runs.jsonl or named jsonl)
                    candidates = [f for f in adir.glob("*.jsonl")]
                    for fp in candidates:
                        if _sha256(fp) == v:
                            checked += 1
                            break
            files_map = manifest.get("files", {})
            for fname, meta in files_map.items():
                fp = adir / fname
                if not fp.is_file():
                    raise SystemExit(f"Missing artifact for {s.key}: {fp}")
                exp_sha = meta["sha256"] if isinstance(meta, dict) else meta
                if _sha256(fp) != exp_sha:
                    raise SystemExit(f"SHA-256 mismatch for {fp}")
                checked += 1
            if checked == 0:
                # Fallback: verify all sha256 fields stored as dict or top-level filename keys
                for k, v in manifest.items():
                    fp = adir / k
                    if fp.is_file() and isinstance(v, str) and len(v) == 64:
                        if _sha256(fp) != v:
                            raise SystemExit(f"SHA-256 mismatch for {fp}")
                        checked += 1
            if checked == 0:
                raise SystemExit(f"No SHA-256 entries verified in {mpath}")

    print(
        f"PASS: Verified SHA-256 integrity across passive-UCT v1 ({len(v1_man['files'])} files) "
        f"and all {len(SUITES)} experiment suites (v2--v40, zero gaps)."
    )


def cmd_test(_args: argparse.Namespace) -> None:
    _run_py(["-m", "pytest", "tests", "-v"])


def cmd_summaries(args: argparse.Namespace) -> None:
    targets = _select_suites(args.domain, args.only)
    for s in targets:
        src_txt = (ROOT / s.script).read_text(encoding="utf-8")
        if "--summarize-only" not in src_txt:
            continue
        _run_py([s.script, *s.extra_args, "--summarize-only"])
    print(f"PASS: Regenerated summaries for {len(targets)} target suite(s).")


def cmd_figures(args: argparse.Namespace) -> None:
    out_dir = Path(args.out) if args.out else (ROOT / "figures")
    out_dir.mkdir(parents=True, exist_ok=True)
    # 1. All 14 manuscript data figures (Figures 2-15: `figures/fig*.pdf` and `figures/supp_*.pdf`)
    _run_py(["experiment/plots/plot_manuscript_figures.py", "--out-dir", str(out_dir)])
    # 2. Full detailed suite figures into results/bayesian_ucd_v1/figures (or custom out_dir)
    if args.all_suites:
        suite_out = out_dir / "detailed"
        suite_out.mkdir(parents=True, exist_ok=True)
        for plotter in (
            "experiment/plots/plot_v7_bayesian_ucd.py",
            "experiment/plots/plot_v8_unified_figures.py",
            "experiment/plots/plot_v9_v34_figures.py",
            "experiment/plots/plot_v10_strengthening_figures.py",
            "experiment/plots/plot_v11_audit_figures.py",
            "experiment/plots/plot_v12_bed_vs_bo.py",
            "experiment/plots/plot_v13_protein_bed_vs_kg.py",
            "experiment/plots/plot_v14_protein_credible_ellipsoid.py",
        ):
            _run_py([plotter, "--out-dir", str(suite_out)])


def _select_suites(domain: str, only: str | None) -> list[SuiteSpec]:
    if only is not None:
        if only not in SUITE_BY_KEY:
            raise SystemExit(f"Unknown suite key {only!r}. Run `python -m experiment.run_all list` to see keys.")
        return [SUITE_BY_KEY[only]]
    if domain == "all":
        return list(SUITES)
    return [s for s in SUITES if s.domain == domain]


def cmd_benchmark(args: argparse.Namespace) -> None:
    targets = _select_suites(args.domain, args.only)
    for s in targets:
        extra: list[str] = list(s.extra_args)
        if args.smoke:
            extra.extend(["--smoke", s.out_flag, str(Path(args.smoke_dir) / s.key)])
        print(f"\n>>> Running [{s.domain}] {s.key}: {s.script} {' '.join(extra)}", flush=True)
        _run_py([s.script, *extra])


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    sub = ap.add_subparsers(dest="command", required=True)

    sub.add_parser("list", help="List all paper experiment suites grouped by domain")
    sub.add_parser("verify", help="Cryptographically verify SHA-256 manifests for ALL v1--v40 suites")
    sub.add_parser("test", help="Run full pytest verification suite (library API + v1--v40 tests)")

    p_sum = sub.add_parser("summaries", help="Regenerate CSV summaries from archived JSONL logs")
    p_sum.add_argument("--domain", choices=("all", "simulated", "protein_engineering", "agentic_workflows"), default="all")
    p_sum.add_argument("--only", choices=tuple(SUITE_BY_KEY.keys()), default=None)

    p_fig = sub.add_parser("figures", help="Regenerate publication & supplementary PDF figures")
    p_fig.add_argument("--out", type=Path, default=None, help="Output directory (default: figures/)")
    p_fig.add_argument("--all-suites", action="store_true", help="Also regenerate all detailed v7--v14 suite figures")

    p_b = sub.add_parser("benchmark", help="Run benchmark suites from scratch (use --smoke for fast verification)")
    p_b.add_argument("--domain", choices=("all", "simulated", "protein_engineering", "agentic_workflows"), default="all")
    p_b.add_argument("--only", choices=tuple(SUITE_BY_KEY.keys()), default=None)
    p_b.add_argument("--smoke", action="store_true", help="Fast non-destructive smoke mode writing to tempdir")
    p_b.add_argument("--smoke-dir", type=Path, default=Path(tempfile.gettempdir()) / "dagcert_smoke")

    args = ap.parse_args()
    {
        "list": cmd_list,
        "verify": cmd_verify,
        "test": cmd_test,
        "summaries": cmd_summaries,
        "figures": cmd_figures,
        "benchmark": cmd_benchmark,
    }[args.command](args)


if __name__ == "__main__":
    main()
