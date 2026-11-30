# Reproducibility Guide & Complete Artifact Map

This document maps **every table (Tables 1–69) and every figure (Figures 1–14)** of **Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs** ([`manuscript/Joint_cert_manuscript.pdf`](manuscript/Joint_cert_manuscript.pdf)) to its executable script under `experiment/`, its SHA-256-verified archive under `results/`, and its reproduction command via `experiment/run_all.py`.

**Coverage status: 100% complete — zero missing experiments, logs, supplementary figures, or formalizations.**
All 76 extension/Bayesian/protein/workflow/growing/margin-aware/localized/MIN–MAX/completeness/symbolic/DF-LCV/Pareto/lower-bound/LOO-calibration/GB1-fresh-LMA/SameGame-ablation suites (`exp1`–`exp15`, `e0`–`e6`, `v8_1`–`v8_6`, `v9_1`–`v9_4`, `v10_1`–`v10_3`, `v11_1`–`v11_3`, `v12`, `v13`, `v14`, `v15_synth`, `v15_prot`, `v15_worf`, `v16_scale`, `v16_fs`, `v16_prot`, `v16_mve`, `v16_real_prot`, `v17_phasea`, `v17_phaseb`, `v17b_phasea`, `v17b_phaseb`, `v18_adapt`, `v19_jcost`, `v20_real`, `v21_mix`, `v22_rob`, `v23_loc`, `v24_protloc`, `v25_lip`, `v26_lp`, `v27_nuis`, `v28_minmax`, `v29_mixsep`, `v30_guard`, `v31_symex`, `v32_dflcv`, `v33_pareto`, `v34_icomp`, `v35_psep`, `v36_sinter`, `v37_dflb`, `v38_loocal`, `v39_gb1lma`, `v40_sgcert`), the frozen passive-UCT v1 archive (`results/uct_v1_manifest.json`), all supplementary vector PDFs (`figures/supp_*.pdf`), and the Lean 4 formalizations (`lean/` for the 62 core results) are included and verified in this repository. (Tables 2 and 6 are conceptual validity-regime summaries requiring no experimental archive.)

Appendix letters follow the compiled PDF: A–F (theory & methods), **G** (simulated experiments), **H** (protein engineering), **I** (agentic workflows), **J** (extended validation & unknown variance), **K** (algorithms), **L** (computational performance & independent oracle audit), **M** (Margin-Aware CD-Joint & Mixture Separation), **N** (Growing Implicit Search DAGs, Local Lipschitz & Discovery-Oracle LP), and **O** (Decision-Local Certification, Nuisance-Aware Inference & Adversarial MIN–MAX Search).

---

## 1. Environment, Library & Data Setup

```bash
python -m pip install -e ".[dev,audit,experiments]"   # Library + pytest + CVXPY/Clarabel oracle tests + plotting/data tools
# Optional for fresh uncached live Qwen3-0.6B runs (v8_5, v10_3, v11_2):
python -m pip install -e ".[all]"
```

- All source and data paths are repository-relative and resolved through the installed `dagcert` package.
- Compact benchmark archives (`dagcert/benchmarks/data/*.npz`, 1.7 MB) and the 20-board SameGame set (`dagcert/benchmarks/data/samegame/StandardTestset.txt`) are bundled in Git so offline verification, all 88 unit tests, and CPU suites run without network access.
- Every upstream dataset and model (FLIP GB1, Zenodo 15203754 TmTrpB, `zjunlp/WorfBench` gold trajectories, `Qwen/Qwen3-0.6B`, `Qwen/Qwen3-Embedding-0.6B`) can be checked, fetched, or rebuilt with `python scripts/fetch_data.py`.
- For multi-process CPU experiments, pin single-threaded BLAS (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1`); `experiment/run_all.py` sets these automatically.

### One-Command Integrity & Test Checks

```bash
python scripts/fetch_data.py --check     # Verify bundled datasets, HF cache, and C++17 compiler
python experiment/run_all.py verify      # SHA-256 check across passive-UCT v1 (31 files) + all 76 suites (v2--v40)
python experiment/run_all.py test        # Run all 147 pytest unit, parity, API & oracle tests
python experiment/run_all.py figures     # Regenerate all 32 manuscript data figures
```

---

## 2. Complete Domain-by-Domain Artifact Map

Re-run any suite with:

```bash
python experiment/run_all.py benchmark --only <key>            # full run
python experiment/run_all.py benchmark --only <key> --smoke    # fast non-destructive check (tempdir)
python experiment/run_all.py summaries --only <key>            # rebuild CSV summaries from archived JSONL
```

### Domain 1: Simulated Experiments (`experiment/simulated/`)

Covers Section 2.3, Section 3.1, Appendix G, Appendix J, and Appendix L.

| Key | Manuscript Evidence | Script (`experiment/simulated/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v40_sgcert` | **App. G.11** (Search-policy-independent matched-trajectory joint certification ablation on 450 SameGame endgames: 150 `v20` + 300 strictly disjoint confirmation boards; `PW-UCT`, `Best-First B&B`, `Growing CD-Joint` $\times$ `Marg.-Tree` / `Marg.-DAG` / `Joint-DAG`; 4,050 rows, 0/827,468 dominance violations, 1,033/1,033 BFS reachability checks, 0/4,050 FC, 0/4,050 unsound bounds, `supp_samegame_policy_indep_cert.pdf`) | `exp_v40_samegame_policy_indep_cert.py` | `bayesian_ucd_v1/v40_samegame_policy_indep_cert/` |
| `v36_structint` | **App. N.15** (Objective 5: matched-trajectory structural intersection growing-DAG certification vs. scalar summed tails, conic envelopes & exact MC + 3,000-cell probability tightness audit, `supp_intrinsic_contrast_and_prod_sep.pdf`; 5,900 rows, 0/2,500 conservative FC, 100.0% verified sound) | `exp_v36_structural_intersection.py` | `bayesian_ucd_v1/v36_structural_intersection/` |
| `v35_prodsep` | **App. M.11** (Objective 4: terminal-only zero-proxy unbounded mixture separation for unmodified production safeguarded `CD-Joint` on Family 1 & fixed-$\varepsilon=0.25$ Family 2 + Gaussian confidence-gated safeguard fix, `supp_intrinsic_contrast_and_prod_sep.pdf`; 6,240 runs, 0 FC) | `exp_v35_prod_mixture_separation.py` | `bayesian_ucd_v1/v35_prod_mixture_separation/` |
| `v34_intrinsic` | **App. N.14** (Objective 3: unified Program B + Program E intrinsic contrast-space complexity sweep $d\in\{8,32,128,512\}$, $r\in\{2,4,8\}$, $\kappa\in\{0,0.3,0.8\}$ + direct safeguard isolation under identical $\beta_t^{\mathrm{loc}}$, `supp_intrinsic_contrast_and_prod_sep.pdf`; 10,880 runs, 0 FC) | `exp_v34_intrinsic_contrast_space.py` | `bayesian_ucd_v1/v34_intrinsic_contrast_space/` |
| `v38_loocal` | **App. L.8** (Online LOO & EB+LOO calibrated `Summed Tails` + unvisited-outsider positive-spike guard across Synthetic GP, GB1 Dev/Conf at $\varepsilon\in\{0.015,0.010\}$, TmTrpB Dev/Conf & WorFBench + mechanistic false-certificate audit, `supp_df_lower_bound_and_loo_calib.pdf`; 13,904 paired rows) | `../exp_v38_loo_calibrated_summed_tails.py` | `bayesian_ucd_v1/v38_loo_calibrated_summed_tails/` |
| `v37_dflb` | **App. E.2 & L.7** (Exact nonparametric $[0,1]$ Honda–Takemura $\mathrm{KL}_{\inf}$ & Bernoulli distribution-free verification and multi-answer PAC lower bounds across all 71 unique real templates of `v32`, certified Kelley LP gap $\le 0.048\%$, `supp_df_lower_bound_and_loo_calib.pdf`) | `../exp_v37_df_lower_bound.py` | `bayesian_ucd_v1/v37_df_lower_bound/` |
| `v33_pareto` | **App. L.8** (Objective 2: unified accuracy–cost–reliability Pareto comparison across Synthetic GP, disjoint dev/conf GB1 & TmTrpB, and WorFBench; 6 acquisitions $\times$ 4 stopping rules, $(\varepsilon,\delta)$ sweeps, cached-vs.-fresh conic dual ablation & overlap diagnostics, `supp_unified_pareto_reliability.pdf`; 42,218 rows) | `../exp_v33_unified_accuracy_reliability.py` | `bayesian_ucd_v1/v33_unified_accuracy_reliability/` |
| `v32_dflcv` | **App. O.4** (Objective 1: Distribution-Free Localized Contrast Validation `DF-LCV-SE` vs. `DF-OS` & `DF-Root-Info` on GB1-Orig10, disjoint GB1-Conf20, TmTrpB-21, WorFBench + 2,700-run wrong-GP non-Gaussian calibration audit, `supp_df_localized_validation.pdf`; 9,500 runs, 0/6,800 real FC) | `../exp_v32_df_localized_validation.py` | `bayesian_ucd_v1/v32_df_localized_validation/` |
| `v31_symex` | **App. N.13** (Program E V9–V12 & `syn:v12-composition`: dual-certified fractional capacity exchange on resource-constrained commuting DAGs & joint $(\theta,b)$ residual-flow LP, `supp_completeness_and_symbolic_exchange.pdf`; 2,784 rows, 0 false certs, 100% dual verified) | `exp_v31_symbolic_constrained_exchange.py` | `bayesian_ucd_v1/v31_symbolic_constrained_exchange/` |
| `v30_guard` | **App. N.13** (Program B V10–V12: observable information-floor completeness guard curing V10/V11 live-locks + zero-overhead `v19` audit + 200 exact `Fraction` V12 checks, `supp_completeness_and_symbolic_exchange.pdf`; 4,240 runs, 0 false certs) | `exp_v30_completeness_safeguard_audit.py` | `bayesian_ucd_v1/v30_completeness_safeguard_audit/` |
| `v29_mixsep` | **App. M** (Program F V4/V5: proxy-enabled $O(1)$ vs. $\Theta(H\log(eH))$ separation, actual $g^\top m > \varepsilon/2$ safeguard discrepancy & terminal-only $\Omega(R^2)$ obstruction, `supp_nuisance_and_mixture_separation.pdf`; 6,600 runs, 0 false certs) | `exp_v29_mixture_separation_safeguard.py` | `bayesian_ucd_v1/v29_mixture_separation_safeguard/` |
| `v28_minmax` | **App. O.3** (Program IV / D: adversarial MIN–MAX winning–blocking cancellation, opposing-mixture dual, exact planar surd oracle & poly-time relaxation, `supp_minmax_certification.pdf`; 18,795 runs, 0 false certs) | `exp_v28_minmax_certification.py` | `bayesian_ucd_v1/v28_minmax_certification/` |
| `v27_nuis` | **App. O.2** (Program I E1: decision-local anytime frequentist inference under nuisance coupling & Schur-hybrid crossover, `supp_nuisance_and_mixture_separation.pdf`; 14,400 runs, 0 false certs) | `exp_v27_nuisance_local_frequentist.py` | `bayesian_ucd_v1/v27_nuisance_local_frequentist/` |
| `v26_lp` | **App. N** (Program II B3: exact finite-catalog occupation-flow LP discovery oracle gap across 18 regimes, `supp_lipschitz_and_discovery_oracle.pdf`; 36,000 episodes) | `exp_v26_exact_discovery_oracle.py` | `bayesian_ucd_v1/v26_exact_discovery_oracle/` |
| `v25_lip` | **App. N** (Program I E2/E3: local Lipschitz residual propagation vs. $\Omega(N)$ impossibility phase transition, `supp_lipschitz_and_discovery_oracle.pdf`; 5,920 runs, 0/4,440 sound FC) | `exp_v25_lipschitz_robust_growing.py` | `bayesian_ucd_v1/v25_lipschitz_robust_growing/` |
| `v23_loc` | **App. O.1** (Program I E6/E7 + Program III: $5\times 3$ matched-GP localized stopping factorial, Bayesian calibration audit & gap-to-$T_*^\varepsilon$ / Action-Local IUT, `supp_localized_stopping_and_proteins.pdf`; 15,600 rows) | `../exp_v23_localized_stopping_factorial.py` | `bayesian_ucd_v1/v23_localized_factorial/` |
| `v22_rob` | **App. N** (Program F: smooth misspecification $\bar\xi/\varepsilon\in[0,2]$ & adversarial hidden-spike robustness, `supp_joint_cost_and_robustness.pdf`; 1,050 runs) | `exp_v22_growing_robustness.py` | `bayesian_ucd_v1/v22_growing_robustness/` |
| `v21_mix` | **App. M** (Program E: 5-axis conic mixture-sparsity factorial & 1,108 Maurey bound audits, `supp_adaptive_and_mixtures.pdf`; 4,320 runs, 0 false certs) | `exp_v21_mixture_sparsity.py` | `bayesian_ucd_v1/v21_mixture_sparsity/` |
| `v19_jcost` | **App. N** (Program A: zero-peek `Joint-Cost CD-Joint` across $c_{\mathrm{exp}}/c_{\mathrm{meas}}\in[0.01,100]$, `supp_joint_cost_and_robustness.pdf`; 24,500 paired rows, 0 false certs) | `exp_v19_joint_cost_growing.py` | `bayesian_ucd_v1/v19_joint_cost_growing/` |
| `v18_adapt` | **App. M** (Program B: Dev $\gamma\times\tilde\kappa$ grid + frozen cross-domain Main evaluation, `supp_adaptive_and_mixtures.pdf`; 24,210 runs, 0 false certs) | `../exp_v18_adaptive_cd_joint.py` | `bayesian_ucd_v1/v18_adaptive_cd_joint/` |
| `v17b_phasea` | **App. M** (Linearized MA-CD-Joint Phase A disjoint dev validation; 1,010 paired runs, 0 false certs) | `../exp_v17b_lma_cd_joint.py --phase A` | `bayesian_ucd_v1/v17b_lma_cd_joint_phasea/` |
| `v17b_phaseb` | **App. M** (Linearized MA-CD-Joint Phase B full expanded evaluation + trajectories, `supp_margin_aware_cd_joint.pdf`; 5,050 paired runs, 0 false certs) | `../exp_v17b_lma_cd_joint.py --phase B` | `bayesian_ucd_v1/v17b_lma_cd_joint_phaseb/` |
| `v17_phasea` | **App. M** (Phase A disjoint dev validation across 5 benchmarks, 3,030 paired runs, 0 false certs) | `../exp_v17_margin_aware.py --phase A` | `bayesian_ucd_v1/v17_ma_cd_joint_phasea/` |
| `v17_phaseb` | **App. M** (Phase B full expanded 6-policy evaluation across 5 benchmarks + nested GB1 Orig. 10, mechanistic checkpoint trajectories, `supp_margin_aware_cd_joint.pdf`; 30,300 paired runs, 0 false certs) | `../exp_v17_margin_aware.py --phase B` | `bayesian_ucd_v1/v17_ma_cd_joint_phaseb/` |
| `v16_scale` | **App. N** (Suite 1A commuting DAG scaling to $|Z^*|=52.2\mathrm{M}$ & Suite 1B formal $O(D)$ vs. $\Omega(2^D)$ separation on $G_D$, `supp_growing_dag_benchmarks.pdf`; 1,220 runs, 0 false certs) | `exp_v16_growing_scaling.py` | `bayesian_ucd_v1/v16_growing_scaling/` |
| `v16_fs` | **App. N** (Suite 2 combinatorial feature selection vs. Best-Leaf up to $|Z^*|=3.80\mathrm{M}$; 480 runs, 0 false certs) | `exp_v16_growing_feature_selection.py` | `bayesian_ucd_v1/v16_growing_feature_selection/` |
| `v15_synth` | **App. G.1** (expanded 7-method Table 7, safeguard/single-witness ablation, 7-method stopping factorial, cross-domain Fig. `supp_7method_cross_domain.pdf`) — 1,000 paired runs/method + Parquet/CSV records & frozen generator/policy `config.json` | `exp_v15_synthetic_7method_and_ablations.py` | `bayesian_ucd_v1/v15_synthetic_7method/` |
| `v12` | **Table 3** (§3.1); **App. G.1, L.1; Fig. 3** — 15,280-run matched-model BED vs. Correlated KG, GP-OS, VOI, BO & $d=8$ anytime frequentist + latency crossover | `exp_bed_vs_bo.py` | `bayesian_ucd_v1/v12_bed_vs_bo/` |
| `exp1` | **Fig. 2d, Table 10, Fig. 4** (§3.1, App. G.2) — exact outside-support vs. marginal stopping across overlap | `exp_overlap_exact_regret.py` | `uct_v2_extensions/exp1_exact_regret/` |
| `e0` | **Fig. 2e, Table 11** (§3.1, App. G.3) — off-witness low-valued proxy benchmark & conic audit | `exp_proxy_and_toy.py` | `bayesian_ucd_v1/e0_and_toy/` |
| `e1` | **Table 12** (App. G.3) — $4\times 4$ overlap $\times$ correlation phase diagram | `exp_phase_diagram.py` | `bayesian_ucd_v1/e1_phase_diagram/` |
| `e2` | Supports App. A.4 — feature-hull dominance, proxy & multi-answer geometry | `exp_geometry_and_hull.py` | `bayesian_ucd_v1/e2_geometry_and_proxy/` |
| `v8_3` | **Tables 13, 15; Fig. 5** (§3.1, App. G.3) — proxy alignment $\times$ cost sweep & deconfounded overlap $\times$ correlation $\times$ mismatch factorial | `exp_factorial_and_proxy_sweep.py` | `bayesian_ucd_v1/v8_exp3_factorial_phase/` |
| `exp5` | **Table 16** (App. G.4) — Hoeffding vs. Empirical Bernstein confidence boxes | `exp_emp_bernstein.py` | `uct_v3_strengthening/exp5_emp_bernstein/` |
| `exp6` | **Table 17** (App. G.4) — active witness allocation Exact-Regret-DAG-LUCB | `exp_dag_lucb.py` | `uct_v3_strengthening/exp6_dag_lucb/` |
| `exp8` | **Table 18, Fig. 6** (App. G.4) — structured pure-exploration baselines ($2\times 2$ sampler $\times$ certificate) | `exp_external_baselines.py` | `uct_v4_icml_baselines/exp8_external_baselines/` |
| `exp10` | **Table 19, Fig. 7** (App. G.4) — inside-witness selection ablation | `exp_inside_witness.py` | `uct_v4_icml_baselines/exp10_inside_witness/` |
| `exp11` | **Tables 20, 21** (App. G.4) — `DualWitnessCovers` hybrid & tied-star non-containment family | `exp_hybrid_and_os.py` | `uct_v4_icml_baselines/exp11_hybrid_and_os/` |
| `v8_6` | **Table 22** (App. G.5) — hard-regime adaptive SameGame, Tied-Star, Decoy-16, Hetero-256 | `exp_adaptive_samegame.py` | `bayesian_ucd_v1/v8_exp6_adaptive_samegame/` |
| `exp9` | **Table 23** (App. G.5) — containment-stratified mid-game SameGame & routing DAGs | `exp_samegame_midgame.py` | `uct_v4_icml_baselines/exp9_samegame_midgame/` |
| `v8_2` | **Table 40, Fig. 10** (App. J.1) — decision-aware information tracking ($T_*^\varepsilon$) vs. CD-Joint | `exp_info_tracking.py` | `bayesian_ucd_v1/v8_exp2_info_tracking/` |
| `e5` | **Table 41** (App. J.2) — controlled calibration & misspecification grid | `exp_calibration_grid.py` | `bayesian_ucd_v1/e5_calibration/` |
| `v9_1` | **Table 43, Figs. 12c & 13a** (App. J.3) — unknown-variance V34 sparse refresh + action-local vs. V33 dense | `exp_v34_vs_v33_dag.py` | `bayesian_ucd_v1/v9_exp1_v34_vs_v33_dag/` |
| `v9_2` | **Table 44, Fig. 13b** (App. J.3) — unknown heteroscedastic variance information efficiency & stress | `exp_v34_heteroscedastic.py` | `bayesian_ucd_v1/v9_exp2_heteroscedastic_info/` |
| `v9_3` | **Table 45, Figs. 12a–b** (App. J.3) — multi-answer switching, IUT budgeting, null wealth & Behrens–Fisher audit | `exp_v34_switching_safety.py` | `bayesian_ucd_v1/v9_exp3_switching_and_safety/` |
| `v9_4` | **Table 46** (App. J.3) — certified global branch-and-bound cost of validity | `exp_v34_solver_cost.py` | `bayesian_ucd_v1/v9_exp4_solver_cost_of_validity/` |
| `e6` | **Tables 1, 57** (§2.3, App. L.1) — conic certificate update scaling up to $M=4{,}096$ | `exp_conic_scaling.py` | `bayesian_ucd_v1/e6_scaling/` |
| `v8_4` | **Table 58** (App. L.1) — amortized conic update schedules & evaluation-latency break-even | `exp_compute_breakeven.py` | `bayesian_ucd_v1/v8_exp4_compute_breakeven/` |
| `exp7` | **Tables 60, 61** (App. L.2) — native C++17 graph-maintenance micro-kernels | `exp_cpp_kernels.py` | `uct_v3_strengthening/exp7_cpp_kernels/` |
| `exp2` | **Tables 55, 64** (App. J.5, L.4) — Root-PUCT & noisy recursive PUCT certification transfer | `exp_puct.py` | `uct_v2_extensions/exp2_puct/` |
| `exp3` | **Tables 56, 65** (App. J.5, L.4) — SameGame depth-3/4 lookahead certification | `exp_samegame_d3.py` | `uct_v2_extensions/exp3_samegame/` |
| `exp4` | **Tables 66, 67** (App. L.4) — graph representation comparison & runtime selector | `exp_representation_selector.py` | `uct_v2_extensions/exp4_representation/` |
| `v10_1` | **Table 68, Fig. 14a** (App. L.5) — native C++17 outward-certified branch-and-bound scaling to $d=8$ | `exp_v34_cpp_scaling.py` | `bayesian_ucd_v1/v10_exp1_cpp_v34_scaling/` |
| `v11_3` | **Table 69** (App. L.6) — zero-shared-code independent numerical-oracle verification audit ($5/5$ pass) | `exp_independent_oracle_audit.py` | `bayesian_ucd_v1/v11_exp3_independent_oracle_audit/` |
| `passive_uct/` | **Tables 51–54, 62–63** (App. J.5, L.3) — frozen passive TA-UCT coupled certification, gap intervention, frontier timing & peak memory (1,920 runs; 3,826,797 boundaries) | `passive_uct/{uct_backup_*,uct_frontier_*,audit_uct_backup,report_*}.py` | `uct_backup_v1/`, `uct_frontier_v1/`, `reference/tables/`, `uct_v1_manifest.json` |

---

### Domain 2: Protein Engineering (`experiment/protein_engineering/`)

Covers Section 3.2, Appendix H, and Appendix J.2/J.4 on measured four-site GB1 (Wu et al. 2016) and TmTrpB (Johnston et al. 2024) combinatorial landscapes.

| Key | Manuscript Evidence | Script (`experiment/protein_engineering/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v39_gb1lma` | **App. C.8 & J.3** (Complete 50-template GB1 fresh-dual `Adaptive LMA-CD` benchmark across Full Ellipsoid, Summed Tails & Direct Posterior Risk + `v24` cached-dual reconciliation & complete 8-method $F_{\mathrm{cert}}(b)$ curves across all 4 domains, `supp_gb1_adaptive_lma_and_8method_curves.pdf`; 1,000 paired campaigns / 3,000 rows, 0/1,000 ellipsoid FC) | `exp_v39_gb1_adaptive_lma_ellipsoid.py` | `bayesian_ucd_v1/v39_gb1_adaptive_lma_fresh/` |
| `v24_protloc` | **App. O.1** (Program I \#2 & \#3: localized stopping & tail-coupled LMA-CD on measured GB1-50 & TmTrpB-21 + expanded GB1 `Adaptive LMA-CD`, `supp_localized_stopping_and_proteins.pdf`; 34,850 rows, 100% parity audit vs. `v15`) | `exp_v24_measured_proteins_localized_and_gb1.py` | `bayesian_ucd_v1/v24_measured_proteins_localized/` |
| `v20_real` | **App. N** (Program C: strict hidden-landscape lazy search on GB1 149k / TmTrpB 159k & 150 model-free $d=0$ SameGame endgames, `supp_real_implicit_search.pdf`; 2,130 rows) | `exp_v20_real_implicit_search.py` | `bayesian_ucd_v1/v20_real_implicit_search/` |
| `v16_real_prot` | **App. N** (Suite 5: controlled $\bar\xi$ stress frontier on 2.30M proteins & unsubsampled 20-AA real GB1/TmTrpB audit, `supp_growing_real_and_stress.pdf`; 1,320 runs) | `exp_v16_growing_real_proteins_and_stress.py` | `bayesian_ucd_v1/v16_growing_real_proteins_and_stress/` |
| `v16_prot` | **App. N** (Suite 3: 10-site deep protein mutagenesis calibrated to measured GB1/TmTrpB epistatic spectra, scaling to $|Z^*|=2.41\times 10^9$, `supp_growing_dag_benchmarks.pdf`; 700 runs, 0 false certs) | `exp_v16_growing_deep_proteins.py` | `bayesian_ucd_v1/v16_growing_deep_proteins/` |
| `v15_prot` | **App. H.3** (complete 7-method Condition B table, 7×3 stopping factorial, `supp_7method_cross_domain.pdf`) — 2,050 paired campaigns/method (50 predeclared GB1 templates $\times 20$; all 21 TmTrpB templates $\times 50$) with paired & hierarchical bootstrap CIs, Parquet/CSV records | `exp_v15_protein_7method.py` | `bayesian_ucd_v1/v15_protein_7method/` |
| `v14` | **Fig. 2f–h, Table 4** (§3.2); **App. H.3** — 410-campaign proper $\sqrt{\chi^2_{M-1,.95/.90}}$ joint credible ellipsoid, valid anytime direct posterior-risk MC & simultaneous contrast coverage audit | `exp_credible_ellipsoid_audit.py` | `bayesian_ucd_v1/v14_protein_credible_ellipsoid/` |
| `v13` | **Table 4 (DF rows), Fig. 2h** (§3.2); **Tables 25, 26** (App. H.2, H.4) — 12,300-run matched GB1 & TmTrpB acquisition comparison (CD-Joint, Correlated KG, GP-OS, GP-Root-Info, GP-UCB) under nominal & DF stopping | `exp_matched_bed_vs_kg.py` | `bayesian_ucd_v1/v13_protein_bed_vs_kg/` |
| `v11_1` | **Table 27** (§3.2, App. H.5); **Tables 49, 50** (App. J.4) — protein certificate-validity factorial & coupled-stream replay ($91.5\%$ / $82.9\%$ terminal vs. $100\%$ root-regret coverage) | `exp_validity_ablation.py` | `bayesian_ucd_v1/v11_exp1_protein_validity_ablation/` |
| `v8_1` | **Table 28** (App. H.5); **Table 42, Fig. 11** (App. J.2) — calibrated EB+LOO proteins, rough-GP cure & $(\xi,\varepsilon)$ bounded-residual frontier | `exp_calibrated_proteins.py` | `bayesian_ucd_v1/v8_exp1_calibrated_proteins/` |
| `v10_2` | **Table 47, Fig. 14b** (App. J.4) — heteroscedastic V34 bridge on GB1 shot noise & WorFBench + raw misspecification stress | `exp_heteroscedastic_bridge.py` | `bayesian_ucd_v1/v10_exp2_real_heteroscedastic_v34/` |
| `exp12` | **Tables 29, 30, 48** (App. H.6, J.4) — GB1 template & panel sweeps (+ WorFBench offline factorial) | `exp_real_world_applications.py` | `uct_v4_icml_baselines/exp12_real_world/` |
| `exp13` | **Table 31** (App. H.6) — GB1 noise-model ablation & 21-template TmTrpB (+ WorFBench overlap) | `exp_real_world_validation.py` | `uct_v4_icml_baselines/exp13_real_world_validation/` |
| `exp14` | **Tables 32, 33** (App. H.6) — BO terminal discovery vs. root-action certification on GB1 | `exp_gb1_bayesian_opt.py` | `uct_v4_icml_baselines/exp14_gb1_bayesian_opt/` |
| `e3` | **Table 34** (App. H.6) — GB1 stratum breakdown (single-peak vs. epistatic ridge) & 21-template TmTrpB | `exp_gb1_trpb_stratum.py` | `bayesian_ucd_v1/e3_proteins/` |
| `exp15` | Archived BO correlation & misspecification control study | `exp_bo_correlation_misspec.py` | `uct_v4_icml_baselines/exp15_bo_correlation_and_misspec/` |

Dataset builders: `experiment/protein_engineering/build_gb1_dataset.py`, `build_trpb_dataset.py` (invoked by `scripts/fetch_data.py --proteins`).

---

### Domain 3: Agentic Workflows (`experiment/agentic_workflows/`)

Covers Section 3.3 and Appendix I on WorFBench ($3^4=81$ workflows) and fresh uncached `Qwen/Qwen3-0.6B` execution.

| Key | Manuscript Evidence | Script (`experiment/agentic_workflows/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v16_mve` | **App. N** (Suite 4: Measure-vs-Expand $\eta$-Pareto sweep on 8-stage workflows $3^8$/$4^8$ + 20 real SameGame endgame boards, `supp_growing_dag_benchmarks.pdf`; 740 runs, 0 false certs) | `exp_v16_growing_measure_vs_expand.py` | `bayesian_ucd_v1/v16_growing_measure_vs_expand/` |
| `v15_worf` | **App. I** (1,000-campaign 7-method matched Gaussian WorFBench table, 7×3 stopping factorial, verified uniform-with-replacement `SplitMix64` sampling audit, `supp_7method_cross_domain.pdf`) — predeclared leak-free Hamming kernel, Parquet/CSV records | `exp_v15_worfbench_7method.py` | `bayesian_ucd_v1/v15_worfbench_7method/` |
| `v11_2` | **Table 5 (live rows)** (§3.3); **App. I** — 36-campaign, 4-domain fresh uncached live Qwen3-0.6B replication ($0/36$ DF vs. $36/36$ EB+LOO in 24 evals / 14,291 tokens) | `exp_live_qwen3_36campaigns.py` | `bayesian_ucd_v1/v11_exp2_live_worfbench_36campaigns/` |
| `v10_3` | **Table 38, Fig. 14c** (App. I) — 8-campaign (24-run) fresh uncached live Qwen3-0.6B cohort | `exp_live_qwen3_8campaigns.py` | `bayesian_ucd_v1/v10_exp3_live_worfbench_expanded/` |
| `v8_5` | **Table 39** (App. I) — WorFBench 3-way unseen-task generalization & initial uncached live audit | `exp_worfbench_unseen_live.py` | `bayesian_ucd_v1/v8_exp5_fresh_worfbench_live/` |
| `exp12` / `exp13` | **Table 5 (offline rows)** (§3.3); **Tables 35, 36** (App. I) — WorFBench offline factorial ($1{,}937$ evals / $0.95\text{ M}$ tokens) & overlap sweep | `exp_worfbench_offline_and_overlap.py` (wrapper around `exp12`/`exp13`) | `uct_v4_icml_baselines/exp12_real_world/`, `exp13_real_world_validation/` |
| `e4` | Archived initial correlated WorFBench study (superseded by `v8_5`) | `exp_worfbench_correlated.py` | `bayesian_ucd_v1/e4_worfbench/` |

Dataset builders: `experiment/agentic_workflows/build_worfbench_llm_matrix.py`, `build_worfbench_test_and_live.py` (invoked by `scripts/fetch_data.py --rebuild-worfbench`).

---

## 3. Manuscript Figures Map (`figures/` & `experiment/plots/`)

Figures 2–14 are vector PDFs generated at their printed size, in one shared style (`experiment/plots/paper_style.py`), by `python experiment/run_all.py figures`. Figure 1 in the paper is the authors' own illustration (`fig1_concept_overview.png` is the README banner); Figures 2–14 are drawn directly from the SHA-256-verified archives by `python experiment/run_all.py figures` (`experiment/plots/plot_manuscript_figures.py`):

| Manuscript Figure | File in `figures/` | Backing Suites |
|---|---|---|
| **Fig. 1** (Concept overview) | `fig1_concept_overview.png` (README banner; the paper uses its own Figure 1) | Schematic (worked example of the introduction) |
| **Fig. 2** (a–c: task schematics; d–e: overlap & proxy mechanisms; f–h: protein stopping regimes) | `fig2_main_results.pdf` | `exp1`, `e0`, `v14`, `v13` |
| **Fig. 3** (App. G.1) | `fig3_acquisition_and_latency.pdf` | `v12` |
| **Fig. 4** (App. G.2) | `fig4_overlap_mechanism.pdf` | `exp1`, `exp8` |
| **Fig. 5** (App. G.3) | `fig5_correlation_factorial.pdf` | `v8_3` |
| **Fig. 6** (App. G.4) | `fig6_overlap_crossover.pdf` | `exp8` |
| **Fig. 7** (App. G.4) | `fig7_inside_witness.pdf` | `exp11` |
| **Fig. 8** (App. H.3) | `supp_protein_credibility_audit.pdf` | `v14` |
| **Fig. 9** (App. I) | `supp_live_workflow_validation.pdf` | `v11_2` |
| **Fig. 10** (App. J.1) | `supp_information_tracking.pdf` | `v8_2` |
| **Fig. 11** (App. J.2) | `supp_protein_calibration_robustness.pdf` | `v8_1` |
| **Fig. 12** (App. J.3) | `supp_eprocess_safety_and_compute.pdf` | `v9_3`, `v9_1` |
| **Fig. 13** (App. J.3) | `supp_sparse_variance_tracking.pdf` | `v9_1`, `v9_2` |
| **Fig. 14** (App. L.5) | `supp_native_solver_and_workflows.pdf` | `v10_1`, `v10_2`, `v10_3` |
| **Fig. 15** (App. H.3) | `supp_7method_cross_domain.pdf` | `v15_synth`, `v15_prot`, `v15_worf` |
| **Fig. 16** (App. M) | `supp_margin_aware_cd_joint.pdf` | `v17_phaseb`, `v17b_phaseb` |
| **Fig. 17** (App. M) | `supp_adaptive_and_mixtures.pdf` | `v18_adapt`, `v21_mix` |
| **Fig. 18** (App. N) | `supp_growing_dag_benchmarks.pdf` | `v16_scale`, `v16_prot`, `v16_mve` |
| **Fig. 19** (App. N) | `supp_growing_real_and_stress.pdf` | `v16_real_prot` |
| **Fig. 20** (App. N) | `supp_real_implicit_search.pdf` | `v20_real` |
| **Fig. 21** (App. N) | `supp_joint_cost_and_robustness.pdf` | `v19_jcost`, `v22_rob` |
| **Fig. 22** (App. N) | `supp_lipschitz_and_discovery_oracle.pdf` | `v25_lip`, `v26_lp` |
| **Fig. 23** (App. O.1) | `supp_localized_stopping_and_proteins.pdf` | `v23_loc`, `v24_protloc` |
| **Fig. 24** (App. O.2 & M) | `supp_nuisance_and_mixture_separation.pdf` | `v27_nuis`, `v29_mixsep` |
| **Fig. 25** (App. O.3) | `supp_minmax_certification.pdf` | `v28_minmax` |
| **Fig. 26** (App. N.13) | `supp_completeness_and_symbolic_exchange.pdf` | `v30_guard`, `v31_symex` |
| **Fig. 27** (App. N.14–N.15, M.11) | `supp_intrinsic_contrast_and_prod_sep.pdf` | `v34_intrinsic`, `v35_prodsep`, `v36_structint` |
| **Fig. 28** (App. O.4) | `supp_df_localized_validation.pdf` | `v32_dflcv` |
| **Fig. 29** (App. L.8) | `supp_unified_pareto_reliability.pdf` | `v33_pareto` |
| **Fig. 30** (App. E.2, L.7–L.8) | `supp_df_lower_bound_and_loo_calib.pdf` | `v37_dflb`, `v38_loocal` |
| **Fig. 31** (App. C.8, J.3) | `supp_gb1_adaptive_lma_and_8method_curves.pdf` | `v15_synth`, `v15_prot`, `v15_worf`, `v18_adapt`, `v24_protloc`, `v39_gb1lma` |
| **Fig. 32** (App. G.11) | `supp_samegame_policy_indep_cert.pdf` | `v40_sgcert` |

Pass `--all-suites` to `python experiment/run_all.py figures --all-suites` to also generate every detailed per-suite diagnostic figure into `figures/detailed/`.

---

## 4. Verification Contracts

1. **Cryptographic integrity (`python experiment/run_all.py verify`).** Verifies SHA-256 digests of all 31 files in the frozen passive-UCT v1 archive (`results/uct_v1_manifest.json`) and every `manifest.json` across all 76 suites (`exp1`–`exp15`, `e0`–`e6`, `v8`–`v40`), asserting that no archived manifest was produced in `--smoke` mode.
2. **Automated unit, parity, API & oracle tests (`python experiment/run_all.py test`).** Executes all 147 tests across `tests/test_*.py`, covering the public `dagcert` API, bit-exact C++17 vs. Python parity (correlated KG, margin-aware Gauss–Hermite lookahead, certified B&B, graph-maintenance kernels, SameGame DP), exact minimax & growing split-envelope duality against CVXPY/Clarabel, homogeneous-QP summed-tail optimality, exact finite-catalog discovery LP, exact planar MIN–MAX rational surd oracle, observable information-floor completeness & exact `Fraction` V12 checkpoint, E V9 joint $(\theta,b)$ residual-flow LP, E V11/V12 dual-certified fractional capacity exchange, distribution-free localized contrast validation (`DF-LCV-SE`) & outward-safe Bernoulli-MGF duals, exact nonparametric $[0,1]$ Honda–Takemura $\mathrm{KL}_{\inf}$ & Kelley LP distribution-free lower bounds (`v37`), online LOO & EB+LOO spike-guarded `Summed Tails` (`v38`), expanded 50-template GB1 fresh-dual `Adaptive LMA-CD` & paired/hierarchical ratio helpers (`v39`), search-policy-independent matched-trajectory SameGame pathwise dominance, BFS reachability & exact small-board enumeration (`v40`), revealed contrast-space monotonicity & $d$-invariance, terminal-only production mixture separation, verified outward-safe MVN orthant bounds & matched growing-DAG certificate monotonicity, Behrens–Fisher bimodal soundness, and disjoint WorFBench task splits.
3. **Non-destructive execution.** `verify`, `test`, `list`, and `benchmark --smoke` never modify `results/`. Individual scripts under `experiment/` also accept `--out-dir <path>` (or `--out <path>`), `--smoke`, `--summarize-only`, and `--workers <N>`.
4. **Deterministic trajectories vs. host-dependent timing.** All random seeds, paired noise tapes, query counts, certification decisions, and SHA-256 manifests are deterministic. Wall-clock latency and peak Python memory depend on host CPU and compiler flags.
