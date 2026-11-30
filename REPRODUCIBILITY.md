# Reproducibility Guide & Complete Artifact Map

This document maps **every figure (Graphical Abstract + Figures 1–33)** and **every experimental suite (passive-UCT `v1` + 76 suites `v2`–`v40`)** of **Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs** ([`manuscript/dag_cert_manuscript.pdf`](manuscript/dag_cert_manuscript.pdf), 257 pages, 108 tables, Appendices A–S) to its executable script under `experiment/`, its SHA-256-verified archive under `results/`, and its reproduction command via `experiment/run_all.py`.

**Coverage status: 100% complete — zero missing experiments, logs, figures, or verification manifests.**

---

## 1. Manuscript Appendix Map (257-Page Finalized ICLR 2027 Layout)

| Section / Appendix | Title | Pages |
|---|---|---:|
| **Main Paper** | Introduction (§1), Framework (§2), Experiments (§3), Outlook (§4), Statements & References | 1–21 |
| *Part I* — **App. A** | Mathematical Foundations of Joint Root Certification | 22–25 |
| *Part I* — **App. B** | Decision-Directed Experimental Design | 26–38 |
| *Part I* — **App. C** | Mixture Witnesses and Acquisition Complexity | 39–46 |
| *Part I* — **App. D** | Decision-Directed Discovery in Growing Search Graphs | 47–59 |
| *Part I* — **App. E** | Decision-Local Statistical Certification | 60–69 |
| *Part I* — **App. F** | Instance-Dependent Certification Complexity | 70–95 |
| *Part II* — **App. G** | Experimental Protocols and Evaluation Methodology | 96–97 |
| *Part II* — **App. H** | Controlled Experiments on Decision Geometry and Acquisition (`v12`, `v15_synth`, `v17`, `v17b`, `v18`, `v21`, `v27`, `v29`, `v35`, `v39`, `exp1`, `e0`–`e2`, `v8_3`, `exp5`–`exp11`, `v8_6`) | 98–122 |
| *Part II* — **App. I** | Interactions Between Acquisition and Stopping (`v23`, `v24`, `v33`) | 123–129 |
| *Part II* — **App. J** | Certification on Measured Protein Fitness Landscapes (`v13`, `v14`, `v15_prot`, `v11_1`, `v8_1`, `e3`, `exp12`–`exp15`) | 130–141 |
| *Part II* — **App. K** | Agentic Workflow Optimization (`v15_worf`, `v11_2`, `v10_3`, `v8_5`, `e4`) | 142–146 |
| *Part II* — **App. L** | Reliable Certification Under Model Misspecification (`e5`, `v8_1`, `v10_2`, `v32`, `v37`, `v38`) | 147–154 |
| *Part II* — **App. M** | Decision-Directed Discovery in Large Search Spaces (`v16`, `v19`, `v20`, `v22`, `v25`, `v26`, `v30`, `v31`, `v34`, `v36`, `v40`) | 155–174 |
| *Part III* — **App. N** | Information-Theoretic Limits and Optimal Allocation (`v8_2`, `v9_1`–`v9_4`) | 175–203 |
| *Part III* — **App. O** | Certification Along Prescribed Search Trajectories (`passive_uct`, `exp2`, `exp3`) | 204–221 |
| *Part III* — **App. P** | Structural and Intrinsic-Information Certificates | 222–240 |
| *Part III* — **App. Q** | Extensions and Scope Boundaries (`v28`) | 241–244 |
| *Part IV* — **App. R** | Computational Algorithms and Numerical Certification | 245–249 |
| *Part IV* — **App. S** | Computational Performance and Independent Verification (`e6`, `v8_4`, `exp7`, `exp4`, `v10_1`, `v11_3`) | 250–257 |

---

## 2. Environment Setup & One-Command Checks

```bash
python -m pip install -e ".[dev,audit,experiments]"   # Library + pytest + CVXPY/Clarabel oracle tests + plotting/data tools
# Optional for fresh uncached live Qwen3-0.6B runs (v8_5, v10_3, v11_2):
python -m pip install -e ".[all]"
```

- Compact benchmark archives (`dagcert/benchmarks/data/*.npz`) and the 20-board SameGame test set (`dagcert/benchmarks/data/samegame/StandardTestset.txt`) are bundled in Git so offline verification, all 147 tests, and CPU suites run without network access.
- Upstream datasets/models (FLIP GB1, Zenodo 15203754 TmTrpB, `zjunlp/WorfBench`, `Qwen/Qwen3-0.6B`) can be checked or fetched with `python scripts/fetch_data.py`.
- For multi-process CPU runs, `experiment/run_all.py` automatically pins single-threaded BLAS (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1`).

```bash
python scripts/fetch_data.py --check     # Verify bundled datasets, HF cache, and C++17 compiler
python experiment/run_all.py verify      # SHA-256 check across passive-UCT v1 (31 files) + all 76 suites (v2--v40)
python experiment/run_all.py test        # Run all 147 pytest unit, API, C++17 parity & oracle tests
python experiment/run_all.py figures     # Regenerate all 31 data-driven manuscript figures in figures/
```

---

## 3. Complete Figure-to-Archive Map (All 34 Manuscript Figures)

### Main-Paper Figures (3 vector-designed figures in `figures/`)

| Manuscript Figure | Page | File (`figures/`) | Exact Backing Suite(s) |
|---|---:|---|---|
| **Graphical Abstract** | 1 | `decision_vs_outcome_graphical_abstract.pdf` | Conceptual overview (Section 1) |
| **Fig. 1** | 4 | `fig1_joint_root_certification_framework.pdf` | Framework schematic (Section 2, worked example in `examples/quickstart_cd_joint.py`) |
| **Fig. 2** | 7 | `fig2_unified_results.pdf` | Panel-by-panel verified archives:<br>**(a)** Synthetic 8-method ellipsoid + DF (`v15_synth`, `v18_adapt`, `v32_dflcv`)<br>**(b)** GB1-50 & TmTrpB-21 8-method ellipsoid + DF (`v15_prot`, `v18_adapt`, `v39_gb1lma`, `v32_dflcv`)<br>**(c)** WorFBench 8-method ellipsoid + DF (`v15_worf`, `v18_adapt`, `v32_dflcv`)<br>**(d)** Structural overlap Bernoulli ratio (`exp1`)<br>**(e)** Terminal-only mixture separation & TmTrpB ablation (`v35_psep`, `v17_phaseb`)<br>**(f)** Decision-local summed tails vs. full ellipsoid (`v23_loc`)<br>**(g)** Exact `[0,1]` DF KL verification reference (`v37_dflb`, `v32_dflcv`)<br>**(h)** Expanding DAG shared-subtree separation (`v16_scale`)<br>**(i)** Policy-independent 450-board SameGame certification (`v40_sgcert`) |

### Supplementary Data Figures (All 31 regenerated by `python experiment/run_all.py figures`)

| Manuscript Figure | Page | File (`figures/`) | Backing Suite Key(s) |
|---|---:|---|---|
| **Fig. 3** (App. H) | 98 | `fig2_main_results.pdf` | `exp1`, `e0`, `v14`, `v13` |
| **Fig. 4** (App. H.1) | 99 | `fig4_overlap_mechanism.pdf` | `exp1`, `exp8` |
| **Fig. 5** (App. H.3) | 102 | `fig5_correlation_factorial.pdf` | `v8_3` |
| **Fig. 6** (App. H.4) | 104 | `fig6_overlap_crossover.pdf` | `exp8` |
| **Fig. 7** (App. H.4) | 105 | `fig7_inside_witness.pdf` | `exp10`, `exp11` |
| **Fig. 8** (App. H.5) | 109 | `fig3_acquisition_and_latency.pdf` | `v12` |
| **Fig. 9** (App. H.6) | 114 | `supp_margin_aware_cd_joint.pdf` | `v17_phaseb`, `v17b_phaseb` |
| **Fig. 10** (App. H.7) | 117 | `supp_gb1_adaptive_lma_and_8method_curves.pdf` | `v15_synth`, `v15_prot`, `v15_worf`, `v18_adapt`, `v24_protloc`, `v39_gb1lma` |
| **Fig. 11** (App. H.8) | 118 | `supp_adaptive_and_mixtures.pdf` | `v18_adapt`, `v21_mix` |
| **Fig. 12** (App. H.9–H.10) | 120 | `supp_nuisance_and_mixture_separation.pdf` | `v27_nuis`, `v29_mixsep` |
| **Fig. 13** (App. I.1) | 126 | `supp_localized_stopping_and_proteins.pdf` | `v23_loc`, `v24_protloc` |
| **Fig. 14** (App. I.2) | 128 | `supp_unified_pareto_reliability.pdf` | `v33_pareto` |
| **Fig. 15** (App. J.3) | 132 | `supp_protein_credibility_audit.pdf` | `v14` |
| **Fig. 16** (App. J.3) | 134 | `supp_7method_cross_domain.pdf` | `v15_synth`, `v15_prot`, `v15_worf` |
| **Fig. 17** (App. K.4) | 146 | `supp_live_workflow_validation.pdf` | `v11_2` |
| **Fig. 18** (App. L.1) | 149 | `supp_protein_calibration_robustness.pdf` | `v8_1` |
| **Fig. 19** (App. L.3) | 151 | `supp_df_localized_validation.pdf` | `v32_dflcv` |
| **Fig. 20** (App. L.4–L.5) | 154 | `supp_df_lower_bound_and_loo_calib.pdf` | `v37_dflb`, `v38_loocal` |
| **Fig. 21** (App. M.1) | 158 | `supp_growing_dag_benchmarks.pdf` | `v16_scale`, `v16_prot`, `v16_mve` |
| **Fig. 22** (App. M.1) | 159 | `supp_growing_real_and_stress.pdf` | `v16_real_prot` |
| **Fig. 23** (App. M.3) | 162 | `supp_real_implicit_search.pdf` | `v20_real` |
| **Fig. 24** (App. M.4) | 165 | `supp_samegame_policy_indep_cert.pdf` | `v40_sgcert` |
| **Fig. 25** (App. M.2, M.5) | 167 | `supp_joint_cost_and_robustness.pdf` | `v19_jcost`, `v22_rob` |
| **Fig. 26** (App. M.6–M.7) | 169 | `supp_lipschitz_and_discovery_oracle.pdf` | `v25_lip`, `v26_lp` |
| **Fig. 27** (App. M.8–M.9) | 171 | `supp_completeness_and_symbolic_exchange.pdf` | `v30_guard`, `v31_symex` |
| **Fig. 28** (App. H.11, M.10–M.11) | 174 | `supp_intrinsic_contrast_and_prod_sep.pdf` | `v34_icomp`, `v35_psep`, `v36_sinter` |
| **Fig. 29** (App. N.8) | 200 | `supp_information_tracking.pdf` | `v8_2` |
| **Fig. 30** (App. N.9) | 200 | `supp_eprocess_safety_and_compute.pdf` | `v9_3`, `v9_1` |
| **Fig. 31** (App. N.9) | 203 | `supp_sparse_variance_tracking.pdf` | `v9_1`, `v9_2` |
| **Fig. 32** (App. Q.2) | 244 | `supp_minmax_certification.pdf` | `v28_minmax` |
| **Fig. 33** (App. S.5, L.2, K.4) | 256 | `supp_native_solver_and_workflows.pdf` | `v10_1`, `v10_2`, `v10_3` |

---

## 4. Domain-by-Domain Suite Map (All 76 Suites + Passive-UCT `v1`)

Re-run any suite with:

```bash
python experiment/run_all.py benchmark --only <key>            # full run
python experiment/run_all.py benchmark --only <key> --smoke    # fast non-destructive check (OS tempdir)
python experiment/run_all.py summaries --only <key>            # rebuild summaries from archived logs
```

### Domain 1: Cross-Domain Suites (`experiment/cross_domain/`, 10 suite keys)

| Key | Manuscript Evidence | Script (`experiment/cross_domain/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v38_loocal` | **App. L.5, Fig. 20** — Online LOO & EB+LOO spike-guarded `Summed Tails` across Synthetic GP, GB1 Dev/Conf ($\varepsilon\in\{0.015,0.010\}$), TmTrpB Dev/Conf & WorFBench (13,904 paired rows) | `exp_v38_loo_calibrated_summed_tails.py` | `bayesian_ucd_v1/v38_loo_calibrated_summed_tails/` |
| `v37_dflb` | **§3.4, Fig. 2g, App. L.4 & N.2, Fig. 20** — Exact nonparametric `[0,1]` Honda–Takemura $\mathrm{KL}_{\inf}$ & Bernoulli DF verification / PAC lower bounds across all 71 unique real templates (certified Kelley LP gap $\le 0.048\%$) | `exp_v37_df_lower_bound.py` | `bayesian_ucd_v1/v37_df_lower_bound/` |
| `v33_pareto` | **§3.4, App. I.2, Fig. 14** — Unified accuracy–cost–reliability Pareto comparison across Synthetic GP, disjoint dev/conf GB1 & TmTrpB, and WorFBench; 6 acquisitions $\times$ 4 stopping rules + DF-OS (42,218 rows) | `exp_v33_unified_accuracy_reliability.py` | `bayesian_ucd_v1/v33_unified_accuracy_reliability/` |
| `v32_dflcv` | **§3.4, Fig. 2a–c, App. L.3 (Table 63), Fig. 19** — Model-independent `DF-LCV-SE` vs. `DF-OS` & `DF-Root-Info` on GB1-Orig10, GB1-Conf20, TmTrpB-21, WorFBench + 2,700-run wrong-GP audit (9,500 runs, 0/6,800 real FC) | `exp_v32_df_localized_validation.py` | `bayesian_ucd_v1/v32_df_localized_validation/` |
| `v23_loc` | **§3.4, Fig. 2f, App. I.1, Fig. 13** — $5\times 3$ matched-GP localized `Summed Tails` vs. Full Ellipsoid & Direct Post. Risk factorial + gap-to-$T_*^\varepsilon$ / Action-Local IUT (15,600 rows) | `exp_v23_localized_stopping_factorial.py` | `bayesian_ucd_v1/v23_localized_factorial/` |
| `v18_adapt` | **§3.1–3.3, Fig. 2a–c, App. H.7, Figs. 10–11** — Dev $\gamma\times\tilde\kappa$ grid + frozen cross-domain `Adaptive LMA-CD` evaluation across Synth $M{=}64$, Synth $d{=}8$ AY, TmTrpB & WorFBench (24,210 runs, 0 FC) | `exp_v18_adaptive_cd_joint.py` | `bayesian_ucd_v1/v18_adaptive_cd_joint/` |
| `v17b_phasea` | **App. H.6** — Linearized MA-CD-Joint (`LMA-CD-Joint` + `AC-MA-CD`) Phase A disjoint dev validation (1,010 runs, 0 FC) | `exp_v17b_lma_cd_joint.py --phase A` | `bayesian_ucd_v1/v17b_lma_cd_joint_phasea/` |
| `v17b_phaseb` | **App. H.6, Fig. 9** — `LMA-CD-Joint` Phase B full expanded evaluation + checkpoint trajectories (5,050 runs, 0 FC) | `exp_v17b_lma_cd_joint.py --phase B` | `bayesian_ucd_v1/v17b_lma_cd_joint_phaseb/` |
| `v17_phasea` | **App. H.6** — `MA-CD-Joint` Phase A disjoint dev validation across 5 benchmarks (3,030 runs, 0 FC) | `exp_v17_margin_aware.py --phase A` | `bayesian_ucd_v1/v17_ma_cd_joint_phasea/` |
| `v17_phaseb` | **§3.2, Fig. 2e, App. H.6, Fig. 9** — Phase B 6-policy evaluation across 5 benchmarks + single-witness collapse audit (30,300 runs, 0 FC) | `exp_v17_margin_aware.py --phase B` | `bayesian_ucd_v1/v17_ma_cd_joint_phaseb/` |

### Domain 2: Simulated & Implicit-Search Suites (`experiment/simulated/`, 44 suite keys + `passive_uct/`)

| Key | Manuscript Evidence | Script (`experiment/simulated/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v40_sgcert` | **§3.5, Fig. 2i, App. M.4, Fig. 24** — Search-policy-independent matched-trajectory joint certification on 450 SameGame endgames (`150` `v20` + `300` disjoint confirmation; 4,050 rows, 0/827,468 dominance violations, 1,033/1,033 BFS checks, 0/4,050 FC, 0/4,050 unsound bounds) | `exp_v40_samegame_policy_indep_cert.py` | `bayesian_ucd_v1/v40_samegame_policy_indep_cert/` |
| `v36_sinter` | **App. M.11, Fig. 28d** — Structural intersection growing-DAG certification vs. scalar summed tails, conic envelopes & exact MC + 3,000-cell probability tightness audit (5,900 rows) | `exp_v36_structural_intersection.py` | `bayesian_ucd_v1/v36_structural_intersection/` |
| `v35_psep` | **§3.1, Fig. 2e, App. H.11, Fig. 28c** — Terminal-only zero-proxy unbounded mixture separation for production safeguarded `CD-Joint` + Gaussian confidence-gated safeguard fix (6,240 runs, 0 FC) | `exp_v35_prod_mixture_separation.py` | `bayesian_ucd_v1/v35_prod_mixture_separation/` |
| `v34_icomp` | **App. M.10, Fig. 28a–b** — Intrinsic contrast-space complexity sweep $d\in\{8,32,128,512\}$ + direct contrast safeguard isolation under identical $\beta_t^{\mathrm{loc}}$ (10,880 runs, 0 FC) | `exp_v34_intrinsic_contrast_space.py` | `bayesian_ucd_v1/v34_intrinsic_contrast_space/` |
| `v31_symex` | **App. M.9, Fig. 27** — Dual-certified fractional capacity exchange on resource-constrained commuting DAGs & joint $(\theta,b)$ residual-flow LP (2,784 rows, 0 FC) | `exp_v31_symbolic_constrained_exchange.py` | `bayesian_ucd_v1/v31_symbolic_constrained_exchange/` |
| `v30_guard` | **App. M.8, Fig. 27** — Observable information-floor completeness guard curing live-locks + 200 exact `Fraction` rational checkpoints (4,240 runs, 0 FC) | `exp_v30_completeness_safeguard_audit.py` | `bayesian_ucd_v1/v30_completeness_safeguard_audit/` |
| `v29_mixsep` | **App. H.10, Fig. 12** — Proxy-enabled $O(1)$ vs. $\Theta(H\log(eH))$ mixture separation & safeguard discrepancy audit (6,600 runs, 0 FC) | `exp_v29_mixture_separation_safeguard.py` | `bayesian_ucd_v1/v29_mixture_separation_safeguard/` |
| `v28_minmax` | **App. Q.2, Fig. 32** — Adversarial MIN–MAX winning–blocking cancellation, opposing-mixture conic dual & exact planar surd oracle (18,795 runs, 0 FC) | `exp_v28_minmax_certification.py` | `bayesian_ucd_v1/v28_minmax_certification/` |
| `v27_nuis` | **App. H.9, Fig. 12** — Decision-local anytime frequentist inference under nuisance coupling & Schur-hybrid acquisition (14,400 runs, 0 FC) | `exp_v27_nuisance_local_frequentist.py` | `bayesian_ucd_v1/v27_nuisance_local_frequentist/` |
| `v26_lp` | **App. M.7, Fig. 26** — Joint-Cost CD vs. exact finite-catalog occupation-flow LP discovery oracle across 18 regimes (36,000 episodes) | `exp_v26_exact_discovery_oracle.py` | `bayesian_ucd_v1/v26_exact_discovery_oracle/` |
| `v25_lip` | **App. M.6, Fig. 26** — Local Lipschitz residual growing-DAG phase transition & $\Omega(N)$ hidden-spike impossibility (5,920 runs) | `exp_v25_lipschitz_robust_growing.py` | `bayesian_ucd_v1/v25_lipschitz_robust_growing/` |
| `v22_rob` | **App. M.5, Fig. 25** — Smooth misspecification $\bar\xi/\varepsilon\in[0,2]$ & adversarial hidden-spike hybrid safeguard robustness (1,050 runs) | `exp_v22_growing_robustness.py` | `bayesian_ucd_v1/v22_growing_robustness/` |
| `v21_mix` | **App. H.8, Fig. 11** — 5-axis conic mixture-sparsity factorial & 1,108 Maurey bound audits (4,320 runs, 0 FC) | `exp_v21_mixture_sparsity.py` | `bayesian_ucd_v1/v21_mixture_sparsity/` |
| `v19_jcost` | **§3.5, App. M.2, Fig. 25** — Unified zero-peek `Joint-Cost CD-Joint` across $c_{\mathrm{exp}}/c_{\mathrm{meas}}\in[0.01,100]$ (24,500 paired rows, 0 FC) | `exp_v19_joint_cost_growing.py` | `bayesian_ucd_v1/v19_joint_cost_growing/` |
| `v16_scale` | **§3.5, Fig. 2h, App. M.1, Fig. 21** — Commuting DAG scaling to $|Z^*|=52.2\mathrm{M}$ & formal $O(1)$ vs. $\Omega(2^D)$ separation (1,220 runs, 0 FC) | `exp_v16_growing_scaling.py` | `bayesian_ucd_v1/v16_growing_scaling/` |
| `v16_fs` | **App. M.1, Fig. 21** — Combinatorial feature selection vs. Best-Leaf up to $|Z^*|=3.80\mathrm{M}$ (480 runs, 0 FC) | `exp_v16_growing_feature_selection.py` | `bayesian_ucd_v1/v16_growing_feature_selection/` |
| `v15_synth` | **§3.1, Fig. 2a, App. H.5, Figs. 10, 16** — Expanded 1,000-instance 7-method matched synthetic benchmark, safeguard/single-witness ablations & stopping factorial | `exp_v15_synthetic_7method_and_ablations.py` | `bayesian_ucd_v1/v15_synthetic_7method/` |
| `v12` | **App. H.5, S.1, Fig. 8** — 15,280-run matched-model BED vs. Correlated KG, GP-OS, VOI, BO & $d=8$ anytime frequentist + latency crossover | `exp_bed_vs_bo.py` | `bayesian_ucd_v1/v12_bed_vs_bo/` |
| `exp1` | **§3.1, Fig. 2d, App. H.1, Figs. 3–4** — Exact outside-support vs. marginal stopping across root-support overlap | `exp_overlap_exact_regret.py` | `uct_v2_extensions/exp1_exact_regret/` |
| `e0` | **App. H.2, Fig. 3** — Off-witness low-valued proxy benchmark & conic audit | `exp_proxy_and_toy.py` | `bayesian_ucd_v1/e0_and_toy/` |
| `e1` | **App. H.3** — $4\times 4$ overlap $\times$ correlation phase diagram | `exp_phase_diagram.py` | `bayesian_ucd_v1/e1_phase_diagram/` |
| `e2` | **App. A.4** — Feature-hull dominance, proxy & multi-answer geometry | `exp_geometry_and_hull.py` | `bayesian_ucd_v1/e2_geometry_and_proxy/` |
| `v8_3` | **App. H.3, Fig. 5** — Proxy alignment $\times$ cost sweep & deconfounded overlap $\times$ correlation $\times$ mismatch factorial | `exp_factorial_and_proxy_sweep.py` | `bayesian_ucd_v1/v8_exp3_factorial_phase/` |
| `exp5` | **App. H.4** — Hoeffding vs. Empirical Bernstein confidence boxes | `exp_emp_bernstein.py` | `uct_v3_strengthening/exp5_emp_bernstein/` |
| `exp6` | **App. H.4** — Active witness allocation `Exact-Regret-DAG-LUCB` | `exp_dag_lucb.py` | `uct_v3_strengthening/exp6_dag_lucb/` |
| `exp8` | **App. H.4, Fig. 6** — Structured pure-exploration baselines ($2\times 2$ sampler $\times$ certificate) | `exp_external_baselines.py` | `uct_v4_icml_baselines/exp8_external_baselines/` |
| `exp10` | **App. H.4, Fig. 7** — Inside-witness selection ablation | `exp_inside_witness.py` | `uct_v4_icml_baselines/exp10_inside_witness/` |
| `exp11` | **App. H.4, Fig. 7** — `DualWitnessCovers` hybrid & tied-star non-containment family | `exp_hybrid_and_os.py` | `uct_v4_icml_baselines/exp11_hybrid_and_os/` |
| `v8_6` | **App. H.5** — Hard-regime adaptive SameGame, Tied-Star, Decoy-16, Hetero-256 | `exp_adaptive_samegame.py` | `bayesian_ucd_v1/v8_exp6_adaptive_samegame/` |
| `exp9` | **App. H.5** — Containment-stratified mid-game SameGame & routing DAGs | `exp_samegame_midgame.py` | `uct_v4_icml_baselines/exp9_samegame_midgame/` |
| `v8_2` | **App. N.8, Fig. 29** — Decision-aware information tracking ($T_*^\varepsilon$) vs. CD-Joint | `exp_info_tracking.py` | `bayesian_ucd_v1/v8_exp2_info_tracking/` |
| `e5` | **App. L.1** — Controlled calibration & misspecification grid | `exp_calibration_grid.py` | `bayesian_ucd_v1/e5_calibration/` |
| `v9_1` | **App. N.9, Figs. 30c, 31a** — Unknown-variance V34 sparse refresh + action-local vs. V33 dense | `exp_v34_vs_v33_dag.py` | `bayesian_ucd_v1/v9_exp1_v34_vs_v33_dag/` |
| `v9_2` | **App. N.9, Fig. 31b** — Unknown heteroscedastic variance information efficiency & stress | `exp_v34_heteroscedastic.py` | `bayesian_ucd_v1/v9_exp2_heteroscedastic_info/` |
| `v9_3` | **App. N.9, Fig. 30a–b** — Multi-answer switching, IUT budgeting, null wealth & Behrens–Fisher audit | `exp_v34_switching_safety.py` | `bayesian_ucd_v1/v9_exp3_switching_and_safety/` |
| `v9_4` | **App. N.9** — Certified global branch-and-bound cost of validity | `exp_v34_solver_cost.py` | `bayesian_ucd_v1/v9_exp4_solver_cost_of_validity/` |
| `e6` | **App. S.1** — Conic certificate update scaling up to $M=4{,}096$ | `exp_conic_scaling.py` | `bayesian_ucd_v1/e6_scaling/` |
| `v8_4` | **App. S.1** — Amortized conic update schedules & evaluation-latency break-even | `exp_compute_breakeven.py` | `bayesian_ucd_v1/v8_exp4_compute_breakeven/` |
| `exp7` | **App. S.2** — Native C++17 graph-maintenance micro-kernels | `exp_cpp_kernels.py` | `uct_v3_strengthening/exp7_cpp_kernels/` |
| `exp2` | **App. O.4, S.4** — Root-PUCT & noisy recursive PUCT certification transfer | `exp_puct.py` | `uct_v2_extensions/exp2_puct/` |
| `exp3` | **App. O.4, S.4** — SameGame depth-3/4 lookahead certification | `exp_samegame_d3.py` | `uct_v2_extensions/exp3_samegame/` |
| `exp4` | **App. S.4** — Graph representation comparison & runtime selector | `exp_representation_selector.py` | `uct_v2_extensions/exp4_representation/` |
| `v10_1` | **App. S.5, Fig. 33a** — Native C++17 outward-certified branch-and-bound scaling to $d=8$ | `exp_v34_cpp_scaling.py` | `bayesian_ucd_v1/v10_exp1_cpp_v34_scaling/` |
| `v11_3` | **App. S.6** — Zero-shared-code independent numerical-oracle verification audit ($5/5$ pass) | `exp_independent_oracle_audit.py` | `bayesian_ucd_v1/v11_exp3_independent_oracle_audit/` |
| `passive_uct/` | **App. O.4, S.3, S.7** — Frozen passive TA-UCT coupled certification, gap intervention, frontier timing & peak memory (1,920 runs; 3,826,797 boundaries) | `passive_uct/{uct_backup_*,uct_frontier_*,audit_uct_backup,report_*}.py` | `uct_backup_v1/`, `uct_frontier_v1/`, `reference/tables/`, `uct_v1_manifest.json` |

### Domain 3: Protein Engineering (`experiment/protein_engineering/`, 16 suite keys)

| Key | Manuscript Evidence | Script (`experiment/protein_engineering/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v39_gb1lma` | **§3.2, Fig. 2b, Apps. H.7 & J.3, Fig. 10** — Complete 50-template GB1 fresh-dual `Adaptive LMA-CD` across Full Ellipsoid, Summed Tails & Direct Post. Risk + `v24` cached-dual reconciliation (1,000 paired campaigns / 3,000 rows, 0/1,000 ellipsoid FC) | `exp_v39_gb1_adaptive_lma_ellipsoid.py` | `bayesian_ucd_v1/v39_gb1_adaptive_lma_fresh/` |
| `v24_protloc` | **App. I.1, Fig. 13** — Localized stopping & tail-coupled LMA-CD on measured GB1-50 & TmTrpB-21 + cached `Adaptive LMA-CD` reference (34,850 rows) | `exp_v24_measured_proteins_localized_and_gb1.py` | `bayesian_ucd_v1/v24_measured_proteins_localized/` |
| `v20_real` | **§3.5, App. M.3, Fig. 23** — Strict hidden-landscape lazy search on unsubsampled GB1 (149k) / TmTrpB (159k) & 150 model-free $d=0$ SameGame endgames (2,130 rows) | `exp_v20_real_implicit_search.py` | `bayesian_ucd_v1/v20_real_implicit_search/` |
| `v16_real_prot` | **App. M.1, Fig. 22** — Controlled $\bar\xi$ stress frontier on 2.30M proteins & unsubsampled 20-AA real GB1/TmTrpB audit (1,320 runs) | `exp_v16_growing_real_proteins_and_stress.py` | `bayesian_ucd_v1/v16_growing_real_proteins_and_stress/` |
| `v16_prot` | **§3.5, App. M.1, Fig. 21** — Constructed 10-site deep mutagenesis landscape calibrated to measured GB1/TmTrpB scaling to $|Z^*|=2.41\times 10^9$ (700 runs, 0 FC) | `exp_v16_growing_deep_proteins.py` | `bayesian_ucd_v1/v16_growing_deep_proteins/` |
| `v15_prot` | **§3.2, Fig. 2b, App. J.3, Figs. 10, 16** — Expanded 2,050-campaign 7-method matched GB1 (50 templates $\times 20$) & TmTrpB (21 $\times 50$) $\chi^2_{r,.95}$ ellipsoid + $7\times 3$ stopping factorial | `exp_v15_protein_7method.py` | `bayesian_ucd_v1/v15_protein_7method/` |
| `v14` | **App. J.3, Figs. 3, 15** — 410-campaign proper $\sqrt{\chi^2_{M-1,.95/.90}}$ joint credible ellipsoid, valid anytime direct posterior-risk MC & contrast coverage audit | `exp_credible_ellipsoid_audit.py` | `bayesian_ucd_v1/v14_protein_credible_ellipsoid/` |
| `v13` | **App. J.2, J.4, Fig. 3** — 410-campaign matched GB1 & TmTrpB BED vs. Correlated KG across nominal & formal DF stopping (12,300 runs) | `exp_matched_bed_vs_kg.py` | `bayesian_ucd_v1/v13_protein_bed_vs_kg/` |
| `v11_1` | **App. J.5** — Protein certificate-validity factorial & coupled-stream replay | `exp_validity_ablation.py` | `bayesian_ucd_v1/v11_exp1_protein_validity_ablation/` |
| `v8_1` | **App. J.5, L.1, Fig. 18** — Calibrated EB+LOO proteins, rough-GP cure & $(\xi,\varepsilon)$ frontier | `exp_calibrated_proteins.py` | `bayesian_ucd_v1/v8_exp1_calibrated_proteins/` |
| `v10_2` | **App. L.2, Fig. 33b** — Heteroscedastic V34 bridge on GB1 shot noise & WorFBench | `exp_heteroscedastic_bridge.py` | `bayesian_ucd_v1/v10_exp2_real_heteroscedastic_v34/` |
| `exp14` | **App. J.6** — BO terminal discovery vs. root-action certification on GB1 | `exp_gb1_bayesian_opt.py` | `uct_v4_icml_baselines/exp14_gb1_bayesian_opt/` |
| `e3` | **App. J.6** — GB1 stratum breakdown (single-peak vs. epistatic ridge) & 21-template TmTrpB | `exp_gb1_trpb_stratum.py` | `bayesian_ucd_v1/e3_proteins/` |
| `exp12` | **App. J.6, K.1** — GB1 template/panel sweeps & WorFBench offline factorial | `exp_real_world_applications.py` | `uct_v4_icml_baselines/exp12_real_world/` |
| `exp13` | **App. J.6, K.3** — GB1 noise models, 21-template TmTrpB, WorFBench overlap sweep & initial live audit | `exp_real_world_validation.py` | `uct_v4_icml_baselines/exp13_real_world_validation/` |
| `exp15` | Archived BO correlation & misspecification control study | `exp_bo_correlation_misspec.py` | `uct_v4_icml_baselines/exp15_bo_correlation_and_misspec/` |

### Domain 4: Agentic Workflows (`experiment/agentic_workflows/`, 6 suite keys)

| Key | Manuscript Evidence | Script (`experiment/agentic_workflows/`) | Verified Archive (`results/`) |
|---|---|---|---|
| `v16_mve` | **App. M.1, Fig. 21** — Measure-vs-Expand $\eta$-Pareto sweep on 8-stage workflows ($4^8=65.5\mathrm{k}$) & 20 SameGame boards (740 runs, 0 FC) | `exp_v16_growing_measure_vs_expand.py` | `bayesian_ucd_v1/v16_growing_measure_vs_expand/` |
| `v15_worf` | **§3.3, Fig. 2c, App. K.2, Figs. 10, 16** — 1,000-campaign 7-method matched Gaussian WorFBench benchmark (predeclared Hamming kernel) + $7\times 3$ stopping factorial | `exp_v15_worfbench_7method.py` | `bayesian_ucd_v1/v15_worfbench_7method/` |
| `v11_2` | **App. K.4, Fig. 17** — 36-campaign 4-domain fresh uncached live Qwen3-0.6B replication | `exp_live_qwen3_36campaigns.py` | `bayesian_ucd_v1/v11_exp2_live_worfbench_36campaigns/` |
| `v10_3` | **App. K.4, Fig. 33c** — 8-campaign (24-run) fresh uncached live Qwen3-0.6B cohort | `exp_live_qwen3_8campaigns.py` | `bayesian_ucd_v1/v10_exp3_live_worfbench_expanded/` |
| `v8_5` | **App. K.4** — WorFBench 3-way unseen-task generalization & initial live control | `exp_worfbench_unseen_live.py` | `bayesian_ucd_v1/v8_exp5_fresh_worfbench_live/` |
| `e4` | Archived initial correlated WorFBench study (superseded by `v8_5` / `v15_worf`) | `exp_worfbench_correlated.py` | `bayesian_ucd_v1/e4_worfbench/` |

---

## 5. Verification Contracts

1. **Cryptographic integrity (`python experiment/run_all.py verify`).** Verifies SHA-256 digests of all 31 files in the frozen passive-UCT `v1` archive (`results/uct_v1_manifest.json`) plus every script path and `manifest.json` across all **76 suites** (`v2`–`v40`), asserting zero `--smoke` manifests.
2. **Automated unit, API, parity & oracle tests (`python experiment/run_all.py test`).** Executes all **147 tests** across `tests/test_*.py`, covering the `dagcert` v2.0.0 public API (all 8 acquisition policies & all 7 stopping criteria including `summed_tails`, `loo_calibrated_summed_tails`, and `df_lcv_se`), bit-exact C++17 vs. Python parity, CVXPY/Clarabel minimax & growing split-envelope duality, homogeneous-QP summed-tail optimality, exact finite-catalog discovery LP, exact planar MIN–MAX surd oracle, observable information-floor completeness & rational V12 checkpoints, dual-certified capacity exchange, outward-safe Bernoulli-MGF duals, exact `[0,1]` Honda–Takemura $\mathrm{KL}_{\inf}$ & Kelley LP lower bounds, online LOO-Spike calibration, matched-trajectory SameGame pathwise dominance & BFS reachability, verified MVN orthant bounds, and Behrens–Fisher soundness.
3. **Non-destructive execution.** `verify`, `test`, `list`, and `benchmark --smoke` never modify `results/`.
4. **Formal proofs (`lean/`).** Machine-checked Lean 4 / Mathlib proofs and reusable mathematical machinery are documented in [`lean/README.md`](lean/README.md).
