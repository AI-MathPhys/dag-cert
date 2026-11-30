# Lean 4 Formalization of Joint Root Certification

Machine-checked Lean 4 / [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of **Certify the Decision, Not the Outcome: Bayesian Experimental Design on Search Graphs** ([`manuscript/dag_cert_manuscript.pdf`](../manuscript/dag_cert_manuscript.pdf), 257 pages, Appendices A–S).

- **Complete manuscript coverage:** All **146 numbered formal results** (**4 main-text theorems** + **142 supplementary results** across Appendices A–F and N–R, covering all 149 Lean-indexed labels including the 3 aliased main-text labels) have **100% of their mathematical content formally proved** (**141 `proved`**, **5 `partial`** strictly on non-mathematical/operation-count clauses, **0 `open`**).
- **Scale & cleanliness:** **141 Lean 4 modules** (`177,678` LOC, `6,698` proved theorems and lemmas), zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero dead/unimported modules, and zero debug commands.
- **Axiom hygiene:** Every one of the **459 reviewer-index theorems** (`JointRootCert.Manuscript`, `Manuscript2`, `Manuscript3`, `Manuscript4`) is machine-audited by [`scripts/check_axioms.sh`](scripts/check_axioms.sh) to depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), enforced automatically by [`.github/workflows/lean.yml`](../.github/workflows/lean.yml).
- **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).

---

## Quick Build & Verification

```bash
cd lean
lake exe cache get          # download prebuilt Mathlib oleans (once, recommended)
lake build                  # build all 137 library modules
bash scripts/check_axioms.sh # build Manuscript*.lean & audit all 459 index theorems
```

---

## Architecture: Three Separate Layers

Although the Lake library keeps a flat module namespace (`JointRootCert.*`) for clean compilation and CI caching, the formalization is conceptually organized into **three distinct layers**:

1. **Layer 1 — General-Purpose Mathlib-Expansion Machinery (13 dedicated modules, `11,565` LOC, `575` lemmas, plus 4 reusable toolkits)** — Domain-independent convex duality, matrix potentials, martingale concentration, chi-square laws, adaptive stopped change-of-measure / nonparametric $\mathrm{KL}_{\inf}$, and verified step-counted data structures that Mathlib currently lacks. Each module supports multiple theorems across the manuscript and is designed as standalone mathematical infrastructure suitable for upstreaming to Mathlib.
2. **Layer 2 — Joint Root Certification Manuscript Proofs (`JointRootCert/*.lean`)** — Formal proofs of all 4 main-text theorems and 142 appendix results, built directly on Layer 1.
3. **Layer 3 — Reviewer Index & Axiom Audit (`Manuscript.lean`–`Manuscript4.lean`, `scripts/check_axioms.*`)** — A self-contained reviewer entry point restating every manuscript theorem verbatim under its LaTeX label (`thm_bay_main_dual`, `thm_t4_finite_sample`, …) and proving each by applying the corresponding Layer 2 theorem, so Lean itself verifies statement equivalence and axiom hygiene across all 459 declarations.

```text
lean/
├── JointRootCert.lean                      # Root library entry point (imports all 137 library modules)
├── lakefile.toml / lake-manifest.json      # Lake build configuration & pinned Mathlib v4.36.0
├── lean-toolchain                          # leanprover/lean4:v4.36.0
├── RESULTS_INDEX.md                        # Complete 146-row result-by-result table (Apps. A–S)
├── AUDIT_ROUND3.md                         # Historical 2026-11-29 audit log (28 manuscript issues resolved)
├── scripts/
│   ├── check_axioms.lean                   # `#print axioms` audit over all 459 reviewer-index theorems
│   └── check_axioms.sh                     # Automated CI verification gate (fails on sorryAx/custom axioms)
└── JointRootCert/
    │
    ├── [Layer 1: General-Purpose Mathlib-Expansion Machinery]
    │   ├── Minimax.lean, Sparse.lean                  # Ball–simplex minimax duality (Hahn–Banach) & Carathéodory sparsity
    │   ├── Potential.lean                             # λ-coercive matrices, V⁻¹ Cauchy–Schwarz & matrix determinant lemma
    │   ├── Coverage.lean, SelfNormalized.lean         # Ville's inequality & Abbasi-Yadkori vector self-normalized martingales
    │   ├── EmpiricalBernstein.lean, ChiSquare.lean    # Fan's inequality, empirical-Bernstein e-processes, Laurent–Massart χ² & Cochran–Helmert
    │   ├── StoppedProcess.lean, GaussianStopped.lean  # Adaptive stopped Wald identities & Bernoulli/Gaussian change of measure
    │   ├── RandomisedCore.lean, GenKL.lean            # Seed-averaged randomised policies, arbitrary-law transcript KL chain rule & KL_inf
    │   └── CostModel.lean, HeapImpl.lean              # Step-counted cost monad, dyadic segment-tree covers & O(log m) indexed max-heap
    │
    ├── [Layer 2: Manuscript-Specific Proofs (by Topic)]
    │   ├── Basic.lean, JointSet.lean, Rectangular.lean, Ellipsoid.lean, FeatureHull.lean   # Exact regret & conic geometry (App. A)
    │   ├── Acquisition.lean, ActiveWidth.lean, CDJoint.lean, ActiveBounds.lean, Restart.lean # Contrast acquisition & restarts (App. B)
    │   ├── NewMA.lean, CloseMA.lean, NewF4.lean, CloseF4.lean                              # Margin-aware LMA-CD & mixture separation (Apps. B–C)
    │   ├── NewGrow.lean, CloseGrow.lean, FinalGrow.lean, FinalHybrid.lean, FinalJLB.lean   # Growing implicit DAGs & discovery separation (App. D)
    │   ├── NewST.lean, CloseST.lean, FinalST.lean, NewDF.lean, NewDFb.lean, CloseDF.lean, FinalDF.lean # Localized summed tails & DF-LCV-SE (App. E)
    │   ├── NewC10.lean, CloseC10.lean, NewC12.lean, CloseC12.lean, CloseGap.lean, FinalC11.lean, FinalGap.lean, SeqSched*.lean # Gap-exact certification (App. F)
    │   ├── BernoulliInfo/Limit/Upper.lean, GaussianInfo/Finite/Upper/Tracking.lean, UnknownVariance*.lean, Discovery.lean, FinalDFLB.lean # Info limits (App. N)
    │   ├── PassiveRetirement.lean, RootPUCT.lean, RecursivePUCT.lean, MonitorWork.lean, UCTWork.lean, FunnelUCT.lean, ParityGrid.lean, CoreCovers.lean # Passive trajectories (App. O)
    │   ├── NewV13b.lean, NewV13e.lean, CloseV13.lean, FinalV13.lean, NewMain.lean          # Intrinsic contrast, structural intersection & MIN–MAX (Apps. P–Q)
    │   ├── Representation.lean, CostEngines.lean, DagRetire.lean, RunMerge.lean, EngineFinal.lean, RetireFinal.lean, DualCoverFinal.lean # Graph engines (App. R)
    │   └── Assembly.lean, Completions*.lean, Randomised*.lean, Literal*.lean               # End-to-end assemblies & literal audit restatements
    │
    └── [Layer 3: Reviewer Index (459 Axiom-Checked Restatements)]
        ├── Manuscript.lean                 # Earlier 62 manuscript results (incl. Theorems 2.1–2.2)
        ├── Manuscript2.lean                # Main-text results 2.3–2.8, directed containment, adaptive acquisition & MIN–MAX
        ├── Manuscript3.lean                # Decision-local certification, gap-exact chain & nonparametric DF lower bounds
        └── Manuscript4.lean                # Growing implicit DAGs, intrinsic contrast & structural intersection
```

---

## Part 1 — General-Purpose Mathlib-Expansion Machinery

These **13 dedicated modules** (`11,565` LOC, `575` lemmas) plus **4 reusable toolkits** implement foundational theorems absent from Mathlib `v4.36.0`. Although they sit inside `JointRootCert/` to share the compiled environment, their core definitions and theorems are independent of DAG search and power proofs throughout the manuscript.

### 1.1 Convex Analysis & Minimax Duality

| Module | Key Declarations | Mathematical Content (Absent from Mathlib) | Used By | Thms |
| :--- | :--- | :--- | :--- | :---: |
| [`Minimax.lean`](JointRootCert/Minimax.lean) | `minimax_ball`, `strong_duality`, `weak_duality`, `exists_aligned`, `isCompact_simplex` | Finite-dimensional Euclidean-ball vs. simplex minimax identity $\max_{\|u\|\le\beta}\min_y(b_y+\langle c_y,u\rangle) = \min_{p\in\Delta}(\sum_y p_y b_y + \beta\|\sum_y p_y c_y\|)$ proved directly from Hahn–Banach separation (replacing Sion's minimax theorem). | Thm. 2.1, Prop. A.5, Thm. D.2, Thm. Q.2 | 9 |
| [`Sparse.lean`](JointRootCert/Sparse.lean) | `sparse_optimal`, `finrank_range_adjoint`, `ellipsoid_sparse_witness` | Carathéodory active-set sparsification on linear fibers: any optimal simplex mixture admits an optimal sparsification supported on at most $\operatorname{rank}(L)+1$ vertices without increasing the dual value. | Thm. 2.1, Thm. D.2, Thm. Q.2 | 4 |

*(Related general convex-geometry lemmas in [`NewMain.lean`](JointRootCert/NewMain.lean): closedness and convexity of support-function sublevel cones `Keps_closed_convex`, closedness of Minkowski sums `sum_closed_convex`, and extreme-point containment `containment_extreme`.)*

### 1.2 Matrix Analysis, Design Potentials & Schur Complements

| Module | Key Declarations | Mathematical Content (Absent from Mathlib) | Used By | Thms |
| :--- | :--- | :--- | :--- | :---: |
| [`Potential.lean`](JointRootCert/Potential.lean) | `Coercive`, `cauchy_schwarz_matrix`, `Coercive.cauchy_schwarz_inv`, `Coercive.sqrt_qinv_sub_le`, `Coercive.det_rank_one`, `Coercive.rank_one` | Algebra of symmetric $\lambda$-coercive design matrices: invertibility, $V^{-1}$-inner-product Cauchy–Schwarz and triangle inequalities, rank-one matrix determinant lemma $\det(V+\phi\phi^\top)=\det(V)(1+\phi^\top V^{-1}\phi)$, and elliptical-potential stepping. | Thm. 2.2, Thm. B.9, Thm. D.5, Thm. P.10, `SelfNormalized` | 16 |

*(Related general matrix-analysis toolkits embedded in manuscript modules: AM–GM log-determinant trace inequalities `det_le_trace_div_pow`, `logdet_le_of_trace_le` in [`Coverage.lean`](JointRootCert/Coverage.lean); Schur block-inverse & Gauss–Markov GLS optimality `schur_block_inverse`, `estimable_iff`, `gls_min_variance` in [`NewST.lean`](JointRootCert/NewST.lean); and generalized $V_0\succeq\lambda I$ orthonormalized potential bounds `exists_sig_orthonormal`, `trace_inv_sig_dsg_le` in [`CloseV13.lean`](JointRootCert/CloseV13.lean).)*

### 1.3 Martingale Concentration, Confidence Sequences & Chi-Square Laws

| Module | Key Declarations | Mathematical Content (Absent from Mathlib) | Used By | Thms |
| :--- | :--- | :--- | :--- | :---: |
| [`Coverage.lean`](JointRootCert/Coverage.lean) | `ville_ineq`, `ville_test`, `hoeffding_schedule_failure`, `hoeffding_box_coverage`, `mixGap_bounds` | Ville's maximal inequality for nonnegative test supermartingales, time-uniform Hoeffding confidence sequences with running-intersection nesting, and Gaussian mixture-exponent bounds. | Thm. 2.2, Lem. E.1–E.2, Prop. E.3, App. O | 47 |
| [`SelfNormalized.lean`](JointRootCert/SelfNormalized.lean) | `self_normalized_bound`, `snMix_supermartingale`, `ay_radius_whp`, `CondSubG` | Abbasi-Yadkori–Pál–Szepesvári (2011) time-uniform self-normalized vector martingale inequality in $\mathbb{R}^d$ via the method of mixtures, under conditionally $\sigma$-sub-Gaussian noise (`CondSubG`). | Thm. 2.2, Prop. E.3, Thm. D.3, App. N | 58 |
| [`EmpiricalBernstein.lean`](JointRootCert/EmpiricalBernstein.lean) | `fan_log_ineq`, `fan_exp_ineq`, `eb_condExp_le_one`, `ebProc_supermartingale`, `ebProc_plugin_supermartingale`, `eb_coverage_predictable` | Fan's exponential inequality $\exp(\lambda\xi - \psi_E(\lambda)\xi^2)$ and predictable plug-in empirical-Bernstein test supermartingales yielding anytime-valid variance-adaptive intervals on $[0,1]$. | Lem. E.2, Thm. E.9, App. F, App. O | 24 |
| [`ChiSquare.lean`](JointRootCert/ChiSquare.lean) | `mgf_sq_stdGaussian`, `mgf_sum_sq_stdGaussian`, `chiSq_upper_tail`, `chiSq_lower_tail`, `gaussian_mean_tail`, `cochran_helmert`, `hasLaw_sample_variance_chiSq` | Exact MGF of squared standard Gaussians, Laurent–Massart upper & lower $\chi^2_k$ tail inequalities, Gaussian sample-mean concentration, and the Cochran–Helmert orthogonal-invariance theorem giving the exact $\chi^2_{n-1}$ law of the Gaussian sample variance. | Prop. D.7, App. N (`thm:v34-*`), `GaussianFinite` | 16 |

*(Additional reusable concentration toolkits: conditional Bernstein exponential MGFs & block-mean/residual tail bounds `exp_le_bernstein`, `bernstein_mean_mgf`, `bernstein_resid_mgf`, `c10_bernstein` in [`CloseC10.lean`](JointRootCert/CloseC10.lean); and multivariate vector-noise self-normalized martingales with matrix proxies `lintegral_gauss_quad`, `vector_self_normalized_bound` in [`CloseV13.lean`](JointRootCert/CloseV13.lean).)*

### 1.4 Adaptive Stopped Processes, Change of Measure & Nonparametric $\mathrm{KL}_{\inf}$

| Module | Key Declarations | Mathematical Content (Absent from Mathlib) | Used By | Thms |
| :--- | :--- | :--- | :--- | :---: |
| [`StoppedProcess.lean`](JointRootCert/StoppedProcess.lean) | `wald_identity`, `stopped_transport_finite`, `stopped_transport` | Adaptive Bernoulli sampling processes with unbounded stopping times, stopped transcript laws, Wald's identity, and the Kaufmann–Cappé–Garivier stopped transportation inequality. | App. N (`lem:active-com`, Bernoulli lower bounds) | 64 |
| [`GaussianStopped.lean`](JointRootCert/GaussianStopped.lean) | `law_eq_withDensity`, `wald_identity`, `gauss_transport_finite`, `gauss_stopped_transport`, `llrL_tilt` | Measure-theoretic adaptive Gaussian transcript densities (`Measure.withDensity`), stopped Wald identity, and continuous-observation change-of-measure transportation inequality. | Thm. 2.3, App. N (Gaussian & unknown-variance converses) | 84 |
| [`RandomisedCore.lean`](JointRootCert/RandomisedCore.lean) | `bkl_integral_convex`, `bkl_integral_le_of_le`, `mono_limit` | Measure-theoretic seed-averaging lift from deterministic adaptive samplers to arbitrary randomized policies via convexity of binary KL (`bkl`). | All randomized lower bounds in Apps. C, D, N | 6 |
| [`GenKL.lean`](JointRootCert/GenKL.lean) | `klDiv_law_le`, `transport_finite`, `transport_stopped`, `transport_stopped_delta`, `bklE_mean_le_klDiv`, `KinfUp`, `KinfDown` | **Pure shared machinery** (no manuscript theorems): adaptive transcript KL chain rule and censored stopped change-of-measure inequality for *arbitrary* observation laws (no absolute continuity or integrability assumed), plus Honda–Takemura nonparametric boundary divergences $\mathrm{KL}_{\inf}^\pm$ on $[0,1]$ with one-sided Bernoulli comparisons and limit lemmas. | Thm. D.6 (`thm:joint-lower-bound`), Prop. N.6 (`prop:df-lower-bound`) | 149 |

### 1.5 Verified Algorithmic Cost Models & Data Structures

| Module | Key Declarations | Mathematical Content (Absent from Mathlib) | Used By | Thms |
| :--- | :--- | :--- | :--- | :---: |
| [`CostModel.lean`](JointRootCert/CostModel.lean) | `segQuery_cover`, `segQuery_bound`, `dualCompile_cover`, `pathUpdate_spec`, `pathUpdate_cost` | Explicit step-counting computational cost model (`result × cost`) together with verified dyadic segment-tree range-cover compilation and exact update complexity bounds. | App. R (`thm:charged-dual-cover`, `prop:representation-cost`), App. O | 53 |
| [`HeapImpl.lean`](JointRootCert/HeapImpl.lean) | `Heap`, `ord_root_max`, `findMax_eq_sup`, `updateKey_spec`, `updateKey_cost`, `insert_spec`, `insert_cost`, `delete_spec`, `delete_cost` | Fully verified indexed binary max-heap with proved heap-order invariants (`ordUp_swap`, `ordDn_swap`) and certified $\lceil\log_2 m\rceil+1$ key-update step cost. | App. R (`EngineFinal`, `DualCoverFinal`, `RetireFinal`) | 45 |

*(Also in [`FinalDF.lean`](JointRootCert/FinalDF.lean): executable step-counted rational logarithm enclosure `logEncl`, `logEncl_spec`, `logEncl_unit` via $\operatorname{atanh}$ series and range halving.)*

---

## Part 2 — Main-Text Theorems & Core Section 2 Results

Every theorem stated in Section 2 (*Decision-Aware Experimental Design on Search Graphs*, pp. 3–6) of [`manuscript/dag_cert_manuscript.pdf`](../manuscript/dag_cert_manuscript.pdf)—together with the four companion Section 2 pillar results whose full statements sit in Appendices C.7, D.2, E.1, and F.23—is proved in full and restated verbatim in `JointRootCert.Manuscript` ([`Manuscript.lean`](JointRootCert/Manuscript.lean) and [`Manuscript2.lean`](JointRootCert/Manuscript2.lean)).

### Quick Reference Table (4 Main-Text Theorems + 4 Section 2 Pillar Results)

| Manuscript Result (Page & Label) | Core Statement | Proof Module(s) | Reviewer-Index Theorem(s) |
| :--- | :--- | :--- | :--- |
| **Theorem 2.1** (Main, p. 3)<br>`thm:bay-main-dual` | Exact ellipsoidal worst-case regret dual $R_t(a)=[\max_{z\notin S(a)} D_t(z,S(a))]_+$ with sparse optimal witness of size $\le \operatorname{rank}(L_t)+1$. | [`Ellipsoid.lean`](JointRootCert/Ellipsoid.lean), [`Sparse.lean`](JointRootCert/Sparse.lean), [`Minimax.lean`](JointRootCert/Minimax.lean) | [`thm_bay_main_dual`](JointRootCert/Manuscript.lean#L66), [`_value`](JointRootCert/Manuscript.lean#L92), [`_sparse`](JointRootCert/Manuscript.lean#L118) |
| **Theorem 2.2** (Main, p. 4)<br>`thm:t4-finite-sample` | Finite-sample cost bound $C_\tau \le \frac{16 c_{\max}(1+L_\phi^2/\lambda)\beta_{\tau-1}^2}{\varepsilon^2}\log(\det V_\tau/\lambda^d)$ for safeguarded CD-Joint and $1/\gamma$-scaled credit-gated policies. | [`LiteralF1.lean`](JointRootCert/LiteralF1.lean), [`LiteralG3.lean`](JointRootCert/LiteralG3.lean), [`NewMain.lean`](JointRootCert/NewMain.lean) | [`thm_t4_finite_sample`](JointRootCert/Manuscript.lean#L165), [`_gaussian`](JointRootCert/Manuscript.lean#L245), [`_gate`](JointRootCert/Manuscript.lean#L376) |
| **Theorem 2.3** (Main, p. 5)<br>`thm:main-growing` | Exponential discovery separation on depth-$D$ shared-tree DAGs: best-outcome identification requires $\ge \frac{1}{2}(2^D(1-\delta)-\delta)$ expected expansions while root certification needs $2$ expansions and $O(1+\sigma^2\log(1/\delta))$ measurements. | [`FinalGrow.lean`](JointRootCert/FinalGrow.lean), [`CloseGrow.lean`](JointRootCert/CloseGrow.lean), [`NewGrow.lean`](JointRootCert/NewGrow.lean) | [`thm_main_growing`](JointRootCert/Manuscript2.lean#L932) |
| **Theorem 2.4** (Main, p. 6)<br>`thm:main-df-lcv` | Model-independent survivor-elimination validation (`DF-LCV-SE`) guarantees $\Pr_\mu(\tau<\infty,\, r_\mu(\hat a)>\varepsilon)\le \delta$ whenever $\sum_j \alpha_j \le \delta$, with zero outsider Bonferroni split. | [`NewDF.lean`](JointRootCert/NewDF.lean), [`CloseDF.lean`](JointRootCert/CloseDF.lean) | [`thm_main_df_lcv`](JointRootCert/Manuscript2.lean#L262), [`_concrete`](JointRootCert/Manuscript2.lean#L302) |
| **Theorem C.7** (cited §2.2, p. 44)<br>`thm:unbounded-mixture-separation` / `prop:main-mixture-separation` | Under identical exact ellipsoidal stopping, mixture acquisition achieves $\mathbb{E}_0[\tau_{\mathrm{mix}}]=O_\delta(1)$ while singleton acquisition requires $\mathbb{E}_0[\tau_{\mathrm{sing}}]=\Theta_\delta(H\log(eH))$. | [`CloseF4.lean`](JointRootCert/CloseF4.lean), [`NewF4.lean`](JointRootCert/NewF4.lean) | [`prop_main_mixture_separation`](JointRootCert/Manuscript2.lean#L82) |
| **Theorem D.2** (cited §2.3, p. 48)<br>`thm:growing-cancellation` / `prop:main-frontier-soundness` | Sound shared-frontier regret certificate $r_{\mu^*}(a)\le R_t^{\mathrm{grow}}(a)$ on partially revealed implicit DAGs, with monotonicity under nested canonical expansions. | [`CloseGrow.lean`](JointRootCert/CloseGrow.lean), [`NewGrow.lean`](JointRootCert/NewGrow.lean) | [`prop_main_frontier_soundness`](JointRootCert/Manuscript2.lean#L833), [`_mono`](JointRootCert/Manuscript2.lean#L862), [`_convention`](JointRootCert/Manuscript2.lean#L886) |
| **Theorem E.1** (cited §2.4, p. 61)<br>`thm:summed-tail-qp` / `prop:main-summed-tails` | Summed-tail bound $q_t(a)\le \min(1, \sum_{z\notin S(a)}\overline\Phi(H_t(z,p_z)))$ under Gaussian contrast marginals, preserving conditional error $\le \delta$ at adaptive stopping times without time union bounds. | [`NewST.lean`](JointRootCert/NewST.lean), [`NewMain.lean`](JointRootCert/NewMain.lean) | [`prop_main_summed_tails`](JointRootCert/Manuscript2.lean#L137), [`_violation`](JointRootCert/Manuscript2.lean#L163), [`_stopping`](JointRootCert/Manuscript2.lean#L180), [`_stopping_cond`](JointRootCert/Manuscript2.lean#L223) |
| **Theorem F.23** (cited §2.4, p. 90)<br>`thm:main-gap-exact` | Variance-sensitive exact certification ($\varepsilon=0$ included): $\delta$-safety ($\le\delta/15$), almost-sure return, and $\sum_i(s_i/g_i^2 + 1/g_i)\log(\cdots)$ cost uniform in $\varepsilon\le\Gamma_0$, including sequential execution. | [`FinalGap.lean`](JointRootCert/FinalGap.lean), [`SeqSched.lean`](JointRootCert/SeqSched.lean), [`SeqSchedb.lean`](JointRootCert/SeqSchedb.lean), [`SeqSched11.lean`](JointRootCert/SeqSched11.lean) | [`thm_main_gap_exact`](JointRootCert/Manuscript2.lean#L426), [`_bernoulli`](JointRootCert/Manuscript2.lean#L507), [`_sequential`](JointRootCert/Manuscript2.lean#L584), [`_returned`](JointRootCert/Manuscript2.lean#L699) |

---

### Explicit Lean 4 Statements of the Main-Text & Section 2 Pillar Theorems

Each snippet below shows the exact Lean 4 theorem name and formal conclusion proved in `JointRootCert.Manuscript` (click the header link for the complete elaborated signature with all universe/typeclass binders).

#### 1. Theorem 2.1 (`thm:bay-main-dual`, p. 3) — [`Manuscript.lean#L66-L142`](JointRootCert/Manuscript.lean#L66-L142)

```lean
-- Exact minimax certificate equivalence (no rank assumption on L):
theorem thm_bay_main_dual ... (hS : S.Nonempty) (hβ : 0 ≤ β) (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E) :
    (∀ θ ∈ ellipsoid m L β, regret S hS (env φ θ) ≤ ε) ↔
      0 ≤ ε ∧ ∀ z ∉ S, ∃ p ∈ simplex ↥S, ellObj φ S m L β z p ≤ ε

-- Exact sSup value identity:
theorem thm_bay_main_dual_value ... (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hβ : 0 ≤ β) :
    robustRegret S hS (env φ '' ellipsoid m L β) = max 0 (Sᶜ.sup' hSc (ellD φ S m L β))

-- Carathéodory sparse witness (at most rank(L) + 1 nonzero entries):
theorem thm_bay_main_dual_sparse ... (hS : S.Nonempty) (hβ : 0 ≤ β) (z : Z) :
    ∃ p ∈ simplex ↥S,
      IsLeast (ellObj φ S m L β z '' simplex ↥S) (ellObj φ S m L β z p) ∧
        Finset.card {y : ↥S | p y ≠ 0} ≤ Module.finrank ℝ ↥(LinearMap.range L) + 1
```

#### 2. Theorem 2.2 (`thm:t4-finite-sample`, p. 4) — [`Manuscript.lean#L165-L410`](JointRootCert/Manuscript.lean#L165-L410)

```lean
-- Pathwise termination, cumulative cost bound, and (ε, δ)-correctness for safeguarded CD-Joint:
theorem thm_t4_finite_sample ...
    (hβpos : ∀ t ω, 0 < β t ω) (hβmono : ∀ ω, Monotone (fun t => β t ω))
    (hcov : μ {ω | ∃ t, β t ω ^ 2 < (θs - m t ω) ⬝ᵥ (design lam φ (x · ω) t).mulVec (θs - m t ω)} ≤ ENNReal.ofReal δ)
    (hliminf : ∀ ω, Filter.liminf (fun t => ((β t ω ^ 2 * Real.log t / t : ℝ) : EReal)) Filter.atTop = 0)
    (hrun : ∀ ω, LiteralABC2.CDRun lam φ cost ι supp ε (x · ω) (m · ω) (β · ω)) :
    (∀ ω, CDCertified ... (cdStop ...) ∧
      ∑ t ∈ Finset.range (cdStop ...), cost (x t ω) ≤
        16 * cmax * (1 + Lsq / lam) * β (cdStop ... - 1) ω ^ 2 / ε ^ 2 *
          Real.log ((design lam φ (x · ω) (cdStop ...)).det / lam ^ Fintype.card n)) ∧
    (∀ ω, (∀ t, θs ∈ ellipsoid_t) → ∀ r, cdDualCert ... (supp r) → regret (supp r) (hne r) (φ ∘ ι ⬝ᵥ θs) ≤ ε) ∧
    μ {ω | ¬∀ r, cdDualCert ... (supp r) → regret (supp r) (hne r) (φ ∘ ι ⬝ᵥ θs) ≤ ε} ≤ ENNReal.ofReal δ
```
*Companions:* `thm_t4_finite_sample_gaussian` (discharges every measurability, coverage, and `liminf` hypothesis jointly for i.i.d. standard Gaussian noise with fixed tie-breaking) and `thm_t4_finite_sample_gate` (the $1/\gamma$ progress-retention / credit-gate clause).

#### 3. Theorem 2.3 (`thm:main-growing`, p. 5) — [`Manuscript2.lean#L932-L1020`](JointRootCert/Manuscript2.lean#L932-L1020)

```lean
-- Exponential discovery-complexity separation on depth-D shared binary-tree DAGs (2^D hidden leaves):
theorem thm_main_growing ... (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε < 75e-3) (hδ : 0 < δ) (hδ4 : δ ≤ 4) :
    -- Unique tree parent per hidden leaf, AND:
    -- (a) Any uniformly (ε, δ)-correct best-outcome policy discovers ≥ 2^D(1 - δ) - δ leaves
    --     (and performs ≥ half as many distinct expansions) in expectation on the base instance;
    -- (b) CloseGrow.certAlg performs exactly 2 root expansions and 2n ≤ 4 + (6400/49) σ² log(4/δ)
    --     measurements, certifies action 0 with probability ≥ 1 - δ on the family,
    --     and is δ-sound for arbitrary private-terminal means.
```

#### 4. Theorem 2.4 (`thm:main-df-lcv`, p. 6) — [`Manuscript2.lean#L262-L340`](JointRootCert/Manuscript2.lean#L262-L340)

```lean
-- Model-independent sequential survivor elimination (zero outsider Bonferroni split):
theorem thm_main_df_lcv ...
    (hvalid : ∀ j z B, MeasurableSet[𝒢 j] B → μ (B ∩ (null j z ∩ rej j z)) ≤ ENNReal.ofReal (α j) * μ B)
    (h0 : ∀ ω, surv 0 ω = (supp (act 0 ω))ᶜ)
    (hstep : ∀ j ω, surv (j + 1) ω = if act (j + 1) ω = act j ω then {z ∈ surv j ω | ω ∉ rej j z} else (supp (act (j + 1) ω))ᶜ)
    (hsum : ∑' j, ENNReal.ofReal (α j) ≤ ENNReal.ofReal δ) :
    μ (⋃ J, {ω | NewDF.Incorrect θ ε (supp (act J ω)) ∧ {z ∈ surv J ω | ω ∉ rej J z} = ∅}) ≤
      ENNReal.ofReal δ
```
*Companion:* `thm_main_df_lcv_concrete` discharges `hvalid` for a predictable per-outsider choice among the Hoeffding, empirical-Bernstein, and linear-tilt KL tests (`thm:df-lcv-bounds`) on fresh bounded $[0,1]$ observation blocks.

#### 5. Theorem C.7 (`thm:unbounded-mixture-separation` / `prop:main-mixture-separation`, cited §2.2, p. 44) — [`Manuscript2.lean#L82-L113`](JointRootCert/Manuscript2.lean#L82-L113)

```lean
-- Unbounded mixture vs. singleton separation under identical exact ellipsoidal stopping:
theorem prop_main_mixture_separation {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ Cδ C' c Hδ, Cδ < ⊤ ∧ 0 < C' ∧ 0 < c ∧
      ∀ (R q : ℕ), 2 ≤ R → 2 ≤ q →
        -- Both dictionary policies have measurable stopping times and are uniformly δ-correct on the unit ball:
        (∀ θ0 θ1, θ0 ^ 2 + θ1 ^ 2 ≤ 1 → ∀ hrR ∈ ({hmixR (1 / R), hsingR} : Set _),
          Measurable (τd (1 / R) δ q hrR θ0 θ1) ∧
            NewF4.μ {ω | ∃ t, wrongCert (1 / R) δ q hrR θ0 θ1 t ω} ≤ ENNReal.ofReal δ) ∧
        -- At θ = 0, E₀[τ_mix] ≤ C_δ = O_δ(1), while E₀[τ_sing] = Θ_δ(H log(eH)) for H = min(R, q):
        ∫⁻ ω, (τd (1 / R) δ q (hmixR (1 / R)) 0 0 ω : ENNReal) ∂NewF4.μ ≤ Cδ ∧
        ∫⁻ ω, (τd (1 / R) δ q hsingR 0 0 ω : ENNReal) ∂NewF4.μ ≤
          ENNReal.ofReal (C' * (min R q * Real.log (Real.exp 1 * min R q))) ∧
        (Hδ ≤ min R q →
          ENNReal.ofReal (c * (min R q * Real.log (Real.exp 1 * min R q))) ≤
            ∫⁻ ω, (τd (1 / R) δ q hsingR 0 0 ω : ENNReal) ∂NewF4.μ)
```

#### 6. Theorem D.2 (`thm:growing-cancellation` / `prop:main-frontier-soundness`, cited §2.3, p. 48) — [`Manuscript2.lean#L833-L902`](JointRootCert/Manuscript2.lean#L833-L902)

```lean
-- Sound shared-frontier regret bound on any revealed prefix P of implicit DAG G:
theorem prop_main_frontier_soundness ...
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hθ : θs ∈ Θ) (hμ : ∀ z, μ z = ev θs (φ z) + δs z)
    (hsound : ∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v) :
    (NewGrow.trueRegret G μ a hZ hS : EReal) ≤ CloseGrow.growRegretMain P ev Θ φ Φ ξ a

-- Monotonicity under one canonical expansion with nested envelopes:
theorem prop_main_frontier_soundness_mono ...
    (hnest : ∀ u, G.edge v u → u ∉ P.Vt → Φ u ⊆ Φ v ∧ ξ u ≤ ξ v) :
    CloseGrow.growRegretMain (P.expand v hv hnt) ev Θ φ Φ ξ a ≤ CloseGrow.growRegretMain P ev Θ φ Φ ξ a
```

#### 7. Theorem E.1 (`thm:summed-tail-qp` / `prop:main-summed-tails`, cited §2.4, p. 61) — [`Manuscript2.lean#L137-L235`](JointRootCert/Manuscript2.lean#L137-L235)

```lean
-- Decision-local posterior violation bound (only Gaussian marginal of each witness contrast needed):
theorem prop_main_summed_tails ... (hG : ∀ z ∈ O, Measure.map (wit z (p z) ⬝ᵥ ·) ν = gaussianReal ...) :
    ν (NewST.exceedSet O S ε) ≤ min 1 (ENNReal.ofReal (NewST.Qsum O ε m Sig p))

-- Adaptive stopping-time preservation without any union bound over times:
theorem prop_main_summed_tails_stopping ...
    (hstop : ∀ t ω, τ ω = t → NewST.Qsum (O (ahat t ω)) ε (mean t ω) (Sig t ω) (p t ω (ahat t ω)) ≤ δ) :
    P {ω | ∃ t, τ ω = t ∧ μ ω ∈ NewST.exceedSet (O (ahat t ω)) (S (ahat t ω)) ε} ≤
      ENNReal.ofReal δ * P {ω | τ ω ≠ ⊤}

-- Conditional error given return:
theorem prop_main_summed_tails_stopping_cond ... (h : P E ≤ ENNReal.ofReal δ * P R) :
    P[E | R] ≤ ENNReal.ofReal δ
```

#### 8. Theorem F.23 (`thm:main-gap-exact`, cited §2.4, p. 90) — [`Manuscript2.lean#L426-L809`](JointRootCert/Manuscript2.lean#L426-L809)

```lean
-- Four-clause variance-sensitive exact certification (including ε = 0 and uniform bound for ε ≤ Γ₀):
theorem thm_main_gap_exact ... (hK2 : 2 ≤ K) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    -- (1) δ-safety (error ≤ δ/15 < δ)
    (μ {ω | ∃ h, Entered ... h ∧ ∃ m ≤ h, NoRet ... m ∧ ∃ a, Passes ... a ∧ ¬Correct F ε θ a} ≤ ENNReal.ofReal (δ / 15) ∧ δ / 15 < δ) ∧
    -- (2) Exact certification at ε = 0 (without resolving retained ties)
    (ε = 0 → μ {ω | ... ∧ ¬∃ y ∈ F.S a, θ y = thetaStar θ} ≤ ENNReal.ofReal (δ / 15)) ∧
    -- (3) Almost-sure return & explicit variance-sensitive expected observation bound when G_sep > 0
    (0 < Gsep F ε θ → μ (⋂ h, EntSet ... h) = 0 ∧
      ∫⁻ ω, (Ninit + totalCalls ω) ∂μ ≤ ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
        ∑ i, (s i / gI i ^ 2 + 1 / gI i) * (1 + Real.log (gI i / Gsep F ε θ)) * (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)))) ∧
    -- (4) ε-free bound uniform over all ε ≤ Γ₀ when Γ₀ > 0
    (0 < Gam0 F θ → ε ≤ Gam0 F θ → ∫⁻ ω, (Ninit + totalCalls ω) ∂μ ≤ ENNReal.ofReal (Ninit + ... Gam0 ...))
```
*Companions:* `thm_main_gap_exact_bernoulli` (product Bernoulli space, no observation-contract hypotheses), `thm_main_gap_exact_sequential` / `_driven` / `_streams_sequential` (state-machine sequential execution counting sequential observations), and `thm_main_gap_exact_returned` / `_returned_sequential` (safety directly on the action output by the sequential run).

---

## Part 3 — Supplementary Appendices Coverage (Appendices A–S)

All **142 supplementary numbered results** live in the 11 theory appendices (Appendices A–F and N–R; Appendices G–M and S are experimental/benchmark appendices with 0 formal theorem environments). See **[`RESULTS_INDEX.md`](RESULTS_INDEX.md)** for the complete 146-row theorem-by-theorem mapping in exact manuscript order.

| Appendix | Title | Results | Status | Primary Lean Modules |
| :--- | :--- | :---: | :--- | :--- |
| **Main Text** | Decision-Aware Experimental Design on Search Graphs (§2, pp. 3–6) | **4** | 4 proved | `Ellipsoid`, `Sparse`, `LiteralF1/G3`, `FinalGrow`, `NewDF/CloseDF` |
| **App. A** | Mathematical Foundations of Joint Root Certification (pp. 22–25) | **5** | 5 proved | `JointSet`, `Rectangular`, `FeatureHull`, `NewMain`, `LiteralABC` |
| **App. B** | Decision-Directed Experimental Design (pp. 26–38) | **10** | 10 proved | `ActiveWidth`, `ActiveBounds`, `Restart`, `Assembly`, `Completions2`, `NewMA`, `CloseMA`, `FinalDF` |
| **App. C** | Mixture Witnesses and Acquisition Complexity (pp. 39–46) | **8** | 7 proved, 1 partial | `NewMA`, `NewF4`, `CloseF4` |
| **App. D** | Decision-Directed Discovery in Growing Search Graphs (pp. 47–59) | **9** | 9 proved | `NewGrow`, `CloseGrow`, `FinalGrow`, `FinalJLB`, `FinalHybrid`, `CloseST`, `FinalST` |
| **App. E** | Decision-Local Statistical Certification (pp. 60–69) | **9** | 8 proved, 1 partial | `SelfNormalized`, `Coverage`, `EmpiricalBernstein`, `NewST`, `NewDF`, `CloseDF`, `FinalDF` |
| **App. F** | Instance-Dependent Certification Complexity (pp. 70–95) | **30** | 30 proved | `NewDFb`, `NewC10`, `CloseC10`, `NewC12`, `CloseC12`, `CloseGap`, `FinalC11`, `FinalGap`, `SeqSched*` |
| **App. N** | Information-Theoretic Limits and Optimal Allocation (pp. 175–203) | **24** | 24 proved | `BernoulliInfo/Limit/Upper`, `GaussianInfo/Finite/Upper/Tracking`, `UnknownVariance*`, `Discovery`, `GenKL`, `FinalDFLB`, `Randomised*` |
| **App. O** | Certification Along Prescribed Search Trajectories (pp. 204–221) | **19** | 19 proved | `PassiveRetirement`, `RootPUCT`, `RecursivePUCT`, `MonitorWork`, `UCTWork`, `FunnelUCT`, `ParityGrid`, `CoreCovers` |
| **App. P** | Structural and Intrinsic-Information Certificates (pp. 222–240) | **19** | 16 proved, 3 partial | `NewST`, `CloseST`, `FinalST`, `NewV13b`, `NewV13e`, `CloseV13`, `FinalV13` |
| **App. Q** | Extensions and Scope Boundaries (pp. 241–244) | **2** | 2 proved | `NewGrow`, `NewMain` |
| **App. R** | Computational Algorithms and Numerical Certification (pp. 245–249) | **7** | 7 proved | `Representation`, `CostModel`, `CostEngines`, `HeapImpl`, `DagRetire`, `RunMerge`, `EngineFinal`, `RetireFinal`, `DualCoverFinal` |
| **Total** | **Main Text + All Appendices** | **146** | **141 proved, 5 partial, 0 open** | **141 modules (`177,678` LOC, `6,698` lemmas, `459` index theorems)** |

### Scope of the 5 `partial` Results (Zero Open Mathematics)

All mathematical claims across all 146 numbered results are proved. The 5 results marked `partial` omit strictly non-mathematical, qualitative, or machine-model clauses:

1. **`prop:f5-production-audit` (App. C):** Both the $\Omega(R^2)$ terminal-only lower bound and the positive-probability safeguard discrepancy are proved in full; only the prose claims about Python source files (`dagcert/acquisition.py`, `dagcert/adaptive_ma.py`) cannot be formalized in Lean.
2. **`thm:projected-score-nuisance` (App. E):** Part (a) (projected-score coverage and exact support) and the formal identities of (b) (nuisance floor, Schur block inverse, $\delta/2+\delta/2$ hybrid union) are proved; only qualitative prose remarks in (b) and a code reference are omitted.
3. **`v13-b-termination` (App. P):** Correctness, cost bound, sample bound, termination, and $\delta$-correctness are proved in contract and run-level forms; only the finite-work and rational-arithmetic implementation contracts are outside Lean.
4. **`v13-e-boxes` (App. P):** The Gaussian box bracket, width bound, and attainability of arbitrary rational precision with $N^k$ boxes are proved; only the $O(MkN^k)$ operation count and a validated scalar quadrature routine are omitted.
5. **`thm:factor-frontier` (App. P):** Exactness of the conditional diagram, transition-count cardinality, factor box bracket, width bound, attainability, and bin-mass enclosure propagation are proved; only the $O(\mathcal{L}+m)$ operation count and validated box-mass quadrature are omitted.

---

## Modelling Conventions & Audit Provenance

- **Supports & environments:** A root action is represented by its nonempty support `S : Finset Z` over a finite nonempty terminal type `Z`; an environment is a function `f : Z → ℝ`. Worst-case regret over `C` is formalized both as a certification equivalence (`∀ f ∈ C, regret S f ≤ ε ↔ …`) and as an exact `sSup` value where the supremum exists.
- **Ellipsoids:** Modeled as `m + L(B₂(β))` for an arbitrary linear map `L : F →ₗ[ℝ] E` between finite-dimensional real inner-product spaces (`Lᵀ` is `LinearMap.adjoint L`), requiring no rank or nonsingularity assumption.
- **Algorithms & tie-breaking:** Adaptive procedures are modeled via run/step predicates (or explicit state machines in `SeqSched*.lean`) so theorems hold under every tie-breaking rule, paired with explicit measurable realizations (e.g., `LiteralG3`, `FinalDF`, `FinalGap`) proving non-vacuity.
- **Probabilities & asymptotics:** Probabilistic statements hold on arbitrary probability spaces carrying the reward tapes (with concrete product-space instances discharged separately). Asymptotic claims ($O$, $\Theta$, $\widetilde O$) are proved as explicit two-sided inequalities with named constants.
- **Running-time claims:** Formalized in an explicit step-counting model ([`CostModel.lean`](JointRootCert/CostModel.lean)) returning `(result, work)`, backed by the implemented indexed binary max-heap ([`HeapImpl.lean`](JointRootCert/HeapImpl.lean)) with proved $O(\log m)$ update cost.
- **Audit provenance:** During formalization, Lean uncovered implicit side conditions and 28 statement-level issues in earlier drafts (recorded historically in [`AUDIT_ROUND3.md`](AUDIT_ROUND3.md)). All mathematical corrections were incorporated into the finalized 257-page manuscript on 2026-11-30; [`RESULTS_INDEX.md`](RESULTS_INDEX.md) reflects the synchronized status against the finalized manuscript.
