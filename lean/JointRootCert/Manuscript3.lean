/-
Joint Root Certification: reviewer-facing index of the numbered results of the manuscript,
part 3: "Statistical Validity and Model Misspecification" (Theorem D.4 to Proposition D.40) and
Proposition E.6 of "Information-Theoretic Limits".
-/
import JointRootCert

/-!
# Index of the manuscript's numbered results, part 3

One section per numbered result of `manuscript/joint_cert_manuscript.tex`, in the order of the
LaTeX source, for the 37 results `thm:df-lcv-bounds` to `prop:v8-schur` and `prop:df-lower-bound`.
The conventions are those of `JointRootCert/Manuscript.lean`. Numbers (Theorem D.4, ...) were
computed from the LaTeX source (sections and the shared theorem counter), not read from a compiled
`.aux` file.

Each section contains

* a main theorem named after the LaTeX label (`thm:c13-total` becomes `thm_c13_total`), whose doc
  comment gives the manuscript statement in words (notation paraphrased), the Lean theorem it
  restates, the modelling notes, and, where the printed statement is false or needs a hypothesis it
  does not state, what was corrected or added;
* companion theorems (suffixed names) for the other clauses of the statement, for corrected or
  alternative forms, for the sequential-experiment forms, and for instances showing that the
  hypotheses can be met.

Every theorem here restates, in full, the statement of the Lean theorem it cites and is proved by
applying that theorem to the hypotheses. Lean therefore checks that each statement printed in this
file is the cited theorem's statement (up to definitional unfolding); nothing new is proved here.
The statements were produced by printing the elaborated types of the cited theorems and checking
that they elaborate back to the same propositions. Where the default printing does not elaborate,
the sub-σ-algebra of `Measurable`/`MeasurableSet` is written explicitly (`Measurable[ℱ 0] f`), a
few statements are printed with explicit numeral or binder types, and four are stated under
`open Classical in` because the cited theorem builds a `Finset` or an `if` with classical
decidability.

For the gap-exact policies (`thm:c11-total`, `thm:c12-*`, `thm:c13-*`) the main theorem is the one
on a table of potential observations and the companions named `*_sequential*`, `*_driven` are the
theorems for the sequential experiment.

Definitions used in the statements live in the cited files; the status of every result, with the
manuscript issues found, is in `lean/AUDIT_ROUND3.md`.
-/

universe u u_1 u_2 u_3 u_4 u_5

-- The statements are printed from elaborated types, which keep the names of bound variables
-- that the statement does not use.
set_option linter.unusedVariables false

-- Notation used by the printed statements (`ℝ≥0∞`, `μ[f|m]`, `∂μ`, `=ᵐ[μ]`, `Measurable[m]`, `ᵀ`).
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Matrix Topology

namespace JointRootCert.Manuscript

/-! ### `thm:df-lcv-bounds`: Theorem D.4 (Exact finite-sample distribution-free weighted-contrast bounds on [0, 1]) -/

/-- **Theorem D.4** `thm:df-lcv-bounds`: Exact finite-sample distribution-free weighted-contrast bounds on [0, 1].

Manuscript: Fix an epoch j, a contrast g_z = e_z − Σ_{y∈S_j} p_{z,y} e_y measurable in the
planning history, positive integer counts n_x on supp(g_z), and fresh conditionally independent
observations Y_{x,r} ∈ [0,1] with conditional mean μ_x. Write d̂_z = Σ_x g_{z,x} Ȳ_x, v_z = Σ_x
g_{z,x}²/n_x, and w_{x,r} = g_{z,x}/n_x. For every α ∈ (0,1), each of the following tests rejects
H_{0,z} with conditional probability at most α whenever g_zᵀμ ≥ ε. (a) Weighted Hoeffding: reject
when d̂_z + √((v_z/2) log(1/α)) ≤ ε. (b) Asymmetric predictable empirical Bernstein: order the N
fresh draws, let μ̂_{t−1} ∈ [0,1] be any predictable estimator with envelope b_t = 1 − μ̂_{t−1}
(w_t > 0) or μ̂_{t−1} (w_t < 0), b_t ≤ b̄; for a history-measurable mixture (π_k, η_k), Σ_k π_k =
1, 0 < η_k < 1/max_x(|w_x| b̄_x), and ψ_E(u) = −log(1−u) − u, reject when d̂_z + min_k [log(1/(π_k
α)) + Σ_t ψ_E(η_k|w_t|b_t)/b_t² · (Y_t − μ̂_{t−1})²]/η_k ≤ ε. (c) Linear-tilt Bernoulli-MGF /
dual-KL e-value: for a history-measurable mixture (π_k, η_k), η_k > 0, with Ψ_z(η) = sup{Σ_x n_x
log(1 − ν_x + ν_x e^{−η w_x}) : ν ∈ [0,1]^M, g_zᵀν ≥ ε} (whose 1-D KKT dual ν*_x(τ) =
clip_{[0,1]}(−n_x/(τ g_{z,x}) − 1/(e^{−η w_x} − 1)) gives an upper enclosure Ψ̄_z(η) ≥ Ψ_z(η) at
any τ ≥ 0), the statistic E_z^{KL} = Σ_k π_k exp(−η_k d̂_z − Ψ̄_z(η_k)) has conditional
expectation at most 1 under H_{0,z}, so rejecting when E_z^{KL} ≥ 1/α has error at most α.

Lean: `NewDF.df_lcv_hoeffding` (`JointRootCert/NewDF.lean`). The block is the martingale contract
`NewDF.Contract` (bounded observations with fixed conditional means; conditional independence is
not needed), and conditional statements are in integrated form: for every event A of the planning
history `ℱ 0`, P(A ∩ {H₀ holds, reject}) ≤ α P(A). The main statement is (a); (b), (c) and the
closed form of (c) are the companions. Hypotheses the text needs but does not state: in (a) v_z >
0; in (b) b_t > 0 on the used observations (the text allows 0/0) and π_k > 0 (Σ π ≤ 1 suffices);
in (c) the closed form ν*(τ) requires τ > 0 (the text says τ ≥ 0, where the formula is undefined),
so (c) is proved in that corrected form. -/
theorem thm_df_lcv_bounds
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {θ : ι → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hC : NewDF.Contract μ ℱ Y θ I N)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {g : Ω → ι → ℝ}
    (hg : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => g ω i)
    (hpos : ∀ (ω : Ω) (i : ι), g ω i ≠ 0 → 0 < NewDF.cnt (I ω) (N ω) i)
    {α : ℝ}
    {ε : ℝ}
    (hα0 : 0 < α)
    (hα1 : α < 1)
    {A : Set Ω}
    (hA : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] A)
    (hv : ∀ ω ∈ A, 0 < NewDF.vproxy (g ω) (NewDF.cnt (I ω) (N ω))) :
      (μ : Set Ω → ℝ≥0∞)
          (A ∩
            {ω |
              ε ≤ ∑ i, g ω i * θ i ∧
                (NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) +
                    √(NewDF.vproxy (g ω) (NewDF.cnt (I ω) (N ω)) / 2 * Real.log (1 / α)) ≤
                  ε}) ≤
        ENNReal.ofReal α * (μ : Set Ω → ℝ≥0∞) A :=
  @NewDF.df_lcv_hoeffding Ω m0 μ ι _ _ ℱ Y θ I N _ hC hθ g hg hpos α ε hα0 hα1 A hA hv

/-- Companion to Theorem D.4 `thm:df-lcv-bounds`: clause (b), the asymmetric predictable
empirical-Bernstein test (with b_t > 0, π_k > 0). Lean: `NewDF.df_lcv_emp_bernstein`
(`JointRootCert/NewDF.lean`). -/
theorem thm_df_lcv_bounds_emp_bernstein
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {θ : ι → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hC : NewDF.Contract μ ℱ Y θ I N)
    {g : Ω → ι → ℝ}
    (hg : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => g ω i)
    (hpos : ∀ (ω : Ω) (i : ι), g ω i ≠ 0 → 0 < NewDF.cnt (I ω) (N ω) i)
    {muh : ℕ → Ω → ℝ}
    (hmuhm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (muh t))
    (hmuh : ∀ (t : ℕ) (ω : Ω), muh t ω ∈ Set.Icc 0 1)
    {κ : Type u_3}
    [Fintype κ]
    [Nonempty κ]
    {π : κ → Ω → ℝ}
    {η : κ → Ω → ℝ}
    (hπm : ∀ (k : κ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] (π k))
    (hηm : ∀ (k : κ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] (η k))
    (hπ0 : ∀ (k : κ) (ω : Ω), 0 < π k ω)
    (hπ1 : ∀ (ω : Ω), ∑ k, π k ω ≤ 1)
    (hη0 : ∀ (k : κ) (ω : Ω), 0 < η k ω)
    (hb : ∀ (t : ℕ) (ω : Ω),
  t < N ω → NewDF.wgt (g ω) (I ω) (N ω) t ≠ 0 → 0 < NewDF.ebEnv (NewDF.wgt (g ω) (I ω) (N ω) t) (muh t ω))
    (hlam : ∀ (k : κ) (t : ℕ) (ω : Ω),
  t < N ω →
    NewDF.wgt (g ω) (I ω) (N ω) t ≠ 0 →
      η k ω * |NewDF.wgt (g ω) (I ω) (N ω) t| * NewDF.ebEnv (NewDF.wgt (g ω) (I ω) (N ω) t) (muh t ω) < 1)
    {α : ℝ}
    {ε : ℝ}
    (hα : 0 < α)
    {A : Set Ω}
    (hA : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] A) :
      (μ : Set Ω → ℝ≥0∞)
          (A ∩
            {ω |
              ε ≤ ∑ i, g ω i * θ i ∧
                ((NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) +
                    Finset.univ.inf' Finset.univ_nonempty fun k =>
                      (Real.log (1 / (π k ω * α)) +
                          NewDF.ebVarSum (NewDF.wgt (g ω) (I ω) (N ω)) (fun t => muh t ω) (fun t => Y t ω) (N ω) (η k ω)) /
                        η k ω) ≤
                  ε}) ≤
        ENNReal.ofReal α * (μ : Set Ω → ℝ≥0∞) A :=
  @NewDF.df_lcv_emp_bernstein Ω m0 μ ι _ _ ℱ Y θ I N _ hC g hg hpos muh hmuhm hmuh κ _ _ π η hπm hηm hπ0 hπ1 hη0 hb hlam α ε hα A hA

/-- Companion to Theorem D.4 `thm:df-lcv-bounds`: clause (c), the linear-tilt e-value for any
history-measurable upper enclosures Ψ̄ ≥ Ψ_z: conditional expectation at most 1 on the null, and
level α of the test. Lean: `NewDF.df_lcv_linear_kl` (`JointRootCert/NewDF.lean`). -/
theorem thm_df_lcv_bounds_linear_kl
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {θ : ι → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hC : NewDF.Contract μ ℱ Y θ I N)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {g : Ω → ι → ℝ}
    (hg : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => g ω i)
    (hpos : ∀ (ω : Ω) (i : ι), g ω i ≠ 0 → 0 < NewDF.cnt (I ω) (N ω) i)
    {κ : Type u_3}
    [Fintype κ]
    {π : κ → Ω → ℝ}
    {η : κ → Ω → ℝ}
    {Ψbar : κ → Ω → ℝ}
    (hπm : ∀ (k : κ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] (π k))
    (hηm : ∀ (k : κ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] (η k))
    (hπ0 : ∀ (k : κ) (ω : Ω), 0 ≤ π k ω)
    (hπ1 : ∀ (ω : Ω), ∑ k, π k ω ≤ 1)
    {ε : ℝ}
    (hΨ : ∀ (k : κ) (ω : Ω) (ν : ι → ℝ),
  (∀ (x : ι), ν x ∈ Set.Icc 0 1) → ε ≤ ∑ x, g ω x * ν x → NewDF.klObj (g ω) (NewDF.cnt (I ω) (N ω)) (η k ω) ν ≤ Ψbar k ω)
    {A : Set Ω}
    (hA : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] A) :
      ∫⁻ (ω : Ω) in A ∩ {ω | ε ≤ ∑ i, g ω i * θ i},
            ENNReal.ofReal (∑ k, π k ω * Real.exp ((-η k ω * NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) - Ψbar k ω)) ∂μ ≤
          (μ : Set Ω → ℝ≥0∞) (A ∩ {ω | ε ≤ ∑ i, g ω i * θ i}) ∧
        ∀ (α : ℝ),
          0 < α →
            (μ : Set Ω → ℝ≥0∞)
                (A ∩
                  {ω |
                    ε ≤ ∑ i, g ω i * θ i ∧
                      1 / α ≤ ∑ k, π k ω * Real.exp ((-η k ω * NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) - Ψbar k ω)}) ≤
              ENNReal.ofReal α * (μ : Set Ω → ℝ≥0∞) A :=
  @NewDF.df_lcv_linear_kl Ω m0 μ ι _ _ ℱ Y θ I N _ hC hθ g hg hpos κ _ π η Ψbar hπm hηm hπ0 hπ1 ε hΨ A hA

/-- Companion to Theorem D.4 `thm:df-lcv-bounds`: clause (c), the closed form: for η > 0 and τ > 0 the
clipped KKT point ν*(τ) maximises the box-constrained Lagrangian. Lean: `CloseDF.nuStar_maximizes`
(`JointRootCert/CloseDF.lean`). -/
theorem thm_df_lcv_bounds_nuStar
    {ι : Type u_1}
    [Fintype ι]
    {g : ι → ℝ}
    {n : ι → ℕ}
    {η : ℝ}
    {τ : ℝ}
    (ε : ℝ)
    (hη : 0 < η)
    (hτ : 0 < τ)
    (hn : ∀ (x : ι), g x ≠ 0 → 0 < n x)
    (ν : ι → ℝ)
    (hν : ∀ (x : ι), ν x ∈ Set.Icc 0 1) :
      NewDF.klObj g n η ν + τ * (∑ x, g x * ν x - ε) ≤
        NewDF.klObj g n η (CloseDF.nuStar g n η τ) + τ * (∑ x, g x * CloseDF.nuStar g n η τ x - ε) :=
  @CloseDF.nuStar_maximizes ι _ g n η τ ε hη hτ hn ν hν

/-- Companion to Theorem D.4 `thm:df-lcv-bounds`: clause (c): the dual value `dualPsi` is the maximum
of the box Lagrangian over [0,1]^M. Lean: `CloseDF.dualPsi_isGreatest`
(`JointRootCert/CloseDF.lean`). -/
theorem thm_df_lcv_bounds_dualPsi
    {ι : Type u_1}
    [Fintype ι]
    {g : ι → ℝ}
    {n : ι → ℕ}
    {η : ℝ}
    {τ : ℝ}
    (ε : ℝ)
    (hη : 0 < η)
    (hτ : 0 < τ)
    (hn : ∀ (x : ι), g x ≠ 0 → 0 < n x) :
      IsGreatest {L | ∃ ν, (∀ (x : ι), ν x ∈ Set.Icc 0 1) ∧ L = NewDF.klObj g n η ν + τ * (∑ x, g x * ν x - ε)}
        (CloseDF.dualPsi g n η ε τ) :=
  @CloseDF.dualPsi_isGreatest ι _ g n η τ ε hη hτ hn

/-- Companion to Theorem D.4 `thm:df-lcv-bounds`: clause (c): for every τ > 0 the dual value at ν*(τ)
is an upper enclosure of the null supremum Ψ_z(η), which is the hypothesis on Ψ̄ of the
linear-tilt companion. Lean: `CloseDF.linear_kl_dual_closed_form` (`JointRootCert/CloseDF.lean`). -/
theorem thm_df_lcv_bounds_dual_closed_form
    {ι : Type u_1}
    [Fintype ι]
    {g : ι → ℝ}
    {n : ι → ℕ}
    {η : ℝ}
    {ε : ℝ}
    {τ : ℝ}
    (hη : 0 < η)
    (hτ : 0 < τ)
    (hn : ∀ (x : ι), g x ≠ 0 → 0 < n x)
    (ν : ι → ℝ)
    (hν : ∀ (x : ι), ν x ∈ Set.Icc 0 1)
    (hnull : ε ≤ ∑ x, g x * ν x) :
      NewDF.klObj g n η ν ≤ CloseDF.dualPsi g n η ε τ :=
  @CloseDF.linear_kl_dual_closed_form ι _ g n η ε τ hη hτ hn ν hν hnull

/-! ### `thm:df-lcv-se-safety`: Theorem D.5 (Multi-Epoch Survivor-Elimination DF-LCV-SE safety with zero outsider multiplicity) -/

open Classical in
/-- **Theorem D.5** `thm:df-lcv-se-safety`: Multi-Epoch Survivor-Elimination DF-LCV-SE safety with zero outsider multiplicity.

Manuscript: Let Σ_{j≥1} α_j ≤ δ. At epoch j, conditionally on the history (pilot plus all prior
validation blocks, freely reused): (i) either retain a_j = a_{j−1} with the surviving uncertified
outsiders F_{j−1} ⊆ S(a_j)^c, or switch to a new candidate and reset F_{j−1} := S(a_j)^c (F_0 :=
S(a_1)^c); (ii) choose mixtures p_{j,z} ∈ Δ(S(a_j)), counts n_{j,x} and a predictable per-outsider
test T_{j,z} ∈ {hoeffding, emp_bernstein, linear_kl} for every z ∈ F_{j−1}, draw fresh independent
validation observations and eliminate every outsider passing at level α_j: F_j := {z ∈ F_{j−1} :
T_{j,z} does not reject H_{0,z}}; (iii) stop and certify a_j iff F_j = ∅. Then for every fixed μ ∈
[0,1]^M and arbitrary GP misspecification, P(ever certify an ε-incorrect action) ≤ Σ_j α_j ≤ δ,
with no Bonferroni division by |S(a)^c| and no mixture penalty for the predictable per-outsider
test selection.

Lean: `CloseDF.df_lcv_se_safety_concrete` (`JointRootCert/CloseDF.lean`). Epochs are indexed from
0; epoch j has a validation block `(ℱ j, Y j, I j, N j)` satisfying `NewDF.Contract`, and its
planning history is `ℱ j 0`. The three tests are those of Theorem D.4 with the hypotheses recorded
there (b_t > 0 and η_k|w_t|b_t < 1 on the survivors for which (b) is selected; enclosures Ψ̄ ≥ Ψ_z
on those for which (c) is selected). The Finset of survivors uses classical decidability.
Companions: the abstract form in which the conditional level of each test is a hypothesis, the
selection lemma, and an instance with every hypothesis discharged. -/
theorem thm_df_lcv_se_safety
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (surv : ℕ → Ω → Finset ι)
    (hsurv : ∀ (j : ℕ) (z : ι), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | z ∈ surv j ω})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∈ surv j ω, NewDF.IsMix (supp (act j ω)) (p j ω z))
    (hpos : ∀ (j : ℕ) (ω : Ω), ∀ z ∈ surv j ω, ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < NewDF.cnt (I j ω) (N j ω) i)
    (sel : ℕ → ι → Ω → CloseDF.TestKind)
    (hsel : ∀ (j : ℕ) (z : ι) (k : CloseDF.TestKind), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | sel j z ω = k})
    (α : ℕ → ℝ)
    (hα : ∀ (j : ℕ), 0 < α j)
    (muh : ℕ → ι → ℕ → Ω → ℝ)
    (hmuhm : ∀ (j : ℕ) (z : ι) (t : ℕ), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) t] (muh j z t))
    (hmuh : ∀ (j : ℕ) (z : ι) (t : ℕ) (ω : Ω), muh j z t ω ∈ Set.Icc 0 1)
    {κE : Type u_4}
    [Fintype κE]
    [Nonempty κE]
    (πE : ℕ → ι → κE → Ω → ℝ)
    (ηE : ℕ → ι → κE → Ω → ℝ)
    (hπEm : ∀ (j : ℕ) (z : ι) (k : κE), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (πE j z k))
    (hηEm : ∀ (j : ℕ) (z : ι) (k : κE), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (ηE j z k))
    (hπE0 : ∀ (j : ℕ) (z : ι) (k : κE) (ω : Ω), 0 < πE j z k ω)
    (hπE1 : ∀ (j : ℕ) (z : ι) (ω : Ω), ∑ k, πE j z k ω ≤ 1)
    (hηE0 : ∀ (j : ℕ) (z : ι) (k : κE) (ω : Ω), 0 < ηE j z k ω)
    (hb : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∈ surv j ω,
    sel j z ω = CloseDF.TestKind.empBernstein →
      ∀ t < N j ω,
        NewDF.wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t ≠ 0 →
          0 < NewDF.ebEnv (NewDF.wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t) (muh j z t ω))
    (hlam : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∈ surv j ω,
    sel j z ω = CloseDF.TestKind.empBernstein →
      ∀ (k : κE),
        ∀ t < N j ω,
          NewDF.wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t ≠ 0 →
            ηE j z k ω * |NewDF.wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t| *
                NewDF.ebEnv (NewDF.wgt (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) t) (muh j z t ω) <
              1)
    {κK : Type u_5}
    [Fintype κK]
    (πK : ℕ → ι → κK → Ω → ℝ)
    (ηK : ℕ → ι → κK → Ω → ℝ)
    (ΨK : ℕ → ι → κK → Ω → ℝ)
    (hπKm : ∀ (j : ℕ) (z : ι) (k : κK), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (πK j z k))
    (hηKm : ∀ (j : ℕ) (z : ι) (k : κK), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (ηK j z k))
    (hπK0 : ∀ (j : ℕ) (z : ι) (k : κK) (ω : Ω), 0 ≤ πK j z k ω)
    (hπK1 : ∀ (j : ℕ) (z : ι) (ω : Ω), ∑ k, πK j z k ω ≤ 1)
    (hΨ : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∈ surv j ω,
    sel j z ω = CloseDF.TestKind.linearKL →
      ∀ (k : κK) (ν : ι → ℝ),
        (∀ (x : ι), ν x ∈ Set.Icc 0 1) →
          ε ≤ ∑ x, NewDF.contrast (p j ω z) z x * ν x →
            NewDF.klObj (NewDF.contrast (p j ω z) z) (NewDF.cnt (I j ω) (N j ω)) (ηK j z k ω) ν ≤ ΨK j z k ω)
    (h0 : ∀ (ω : Ω), surv 0 ω = (supp (act 0 ω))ᶜ)
    (hstep : ∀ (j : ℕ) (ω : Ω),
  surv (j + 1) ω =
    if act (j + 1) ω = act j ω then {z ∈ surv j ω | ¬CloseDF.seRej sel p I N Y α ε muh πE ηE πK ηK ΨK j z ω}
    else (supp (act (j + 1) ω))ᶜ)
    {δ : ℝ}
    (hsum : ∑' (j : ℕ), ENNReal.ofReal (α j) ≤ ENNReal.ofReal δ) :
      (μ : Set Ω → ℝ≥0∞)
          (⋃ J,
            {ω |
              NewDF.Incorrect θ ε (supp (act J ω)) ∧
                {z ∈ surv J ω | ¬CloseDF.seRej sel p I N Y α ε muh πE ηE πK ηK ΨK J z ω} = ∅}) ≤
        ENNReal.ofReal δ :=
  @CloseDF.df_lcv_se_safety_concrete Ω m0 μ ι _ _ _ A _ supp θ hθ ε hε ℱ Y I N hC act hact surv hsurv p hp hmix hpos sel hsel α hα muh hmuhm hmuh κE _ _ πE ηE hπEm hηEm hπE0 hπE1 hηE0 hb hlam κK _ πK ηK ΨK hπKm hηKm hπK0 hπK1 hΨ h0 hstep δ hsum

open Classical in
/-- Companion to Theorem D.5 `thm:df-lcv-se-safety`: the same conclusion from the conditional level of
each single test (hypothesis `hvalid`), for arbitrary rejection events. Lean:
`NewDF.df_lcv_se_safety` (`JointRootCert/NewDF.lean`). -/
theorem thm_df_lcv_se_safety_abstract
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (𝒢 : ℕ → MeasurableSpace Ω)
    (h𝒢 : ∀ (j : ℕ), 𝒢 j ≤ m0)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[𝒢 j] {ω | act j ω = a})
    (surv : ℕ → Ω → Finset ι)
    (hsurv : ∀ (j : ℕ) (z : ι), MeasurableSet[𝒢 j] {ω | z ∈ surv j ω})
    (rej : ℕ → ι → Set Ω)
    (null : ℕ → ι → Set Ω)
    (hnull : ∀ (j : ℕ) (ω : Ω) (z : ι), (∀ y ∈ supp (act j ω), θ y + ε < θ z) → ω ∈ null j z)
    (α : ℕ → ℝ)
    (hvalid : ∀ (j : ℕ) (z : ι) (B : Set Ω),
  MeasurableSet[𝒢 j] B → (μ : Set Ω → ℝ≥0∞) (B ∩ (null j z ∩ rej j z)) ≤ ENNReal.ofReal (α j) * (μ : Set Ω → ℝ≥0∞) B)
    (h0 : ∀ (ω : Ω), surv 0 ω = (supp (act 0 ω))ᶜ)
    (hstep : ∀ (j : ℕ) (ω : Ω),
  surv (j + 1) ω = if act (j + 1) ω = act j ω then {z ∈ surv j ω | ω ∉ rej j z} else (supp (act (j + 1) ω))ᶜ)
    {δ : ℝ}
    (hsum : ∑' (j : ℕ), ENNReal.ofReal (α j) ≤ ENNReal.ofReal δ) :
      (μ : Set Ω → ℝ≥0∞) (⋃ J, {ω | NewDF.Incorrect θ ε (supp (act J ω)) ∧ {z ∈ surv J ω | ω ∉ rej J z} = ∅}) ≤
        ENNReal.ofReal δ :=
  @NewDF.df_lcv_se_safety Ω m0 μ ι _ _ _ A _ supp θ ε hε 𝒢 h𝒢 act hact surv hsurv rej null hnull α hvalid h0 hstep δ hsum

/-- Companion to Theorem D.5 `thm:df-lcv-se-safety`: predictable test selection carries no mixture
penalty: a history-measurable choice among finitely many tests of conditional level c has
conditional level c. Lean: `NewDF.valid_select` (`JointRootCert/NewDF.lean`). -/
theorem thm_df_lcv_se_safety_select
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {𝒢 : MeasurableSpace Ω}
    {τ : Type u_3}
    [Fintype τ]
    {sel : Ω → τ}
    (hsel : ∀ (k : τ), MeasurableSet[𝒢] {ω | sel ω = k})
    {null : Set Ω}
    {rej : τ → Set Ω}
    {c : ℝ≥0∞}
    (hvalid : ∀ (k : τ) (B : Set Ω), MeasurableSet[𝒢] B → (μ : Set Ω → ℝ≥0∞) (B ∩ (null ∩ rej k)) ≤ c * (μ : Set Ω → ℝ≥0∞) B)
    (h𝒢 : 𝒢 ≤ m0)
    {B : Set Ω}
    (hB : MeasurableSet[𝒢] B) :
      (μ : Set Ω → ℝ≥0∞) (B ∩ (null ∩ {ω | ω ∈ rej (sel ω)})) ≤ c * (μ : Set Ω → ℝ≥0∞) B :=
  @NewDF.valid_select Ω m0 μ 𝒢 τ _ sel hsel null rej c hvalid h𝒢 B hB

open Classical in
/-- Companion to Theorem D.5 `thm:df-lcv-se-safety`: an instance with every hypothesis discharged:
independent Bernoulli observations, singleton actions, round-robin blocks, a data-dependent
candidate rule, empirical Bernstein at epoch 0 and Hoeffding afterwards, α_j = δ/((j+1)(j+2)).
Lean: `FinalDF.df_lcv_se_instance` (`JointRootCert/FinalDF.lean`). -/
theorem thm_df_lcv_se_safety_instance
    {K : ℕ}
    [NeZero K]
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    {δ : ℝ}
    (hδ : 0 < δ)
    (a0 : Fin K)
    (pick : ℕ → Fin K → (ℕ → ℝ) → Fin K)
    (hpick : ∀ (j : ℕ) (a : Fin K), Measurable (pick j a))
    (Nn : ℕ → ℕ)
    (hNn : ∀ (j : ℕ), K ≤ Nn j) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
          (⋃ J,
            {ω |
              NewDF.Incorrect θ ε {FinalDF.seAct a0 pick J ω} ∧
                {z ∈ FinalDF.seSurv a0 pick Nn δ ε J ω | ¬FinalDF.seRejI a0 pick Nn δ ε J z ω} = ∅}) ≤
        ENNReal.ofReal δ :=
  @FinalDF.df_lcv_se_instance K _ θ hθ ε hε δ hδ a0 pick hpick Nn hNn

/-! ### `lem:df-log-enclosure`: Lemma D.6 (Finite scalar logarithm enclosures) -/

/-- **Lemma D.6** `lem:df-log-enclosure`: Finite scalar logarithm enclosures.

Manuscript: For positive rational x, a rational interval of any prescribed positive width
containing log x can be computed by finite rational arithmetic. For x ≥ 1, binary scale to x = 2^k
u, 1 ≤ u < 2, and use log u = 2 Σ_{j≥0} t^{2j+1}/(2j+1), t = (u−1)/(u+1) ∈ [0, 1/3]. The omitted
tail is bounded by the geometric tail of this series; the same calculation encloses log 2. For x <
1 negate the enclosure of log(1/x). Range reduction and sufficient series lengths for unit
absolute width require O(1 + |log x|) scalar operations, not bit operations.

Lean: `FinalDF.logEncl_spec` (`JointRootCert/FinalDF.lean`). The main statement is for the
executable routine `FinalDF.logEncl`, which returns `(lo, hi, ops)` where `ops` counts the
rational operations its loops execute: lo ≤ log x ≤ hi, hi − lo ≤ w and ops ≤ 61(1 + |log x|) +
16⌊log₂⌈1/w⌉⌋; the unit-width companion gives the stated O(1 + |log x|) with constant 61. The
scaling exponent k is an integer of either sign, so x < 1 is handled by the same formula rather
than by negation. The remaining companions are the existence form, the series and range-reduction
enclosures, and the count in the declared cost model `CloseDF.logOps`. -/
theorem lem_df_log_enclosure
    {x : ℚ}
    {w : ℚ}
    (hx : 0 < x)
    (hw : 0 < w) :
      (↑(FinalDF.logEncl x w).1 : ℝ) ≤ Real.log (↑x : ℝ) ∧
        Real.log (↑x : ℝ) ≤ (↑(FinalDF.logEncl x w).2.1 : ℝ) ∧
          (FinalDF.logEncl x w).2.1 - (FinalDF.logEncl x w).1 ≤ w ∧
            (↑(FinalDF.logEncl x w).2.2 : ℝ) ≤ 61 * (1 + |Real.log (↑x : ℝ)|) + 16 * (↑(Nat.log 2 ⌈1 / w⌉₊) : ℝ) :=
  @FinalDF.logEncl_spec x w hx hw

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: unit absolute width: `logEncl x 1` executes at most
61(1 + |log x|) rational operations. Lean: `FinalDF.logEncl_unit` (`JointRootCert/FinalDF.lean`). -/
theorem lem_df_log_enclosure_unit
    {x : ℚ}
    (hx : 0 < x) :
      (↑(FinalDF.logEncl x 1).1 : ℝ) ≤ Real.log (↑x : ℝ) ∧
        Real.log (↑x : ℝ) ≤ (↑(FinalDF.logEncl x 1).2.1 : ℝ) ∧
          (FinalDF.logEncl x 1).2.1 - (FinalDF.logEncl x 1).1 ≤ 1 ∧
            (↑(FinalDF.logEncl x 1).2.2 : ℝ) ≤ 61 * (1 + |Real.log (↑x : ℝ)|) :=
  @FinalDF.logEncl_unit x hx

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: existence: x = 2^k u with 1 ≤ u < 2, |k| log 2 ≤
|log x| + log 2, and rational lo ≤ log x ≤ hi with hi − lo ≤ w built from finitely many terms of
the two series. Lean: `NewDF.exists_log_enclosure` (`JointRootCert/NewDF.lean`). -/
theorem lem_df_log_enclosure_exists
    {x : ℚ}
    (hx : (0 : ℚ) < x)
    {w : ℚ}
    (hw : (0 : ℚ) < w) :
      ∃ (k : ℤ) (u : ℚ) (J : ℕ) (J2 : ℕ),
        (1 : ℚ) ≤ u ∧
          u < (2 : ℚ) ∧
            x = (2 : ℚ) ^ k * u ∧
              |(↑k : ℝ)| * Real.log (2 : ℝ) ≤ |Real.log (↑x : ℝ)| + Real.log (2 : ℝ) ∧
                ∃ lo hi,
                  lo =
                      min ((↑k : ℚ) * NewDF.atanhPartial (1 / 3 : ℚ) J2)
                          ((↑k : ℚ) * (NewDF.atanhPartial (1 / 3 : ℚ) J2 + NewDF.atanhTail (1 / 3 : ℚ) J2)) +
                        NewDF.atanhPartial ((u - (1 : ℚ)) / (u + (1 : ℚ))) J ∧
                    hi =
                        max ((↑k : ℚ) * NewDF.atanhPartial (1 / 3 : ℚ) J2)
                            ((↑k : ℚ) * (NewDF.atanhPartial (1 / 3 : ℚ) J2 + NewDF.atanhTail (1 / 3 : ℚ) J2)) +
                          (NewDF.atanhPartial ((u - (1 : ℚ)) / (u + (1 : ℚ))) J +
                            NewDF.atanhTail ((u - (1 : ℚ)) / (u + (1 : ℚ))) J) ∧
                      (↑lo : ℝ) ≤ Real.log (↑x : ℝ) ∧ Real.log (↑x : ℝ) ≤ (↑hi : ℝ) ∧ hi - lo ≤ w :=
  @NewDF.exists_log_enclosure x hx w hw

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: the series for 1 ≤ u ≤ 2: the rational partial sum
is a lower bound and the omitted tail is at most the geometric tail. Lean: `NewDF.atanh_enclosure`
(`JointRootCert/NewDF.lean`). -/
theorem lem_df_log_enclosure_atanh
    {u : ℚ}
    (hu1 : 1 ≤ u)
    (hu2 : u ≤ 2)
    (J : ℕ) :
      0 ≤ (u - 1) / (u + 1) ∧
        (u - 1) / (u + 1) ≤ 1 / 3 ∧
          (↑(NewDF.atanhPartial ((u - 1) / (u + 1)) J) : ℝ) ≤ Real.log (↑u : ℝ) ∧
            Real.log (↑u : ℝ) ≤
              (↑(NewDF.atanhPartial ((u - 1) / (u + 1)) J) : ℝ) + (↑(NewDF.atanhTail ((u - 1) / (u + 1)) J) : ℝ) :=
  @NewDF.atanh_enclosure u hu1 hu2 J

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: the enclosure of log 2 (t = 1/3). Lean:
`NewDF.log_two_enclosure` (`JointRootCert/NewDF.lean`). -/
theorem lem_df_log_enclosure_log_two
    (J : ℕ) :
      (↑(NewDF.atanhPartial (1 / 3) J) : ℝ) ≤ Real.log 2 ∧
        Real.log 2 ≤ (↑(NewDF.atanhPartial (1 / 3) J) : ℝ) + (↑(NewDF.atanhTail (1 / 3) J) : ℝ) :=
  @NewDF.log_two_enclosure J

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: binary range reduction: the interval built for x =
2^k u contains log x and has width at most |k|(3/4)9^{−J₂} + (3/4)9^{−J}. Lean:
`NewDF.log_scaled_enclosure` (`JointRootCert/NewDF.lean`). -/
theorem lem_df_log_enclosure_scaled
    {u : ℚ}
    (hu1 : 1 ≤ u)
    (hu2 : u ≤ 2)
    (k : ℤ)
    (J : ℕ)
    (J2 : ℕ)
    {lo : ℚ}
    {hi : ℚ}
    (hlo : lo =
  min ((↑k : ℚ) * NewDF.atanhPartial (1 / 3) J2)
      ((↑k : ℚ) * (NewDF.atanhPartial (1 / 3) J2 + NewDF.atanhTail (1 / 3) J2)) +
    NewDF.atanhPartial ((u - 1) / (u + 1)) J)
    (hhi : hi =
  max ((↑k : ℚ) * NewDF.atanhPartial (1 / 3) J2)
      ((↑k : ℚ) * (NewDF.atanhPartial (1 / 3) J2 + NewDF.atanhTail (1 / 3) J2)) +
    (NewDF.atanhPartial ((u - 1) / (u + 1)) J + NewDF.atanhTail ((u - 1) / (u + 1)) J)) :
      (↑lo : ℝ) ≤ Real.log (2 ^ k * (↑u : ℝ)) ∧
        Real.log (2 ^ k * (↑u : ℝ)) ≤ (↑hi : ℝ) ∧ hi - lo ≤ |(↑k : ℚ)| * (3 / 4 * (1 / 9) ^ J2) + 3 / 4 * (1 / 9) ^ J :=
  @NewDF.log_scaled_enclosure u hu1 hu2 k J J2 lo hi hlo hhi

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: the operation count in the declared cost model
`CloseDF.logOps`: at most 34(1 + |log x|) + 8⌊log₂⌈1/w⌉⌋. Lean: `CloseDF.log_enclosure_ops`
(`JointRootCert/CloseDF.lean`). -/
theorem lem_df_log_enclosure_ops
    {x : ℚ}
    (hx : 0 < x)
    {w : ℚ}
    (hw : 0 < w) :
      ∃ k u,
        1 ≤ u ∧
          u < 2 ∧
            x = 2 ^ k * u ∧
              (↑(CloseDF.logLo k u (CloseDF.logTerms w 1) (CloseDF.logTerms w k.natAbs)) : ℝ) ≤ Real.log (↑x : ℝ) ∧
                Real.log (↑x : ℝ) ≤ (↑(CloseDF.logHi k u (CloseDF.logTerms w 1) (CloseDF.logTerms w k.natAbs)) : ℝ) ∧
                  CloseDF.logHi k u (CloseDF.logTerms w 1) (CloseDF.logTerms w k.natAbs) -
                        CloseDF.logLo k u (CloseDF.logTerms w 1) (CloseDF.logTerms w k.natAbs) ≤
                      w ∧
                    CloseDF.logTerms w k.natAbs ≤ Nat.log 2 ⌈1 / w⌉₊ + Nat.log 2 k.natAbs + 2 ∧
                      (↑(CloseDF.logOps k (CloseDF.logTerms w 1) (CloseDF.logTerms w k.natAbs)) : ℝ) ≤
                        34 * (1 + |Real.log (↑x : ℝ)|) + 8 * (↑(Nat.log 2 ⌈1 / w⌉₊) : ℝ) :=
  @CloseDF.log_enclosure_ops x hx w hw

/-- Companion to Lemma D.6 `lem:df-log-enclosure`: unit width in the declared cost model: at most 34(1
+ |log x|) operations. Lean: `CloseDF.log_enclosure_ops_unit` (`JointRootCert/CloseDF.lean`). -/
theorem lem_df_log_enclosure_ops_unit
    {x : ℚ}
    (hx : 0 < x) :
      ∃ k u,
        1 ≤ u ∧
          u < 2 ∧
            x = 2 ^ k * u ∧
              (↑(CloseDF.logLo k u 1 (Nat.log 2 k.natAbs + 1)) : ℝ) ≤ Real.log (↑x : ℝ) ∧
                Real.log (↑x : ℝ) ≤ (↑(CloseDF.logHi k u 1 (Nat.log 2 k.natAbs + 1)) : ℝ) ∧
                  CloseDF.logHi k u 1 (Nat.log 2 k.natAbs + 1) - CloseDF.logLo k u 1 (Nat.log 2 k.natAbs + 1) ≤ 1 ∧
                    (↑(CloseDF.logOps k 1 (Nat.log 2 k.natAbs + 1)) : ℝ) ≤ 34 * (1 + |Real.log (↑x : ℝ)|) :=
  @CloseDF.log_enclosure_ops_unit x hx

/-! ### `lem:c9-hoeffding`: Lemma D.7 (Conditional weighted Hoeffding bound) -/

/-- **Lemma D.7** `lem:c9-hoeffding`: Conditional weighted Hoeffding bound.

Manuscript: Under the bounded conditional-mean model `eq:c9-model`, for every selected contrast,
every real λ and every u ≥ 0: E[exp{λ(μ̂_z − g_zᵀθ)} | H] ≤ exp(λ² v_z/8) and P(μ̂_z − g_zᵀθ ≥ u |
H) ≤ e^{−2u²/v_z}, and the same tail bound holds with the centred contrast negated.

Lean: `NewDF.c9_hoeffding_mgf` (`JointRootCert/NewDF.lean`). `eq:c9-model` is `NewDF.Contract`;
the history H is `ℱ 0`. The moment bound is stated as E[exp(λ(μ̂ − gᵀθ) − λ²v/8)] ≤ 1 for any
history-measurable λ (in particular any constant), and the tails in integrated form over every
history event A, for any history-measurable u ≥ 0. The contrast is any history-measurable
coefficient vector whose used coordinates are sampled. -/
theorem lem_c9_hoeffding
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {θ : ι → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hC : NewDF.Contract μ ℱ Y θ I N)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {g : Ω → ι → ℝ}
    (hg : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => g ω i)
    (hpos : ∀ (ω : Ω) (i : ι), g ω i ≠ 0 → 0 < NewDF.cnt (I ω) (N ω) i)
    {lam : Ω → ℝ}
    (hlam : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] lam) :
      (NewDF.CondLeOne μ ((↑ℱ : ℕ → MeasurableSpace Ω) 0) fun ω =>
          Real.exp
            (lam ω * ((NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) - ∑ i, g ω i * θ i) -
              lam ω ^ 2 * NewDF.vproxy (g ω) (NewDF.cnt (I ω) (N ω)) / 8)) ∧
        Measurable[m0] fun ω =>
          Real.exp
            (lam ω * ((NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) - ∑ i, g ω i * θ i) -
              lam ω ^ 2 * NewDF.vproxy (g ω) (NewDF.cnt (I ω) (N ω)) / 8) :=
  @NewDF.c9_hoeffding_mgf Ω m0 μ ι _ _ ℱ Y θ I N _ hC hθ g hg hpos lam hlam

/-- Companion to Lemma D.7 `lem:c9-hoeffding`: the tail bound `eq:c9-tail`. Lean:
`NewDF.c9_hoeffding_tail` (`JointRootCert/NewDF.lean`). -/
theorem lem_c9_hoeffding_tail
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {θ : ι → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hC : NewDF.Contract μ ℱ Y θ I N)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {g : Ω → ι → ℝ}
    (hg : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => g ω i)
    (hpos : ∀ (ω : Ω) (i : ι), g ω i ≠ 0 → 0 < NewDF.cnt (I ω) (N ω) i)
    {u : Ω → ℝ}
    (hu : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] u)
    (hu0 : ∀ (ω : Ω), 0 ≤ u ω)
    {A : Set Ω}
    (hA : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] A) :
      (μ : Set Ω → ℝ≥0∞) (A ∩ {ω | u ω ≤ (NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) - ∑ i, g ω i * θ i}) ≤
        ∫⁻ (ω : Ω) in A, ENNReal.ofReal (Real.exp (-2 * u ω ^ 2 / NewDF.vproxy (g ω) (NewDF.cnt (I ω) (N ω)))) ∂μ :=
  @NewDF.c9_hoeffding_tail Ω m0 μ ι _ _ ℱ Y θ I N _ hC hθ g hg hpos u hu hu0 A hA

/-- Companion to Lemma D.7 `lem:c9-hoeffding`: the tail bound with the centred contrast negated. Lean:
`NewDF.c9_hoeffding_tail_neg` (`JointRootCert/NewDF.lean`). -/
theorem lem_c9_hoeffding_tail_neg
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {θ : ι → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hC : NewDF.Contract μ ℱ Y θ I N)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {g : Ω → ι → ℝ}
    (hg : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => g ω i)
    (hpos : ∀ (ω : Ω) (i : ι), g ω i ≠ 0 → 0 < NewDF.cnt (I ω) (N ω) i)
    {u : Ω → ℝ}
    (hu : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] u)
    (hu0 : ∀ (ω : Ω), 0 ≤ u ω)
    {A : Set Ω}
    (hA : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] A) :
      (μ : Set Ω → ℝ≥0∞) (A ∩ {ω | (NewDF.muhat (g ω) (I ω) (N ω) fun t => Y t ω) - ∑ i, g ω i * θ i ≤ -u ω}) ≤
        ∫⁻ (ω : Ω) in A, ENNReal.ofReal (Real.exp (-2 * u ω ^ 2 / NewDF.vproxy (g ω) (NewDF.cnt (I ω) (N ω)))) ∂μ :=
  @NewDF.c9_hoeffding_tail_neg Ω m0 μ ι _ _ ℱ Y θ I N _ hC hθ g hg hpos u hu hu0 A hA

/-! ### `thm:c9-safety`: Theorem D.8 (Safety independently of the working GP) -/

/-- **Theorem D.8** `thm:c9-safety`: Safety independently of the working GP.

Manuscript: Under `eq:c9-model`, the probability of ever returning an incorrect action using the
test `eq:c9-test` is at most δ. Proposals, mixtures, and positive counts on their active
coordinates can be arbitrary functions of the history before each validation block. Failed
validation blocks may be used in all later planning. No error-budget split across outsiders,
mixtures considered during planning, or candidate actions is required.

Lean: `NewDF.c9_safety` (`JointRootCert/NewDF.lean`). Attempted blocks j = 0, 1, …, each with its
own filtration `ℱ j` whose time 0 is the whole planning history, and a history-measurable event
`reach j` that the block is attempted. The block returns its action iff μ̂_z + √(v_z T_j/2) ≤ ε
for every outsider z, with T_j ≥ log(1/α_j), α_j = δ/((j+1)(j+2)). Uses δ ≤ 1. -/
theorem thm_c9_safety
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (hcnt : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < NewDF.cnt (I j ω) (N j ω) i)
    (reach : ℕ → Set Ω)
    (hreach : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2) / δ) ≤ T j) :
      (μ : Set Ω → ℝ≥0∞)
          (⋃ j,
            reach j ∩
              {ω |
                NewDF.Incorrect θ ε (supp (act j ω)) ∧
                  ∀ z ∉ supp (act j ω),
                    (NewDF.muhat (NewDF.contrast (p j ω z) z) (I j ω) (N j ω) fun t => Y j t ω) +
                        √(NewDF.vproxy (NewDF.contrast (p j ω z) z) (NewDF.cnt (I j ω) (N j ω)) * T j / 2) ≤
                      ε}) ≤
        ENNReal.ofReal δ :=
  @NewDF.c9_safety Ω m0 μ ι _ _ _ A _ supp θ hθ ε δ hε hδ0 hδ1 ℱ Y I N hC act hact p hp hmix hcnt reach hreach T hT

/-! ### `lem:c9-margin`: Lemma D.9 (True margins from a checked pilot) -/

/-- **Lemma D.9** `lem:c9-margin`: True margins from a checked pilot.

Manuscript: If ‖c − θ‖_∞ ≤ ε/8, then every retained portfolio satisfies ε − g_zᵀθ ≥ m_z/2 for
every outsider. For N_i = ⌈n w_i⌉ on the positive weights, its contrasts satisfy v_z ≤ R m_z²/n.

Lean: `NewDF.c9_margin_true` (`JointRootCert/NewDF.lean`). The gate is m_z = ε − g_zᵀc ≥ ε/2. The
second assertion uses n > 0 and nonzero margins. -/
theorem lem_c9_margin
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {S : Finset ι}
    {p : ι → ℝ}
    (hp : NewDF.IsMix S p)
    {z : ι}
    (hz : z ∉ S)
    {c : ι → ℝ}
    {θ : ι → ℝ}
    {ε : ℝ}
    (hc : ∀ (i : ι), |c i - θ i| ≤ ε / 8)
    (hgate : ε / 2 ≤ ε - ∑ i, NewDF.contrast p z i * c i) :
      (ε - ∑ i, NewDF.contrast p z i * c i) / 2 ≤ ε - ∑ i, NewDF.contrast p z i * θ i :=
  @NewDF.c9_margin_true ι _ _ S p hp z hz c θ ε hc hgate

/-- Companion to Lemma D.9 `lem:c9-margin`: the variance bound v_z ≤ R m_z²/n for the ceiling counts.
Lean: `NewDF.c9_margin_variance` (`JointRootCert/NewDF.lean`). -/
theorem lem_c9_margin_variance
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {O : Finset ι}
    (hO : O.Nonempty)
    (g : ι → ι → ℝ)
    {w : ι → ℝ}
    {m : ι → ℝ}
    {n : ℝ}
    (hn : 0 < n)
    (hw : ∀ z ∈ O, ∀ (i : ι), g z i ≠ 0 → 0 < w i)
    (hm : ∀ z ∈ O, m z ≠ 0)
    {z : ι}
    (hz : z ∈ O) :
      (NewDF.vproxy (g z) fun i => ⌈n * w i⌉₊) ≤ NewDF.Rscore O hO g w m * m z ^ 2 / n :=
  @NewDF.c9_margin_variance ι _ _ O hO g w m n hn hw hm z hz

/-! ### `prop:c9-allocation`: Proposition D.10 (Explicit mixture allocation bound) -/

/-- **Proposition D.10** `prop:c9-allocation`: Explicit mixture allocation bound.

Manuscript: Let m_min = min_z m_z > 0. The envelope allocation `eq:c9-envelope-design` satisfies R
≤ (q/(1−t) + B/t)/m_min². Choosing t = √B/(√q + √B) makes its numerator (√q + √B)². A rational
construction attains a numerator at most (9/8)(√q + √B)² using O(1 + log K) extra rational
operations and comparisons after the b_y have been formed.

Lean: `NewDF.c9_allocation_bound` (`JointRootCert/NewDF.lean`). The rational construction is the
dyadic one: a number k of halvings with 4^k ≤ K (so k ≤ (log₂ K)/2) such that r = 2^{−k} satisfies
(r/2)² < B/q ≤ r², and the split t = r/(1+r); the operation count is expressed by this bound on k. -/
theorem prop_c9_allocation
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {S : Finset ι}
    (hSc : Sᶜ.Nonempty)
    {p : ι → ι → ℝ}
    (hp : ∀ z ∈ Sᶜ, NewDF.IsMix S (p z))
    {t : ℝ}
    (ht0 : 0 < t)
    (ht1 : t < 1)
    {m : ι → ℝ}
    {mmin : ℝ}
    (hmmin : 0 < mmin)
    (hm : ∀ z ∈ Sᶜ, mmin ≤ m z) :
      NewDF.Rscore Sᶜ hSc (fun z => NewDF.contrast (p z) z) (NewDF.envW S hSc p t) m ≤
        ((↑Sᶜ.card : ℝ) / (1 - t) + (∑ y ∈ S, NewDF.envB S hSc p y) / t) / mmin ^ 2 :=
  @NewDF.c9_allocation_bound ι _ _ S hSc p hp t ht0 ht1 m mmin hmmin hm

/-- Companion to Proposition D.10 `prop:c9-allocation`: 1 ≤ B ≤ min{|S|, q} for the envelope B =
Σ_{y∈S} b_y. Lean: `NewDF.c9_envelope_B_bounds` (`JointRootCert/NewDF.lean`). -/
theorem prop_c9_allocation_envelope
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {S : Finset ι}
    (hSc : Sᶜ.Nonempty)
    {p : ι → ι → ℝ}
    (hp : ∀ z ∈ Sᶜ, NewDF.IsMix S (p z)) :
      1 ≤ ∑ y ∈ S, NewDF.envB S hSc p y ∧
        ∑ y ∈ S, NewDF.envB S hSc p y ≤ (↑S.card : ℝ) ∧ ∑ y ∈ S, NewDF.envB S hSc p y ≤ (↑Sᶜ.card : ℝ) :=
  @NewDF.c9_envelope_B_bounds ι _ _ S hSc p hp

/-- Companion to Proposition D.10 `prop:c9-allocation`: the optimal split: t = √B/(√q + √B) gives
numerator (√q + √B)². Lean: `NewDF.c9_allocation_opt` (`JointRootCert/NewDF.lean`). -/
theorem prop_c9_allocation_opt
    {q : ℝ}
    {B : ℝ}
    (hq : 0 < q)
    (hB : 0 < B) :
      0 < √B / (√q + √B) ∧ √B / (√q + √B) < 1 ∧ q / (1 - √B / (√q + √B)) + B / (√B / (√q + √B)) = (√q + √B) ^ 2 :=
  @NewDF.c9_allocation_opt q B hq hB

/-- Companion to Proposition D.10 `prop:c9-allocation`: the rational (dyadic) construction with
numerator at most (9/8)(√q + √B)² and at most (log₂ K)/2 halvings. Lean:
`NewDF.c9_allocation_dyadic` (`JointRootCert/NewDF.lean`). -/
theorem prop_c9_allocation_dyadic
    {q : ℝ}
    {B : ℝ}
    {K : ℝ}
    (hB1 : 1 ≤ B)
    (hBq : B ≤ q)
    (hqK : q ≤ K) :
      ∃ k,
        4 ^ k ≤ K ∧
          ∃ r t,
            r = (1 / 2) ^ k ∧
              t = r / (1 + r) ∧
                (r / 2) ^ 2 < B / q ∧
                  B / q ≤ r ^ 2 ∧
                    0 < t ∧ t < 1 ∧ q / (1 - t) + B / t = (1 + r) * (q + B / r) ∧ q / (1 - t) + B / t ≤ 9 / 8 * (√q + √B) ^ 2 :=
  @NewDF.c9_allocation_dyadic q B K hB1 hBq hqK

/-! ### `prop:c9-common`: Proposition D.11 (Exact common-mixture allocation) -/

/-- **Proposition D.11** `prop:c9-common`: Exact common-mixture allocation.

Manuscript: If all p_z = p and all pilot margins equal a positive m, then the infimum of the score
`eq:c9-score` over all allocations is R_* = (√q + 1)²/m². It is attained by allocating total
retained mass t = 1/(1 + √q) proportionally to p, with the remaining mass uniform on outsiders.
The coefficient does not depend on the support size of p; integer rounding still costs at most one
observation per active coordinate.

Lean: `NewDF.c9_common_isLeast` (`JointRootCert/NewDF.lean`). Stated as `IsLeast` over the
feasible allocations (`NewDF.FeasibleAlloc`), attained at `NewDF.commonW`. The rounding remark is
`NewDF.ceil_alloc_cost`, not restated here. -/
theorem prop_c9_common
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {S : Finset ι}
    (hSc : Sᶜ.Nonempty)
    {p : ι → ℝ}
    (hp : NewDF.IsMix S p)
    {m : ℝ}
    (hm : 0 < m) :
      NewDF.FeasibleAlloc S p (NewDF.commonW S p) ∧
        (NewDF.Rscore Sᶜ hSc (fun z => NewDF.contrast p z) (NewDF.commonW S p) fun x => m) =
            (√(↑Sᶜ.card : ℝ) + 1) ^ 2 / m ^ 2 ∧
          IsLeast {R | ∃ w, NewDF.FeasibleAlloc S p w ∧ R = NewDF.Rscore Sᶜ hSc (fun z => NewDF.contrast p z) w fun x => m}
            ((√(↑Sᶜ.card : ℝ) + 1) ^ 2 / m ^ 2) :=
  @NewDF.c9_common_isLeast ι _ _ S hSc p hp m hm

/-! ### `thm:c9-completion`: Theorem D.12 (Safety, almost-sure completion, and explicit total cost) -/

/-- **Theorem D.12** `thm:c9-completion`: Safety, almost-sure completion, and explicit total cost.

Manuscript: Under the stated finite-support, sampling, and policy assumptions, the policy returns
almost surely and its returned action is incorrect with probability at most δ. Let τ be its total
observations, including N_init, and H the number of reached epochs. Define D = 32K/ε², γ = 1/(2D),
A_0 = log(2/δ) + 1, and let j_0 ≥ 1 be the first integer with 2^{j_0} ≥ D max{A_0 + 2 j_0 log 2, 2
log(3K)}; t_0 = 2^{j_0}, u = γ t_0, e_0 = e^{−u/2}. Then j_0 is finite, E[τ | F_init] ≤ N_init +
4t_0 + 2K(j_0+1) + (8/γ + 4K/(γ t_0)) e_0, E[H | F_init] ≤ j_0 + 1 + 2e_0/(γ t_0), and for every j
≥ j_0, P{τ > N_init + 4·2^j + 2K(j+1) | F_init} ≤ e^{−γ 2^j}. The bounds are uniform over θ, the
covered support family, and the working GP; they require the specified gate and fallback. If the
initial history has random cost, the unconditional expected bound replaces N_init by E N_init and
requires this expectation to be finite; almost-sure finiteness of the initial cost alone does not
imply a finite unconditional expectation.

Lean: `CloseDF.c9_completion_planner` (`JointRootCert/CloseDF.lean`). The policy is the structure
`CloseDF.PlannerPolicy` (epoch j: n_j = 2^j, a pilot block, a frozen candidate chosen with the
smallest score in a menu containing the fallback, ceiling validation counts, budgets T_j ∈
[log(1/α_j), log(1/α_j) + 1]); the planner is otherwise arbitrary. The main statement is for a
deterministic initial cost and holds for any j_0 ≥ 1 satisfying `eq:c9-j0`, in particular the
first one (existence: `NewDF.c9_j0_exists`). Companions: the form conditional on the initial
history (integrated over every event of F_init, with a random F_init-measurable N_init), the
random-initial-cost clause, the last sentence, the abstract form with the two policy properties as
hypotheses, and an instance. -/
theorem thm_c9_completion
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_3}
    {supp : A → Finset ι}
    {θ : ι → ℝ}
    {ε : ℝ}
    {δ : ℝ}
    {Pf : ℕ → MeasureTheory.Filtration ℕ m0}
    {Yp : ℕ → ℕ → Ω → ℝ}
    {Ip : ℕ → Ω → ℕ → ι}
    {Np : ℕ → Ω → ℕ}
    {ℱ : ℕ → MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → ℕ → Ω → ℝ}
    {I : ℕ → Ω → ℕ → ι}
    {N : ℕ → Ω → ℕ}
    {act : ℕ → Ω → A}
    {p : ℕ → Ω → ι → ι → ℝ}
    {w : ℕ → Ω → ι → ℝ}
    {menu : ℕ → Ω → Set (A × (ι → ι → ℝ) × (ι → ℝ))}
    {reach : ℕ → Set Ω}
    {T : ℕ → ℝ}
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    [Countable A]
    (h : CloseDF.PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    (hj0' : 32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2 *
    max (Real.log (2 / δ) + 1 + 2 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (3 * (↑(Fintype.card ι) : ℝ))) ≤
  2 ^ j0) :
      (μ : Set Ω → ℝ≥0∞)
            (⋃ j,
              reach j ∩
                {ω |
                  NewDF.Incorrect θ ε (supp (act j ω)) ∧
                    NewDF.Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) fun t => Y j t ω}) ≤
          ENNReal.ofReal δ ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ j, reach j) = 0 ∧
          ∫⁻ (ω : Ω), ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
              ENNReal.ofReal
                ((↑j0 : ℝ) + 1 +
                  2 * Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2)) /
                    (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) ∧
            ∫⁻ (ω : Ω),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ))) +
                        4 * (↑(Fintype.card ι) : ℝ) / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) *
                      Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (μ : Set Ω → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ), (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω} ≤
                    ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j))) :=
  @CloseDF.c9_completion_planner Ω m0 μ ι _ _ A supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T _ _ _ h hθ hε hδ0 hδ1 Ninit hNinit j0 hj0 hj0'

/-- Companion to Theorem D.12 `thm:c9-completion`: the five conclusions conditionally on the initial
history, integrated over every F_init-measurable event, with a random F_init-measurable initial
cost. Lean: `FinalDF.c9_completion_conditional` (`JointRootCert/FinalDF.lean`). -/
theorem thm_c9_completion_conditional
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_3}
    {supp : A → Finset ι}
    {θ : ι → ℝ}
    {ε : ℝ}
    {δ : ℝ}
    {Pf : ℕ → MeasureTheory.Filtration ℕ m0}
    {Yp : ℕ → ℕ → Ω → ℝ}
    {Ip : ℕ → Ω → ℕ → ι}
    {Np : ℕ → Ω → ℕ}
    {ℱ : ℕ → MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → ℕ → Ω → ℝ}
    {I : ℕ → Ω → ℕ → ι}
    {N : ℕ → Ω → ℕ}
    {act : ℕ → Ω → A}
    {p : ℕ → Ω → ι → ι → ℝ}
    {w : ℕ → Ω → ι → ℝ}
    {menu : ℕ → Ω → Set (A × (ι → ι → ℝ) × (ι → ℝ))}
    {reach : ℕ → Set Ω}
    {T : ℕ → ℝ}
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    [Countable A]
    (h : CloseDF.PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    (hj0' : 32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2 *
    max (Real.log (2 / δ) + 1 + 2 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (3 * (↑(Fintype.card ι) : ℝ))) ≤
  2 ^ j0)
    (Finit : MeasurableSpace Ω)
    (hinitP : ∀ (j : ℕ), Finit ≤ (↑(Pf j) : ℕ → MeasurableSpace Ω) 0)
    (hinitV : ∀ (j : ℕ), Finit ≤ (↑(ℱ j) : ℕ → MeasurableSpace Ω) 0)
    (Ninit : Ω → ℝ≥0∞)
    (hN : Measurable[Finit] Ninit)
    {E : Set Ω}
    (hE : MeasurableSet[Finit] E) :
      (μ : Set Ω → ℝ≥0∞)
            (E ∩
              ⋃ j,
                reach j ∩
                  {ω |
                    NewDF.Incorrect θ ε (supp (act j ω)) ∧
                      NewDF.Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) fun t => Y j t ω}) ≤
          ENNReal.ofReal δ * (μ : Set Ω → ℝ≥0∞) E ∧
        (μ : Set Ω → ℝ≥0∞) (E ∩ ⋂ j, reach j) = 0 ∧
          ∫⁻ (ω : Ω) in E, ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
              ENNReal.ofReal
                  ((↑j0 : ℝ) + 1 +
                    2 * Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2)) /
                      (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) *
                (μ : Set Ω → ℝ≥0∞) E ∧
            ∫⁻ (ω : Ω) in E,
                  Ninit ω +
                    ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                ∫⁻ (ω : Ω) in E, Ninit ω ∂μ +
                  ENNReal.ofReal
                      (4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                        (8 / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ))) +
                            4 * (↑(Fintype.card ι) : ℝ) / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) *
                          Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2))) *
                    (μ : Set Ω → ℝ≥0∞) E ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (μ : Set Ω → ℝ≥0∞)
                      (E ∩
                        {ω |
                          Ninit ω + ENNReal.ofReal (4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                            Ninit ω +
                              ∑' (i : ℕ),
                                (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω}) ≤
                    ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j))) * (μ : Set Ω → ℝ≥0∞) E :=
  @FinalDF.c9_completion_conditional Ω m0 μ ι _ _ A supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T _ _ _ h hθ hε hδ0 hδ1 j0 hj0 hj0' Finit hinitP hinitV Ninit hN E hE

/-- Companion to Theorem D.12 `thm:c9-completion`: random initial cost: the unconditional expected
cost is at most E N_init plus the same constant, and is finite exactly when E N_init is. Lean:
`CloseDF.c9_completion_random_init` (`JointRootCert/CloseDF.lean`). -/
theorem thm_c9_completion_random_init
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_3}
    {supp : A → Finset ι}
    {θ : ι → ℝ}
    {ε : ℝ}
    {δ : ℝ}
    {Pf : ℕ → MeasureTheory.Filtration ℕ m0}
    {Yp : ℕ → ℕ → Ω → ℝ}
    {Ip : ℕ → Ω → ℕ → ι}
    {Np : ℕ → Ω → ℕ}
    {ℱ : ℕ → MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → ℕ → Ω → ℝ}
    {I : ℕ → Ω → ℕ → ι}
    {N : ℕ → Ω → ℕ}
    {act : ℕ → Ω → A}
    {p : ℕ → Ω → ι → ι → ℝ}
    {w : ℕ → Ω → ι → ℝ}
    {menu : ℕ → Ω → Set (A × (ι → ι → ℝ) × (ι → ℝ))}
    {reach : ℕ → Set Ω}
    {T : ℕ → ℝ}
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    [Countable A]
    (h : CloseDF.PlannerPolicy μ supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T)
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    (hj0' : 32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2 *
    max (Real.log (2 / δ) + 1 + 2 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (3 * (↑(Fintype.card ι) : ℝ))) ≤
  2 ^ j0)
    (Ninit : Ω → ℝ≥0∞)
    (hN : AEMeasurable Ninit μ) :
      ∫⁻ (ω : Ω),
            Ninit ω + ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
          ∫⁻ (ω : Ω), Ninit ω ∂μ +
            ENNReal.ofReal
              (4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                (8 / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ))) +
                    4 * (↑(Fintype.card ι) : ℝ) / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) *
                  Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2))) ∧
        (∫⁻ (ω : Ω), Ninit ω ∂μ < ∞ →
          ∫⁻ (ω : Ω),
              Ninit ω + ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ <
            ∞) :=
  @CloseDF.c9_completion_random_init Ω m0 μ ι _ _ A supp θ ε δ Pf Yp Ip Np ℱ Y I N act p w menu reach T _ _ _ h hθ hε hδ0 hδ1 j0 hj0 hj0' Ninit hN

/-- Companion to Theorem D.12 `thm:c9-completion`: the last sentence: an initial cost that is finite
everywhere and has infinite mean. Lean: `CloseDF.as_finite_infinite_mean`
(`JointRootCert/CloseDF.lean`). -/
theorem thm_c9_completion_infinite_mean :
      ∃ (ν : MeasureTheory.Measure ℕ) (_ : MeasureTheory.IsProbabilityMeasure ν) (Ninit : ℕ → ℝ≥0∞),
        Measurable Ninit ∧ (∀ (n : ℕ), Ninit n < ∞) ∧ ∫⁻ (n : ℕ), Ninit n ∂ν = ∞ :=
  @CloseDF.as_finite_infinite_mean

/-- Companion to Theorem D.12 `thm:c9-completion`: the same five conclusions with the score cap of the
frozen candidate and the epoch cost as hypotheses. Lean: `NewDF.c9_completion`
(`JointRootCert/NewDFb.lean`). -/
theorem thm_c9_completion_abstract
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (Pf : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yp : ℕ → ℕ → Ω → ℝ)
    (Ip : ℕ → Ω → ℕ → ι)
    (Np : ℕ → Ω → ℕ)
    (hCp : ∀ (j : ℕ), NewDF.Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hNp : ∀ (j : ℕ) (ω : Ω) (i : ι), 2 ^ j / (↑(Fintype.card ι) : ℝ) ≤ (↑(NewDF.cnt (Ip j ω) (Np j ω) i) : ℝ))
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hpil : ∀ (j : ℕ) (i : ι),
  Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < w j ω i ∧ 2 ^ j * w j ω i ≤ (↑(NewDF.cnt (I j ω) (N j ω) i) : ℝ))
    (hscore : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    NewDF.cscore (NewDF.contrast (p j ω z) z) (w j ω)
        (ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i) ≤
      2 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (reach : ℕ → Set Ω)
    (hreachp : ∀ (j : ℕ), MeasurableSet[(↑(Pf j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (hreachv : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2) / δ) ≤ T j)
    (hT2 : ∀ (j : ℕ), T j ≤ Real.log (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2) / δ) + 1)
    (hfail : ∀ (j : ℕ), reach (j + 1) ⊆ reach j ∩ {ω | ¬NewDF.Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) fun t => Y j t ω})
    (hcost : ∀ (j : ℕ) (ω : Ω), (↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ) ≤ 2 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ))
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    (hj0' : 32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2 *
    max (Real.log (2 / δ) + 1 + 2 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (3 * (↑(Fintype.card ι) : ℝ))) ≤
  2 ^ j0) :
      (μ : Set Ω → ℝ≥0∞)
            (⋃ j,
              reach j ∩
                {ω |
                  NewDF.Incorrect θ ε (supp (act j ω)) ∧
                    NewDF.Accept supp ε (T j) (act j ω) (p j ω) (I j ω) (N j ω) fun t => Y j t ω}) ≤
          ENNReal.ofReal δ ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ j, reach j) = 0 ∧
          ∫⁻ (ω : Ω), ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
              ENNReal.ofReal
                ((↑j0 : ℝ) + 1 +
                  2 * Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2)) /
                    (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) ∧
            ∫⁻ (ω : Ω),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ))) +
                        4 * (↑(Fintype.card ι) : ℝ) / (ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0)) *
                      Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (μ : Set Ω → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ), (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω} ≤
                    ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card ι) : ℝ)) * 2 ^ j))) :=
  @NewDF.c9_completion Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ hε hδ0 hδ1 Pf Yp Ip Np hCp hNp ℱ Y I N hC hpil act hact p hp hmix w hgate hw hscore reach hreachp hreachv T hT1 hT2 hfail hcost Ninit hNinit j0 hj0 hj0'

/-- Companion to Theorem D.12 `thm:c9-completion`: an instance with no hypothesis beyond the
parameters: the fallback-only planner on independent Bernoulli block tables. Lean:
`FinalDF.c9_completion_instance` (`JointRootCert/FinalDF.lean`). -/
theorem thm_c9_completion_instance
    {K : ℕ}
    [NeZero K]
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    (hj0' : 32 * (↑(Fintype.card (Fin K)) : ℝ) / ε ^ 2 *
    max (Real.log (2 / δ) + 1 + 2 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (3 * (↑(Fintype.card (Fin K)) : ℝ))) ≤
  2 ^ j0) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
            (⋃ j,
              FinalDF.plReach ε δ j ∩
                {ω |
                  NewDF.Incorrect θ ε {FinalDF.plAct j ω} ∧
                    NewDF.Accept (fun a => {a}) ε (FinalDF.plT δ j) (FinalDF.plAct j ω) (FinalDF.plP j ω) FinalDF.rr
                      (K * FinalDF.cJ K j) fun t => FinalDF.Yv j t ω}) ≤
          ENNReal.ofReal δ ∧
        (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞) (⋂ j, FinalDF.plReach ε δ j) = 0 ∧
          ∫⁻ (ω : CloseC12.Slot K → ℝ), ∑' (j : ℕ), (FinalDF.plReach ε δ j).indicator (fun x => 1) ω ∂CloseC12.bernSpace θ ≤
              ENNReal.ofReal
                ((↑j0 : ℝ) + 1 +
                  2 * Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card (Fin K)) : ℝ)) * 2 ^ j0 / 2)) /
                    (ε ^ 2 / (64 * (↑(Fintype.card (Fin K)) : ℝ)) * 2 ^ j0)) ∧
            ∫⁻ (ω : CloseC12.Slot K → ℝ),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ),
                      (FinalDF.plReach ε δ j).indicator
                        (fun x => ENNReal.ofReal ((↑(K * FinalDF.cJ K j) : ℝ) + (↑(K * FinalDF.cJ K j) : ℝ)))
                        ω ∂CloseC12.bernSpace θ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card (Fin K)) : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (ε ^ 2 / (64 * (↑(Fintype.card (Fin K)) : ℝ))) +
                        4 * (↑(Fintype.card (Fin K)) : ℝ) / (ε ^ 2 / (64 * (↑(Fintype.card (Fin K)) : ℝ)) * 2 ^ j0)) *
                      Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card (Fin K)) : ℝ)) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card (Fin K)) : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ),
                              (FinalDF.plReach ε δ i).indicator
                                (fun x => ENNReal.ofReal ((↑(K * FinalDF.cJ K i) : ℝ) + (↑(K * FinalDF.cJ K i) : ℝ))) ω} ≤
                    ENNReal.ofReal (Real.exp (-(ε ^ 2 / (64 * (↑(Fintype.card (Fin K)) : ℝ)) * 2 ^ j))) :=
  @FinalDF.c9_completion_instance K _ θ hθ ε δ hε hδ0 hδ1 Ninit hNinit j0 hj0 hj0'

/-! ### `lem:c10-empirical`: Lemma D.13 (Predictably centered exponential bound) -/

/-- **Lemma D.13** `lem:c10-empirical`: Predictably centered exponential bound.

Manuscript: For every 0 < λ ≤ 1/(2b) fixed before the block, E[exp{λ(gᵀθ − μ̂) − λ² Q} | H] ≤ 1.
Consequently, for T > 0, P{gᵀθ − μ̂ ≥ λQ + T/λ | H} ≤ e^{−T}.

Lean: `NewC10.c10_empirical_mgf` (`JointRootCert/NewC10.lean`). Raw-coefficient form: observations
Y_t ∈ [0,1] with E[Y_t | ℱ_t] = m_t, predictable coefficients a_t and centres c_t ∈ [0,1], gᵀθ −
μ̂ = Σ a_t(m_t − Y_t), Q = Σ a_t²(Y_t − c_t)²; the main statement has the scaled coefficients α_t
= λ a_t with |α_t| ≤ 1/2, of either sign. The history H is `ℱ 0`. The per-observation identities
linking (g, N, I) to the raw coefficients are not restated here. -/
theorem lem_c10_empirical
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {α : ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ}
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (hαm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (α t))
    (hα : ∀ (t : ℕ) (ω : Ω), |α t ω| ≤ 1 / 2)
    (hcm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (c t))
    (hc : ∀ (t : ℕ) (ω : Ω), c t ω ∈ Set.Icc 0 1)
    (n : ℕ) :
      μ[fun ω =>
          Real.exp (∑ t ∈ Finset.range n, α t ω * (m t ω - Y t ω) - ∑ t ∈ Finset.range n, α t ω ^ 2 * (Y t ω - c t ω) ^ 2) |
          (↑ℱ : ℕ → MeasurableSpace Ω) 0] ≤ᵐ[μ]
        fun x => 1 :=
  @NewC10.c10_empirical_mgf Ω m0 μ _ ℱ Y m α c hYm hY hmm hm hmean hαm hα hcm hc n

/-- Companion to Lemma D.13 `lem:c10-empirical`: the tail bound `eq:c10-one-radius` for a
history-measurable λ > 0 with λ|a_t| ≤ 1/2. Lean: `NewC10.c10_empirical_tail`
(`JointRootCert/NewC10.lean`). -/
theorem lem_c10_empirical_tail
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ}
    {a : ℕ → Ω → ℝ}
    {lamb : Ω → ℝ}
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (ham : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (a t))
    (hlm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] lamb)
    (hl0 : ∀ (ω : Ω), 0 < lamb ω)
    (hla : ∀ (t : ℕ) (ω : Ω), lamb ω * |a t ω| ≤ 1 / 2)
    (hcm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (c t))
    (hc : ∀ (t : ℕ) (ω : Ω), c t ω ∈ Set.Icc 0 1)
    (n : ℕ)
    (T : ℝ) :
      μ[{ω |
                lamb ω * ∑ t ∈ Finset.range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 + T / lamb ω ≤
                  ∑ t ∈ Finset.range n, a t ω * (m t ω - Y t ω)}.indicator
            fun x => 1 |
          (↑ℱ : ℕ → MeasurableSpace Ω) 0] ≤ᵐ[μ]
        fun x => Real.exp (-T) :=
  @NewC10.c10_empirical_tail Ω m0 μ _ ℱ Y m c a lamb hYm hY hmm hm hmean ham hlm hl0 hla hcm hc n T

/-- Companion to Lemma D.13 `lem:c10-empirical`: the same tail bound on every event H of the history:
P({…} ∩ H) ≤ e^{−T} P(H). Lean: `NewC10.c10_empirical_tail_measure` (`JointRootCert/NewC10.lean`). -/
theorem lem_c10_empirical_tail_measure
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {a : ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ}
    {lamb : Ω → ℝ}
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (ham : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (a t))
    (hlm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] lamb)
    (hl0 : ∀ (ω : Ω), 0 < lamb ω)
    (hla : ∀ (t : ℕ) (ω : Ω), lamb ω * |a t ω| ≤ 1 / 2)
    (hcm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (c t))
    (hc : ∀ (t : ℕ) (ω : Ω), c t ω ∈ Set.Icc 0 1)
    (n : ℕ)
    (T : ℝ)
    {H : Set Ω}
    (hH : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] H) :
      μ.real
          ({ω |
              lamb ω * ∑ t ∈ Finset.range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 + T / lamb ω ≤
                ∑ t ∈ Finset.range n, a t ω * (m t ω - Y t ω)} ∩
            H) ≤
        Real.exp (-T) * μ.real H :=
  @NewC10.c10_empirical_tail_measure Ω m0 μ _ ℱ Y m a c lamb hYm hY hmm hm hmean ham hlm hl0 hla hcm hc n T H hH

/-! ### `lem:c10-grid`: Lemma D.14 (Finite grid approximation) -/

/-- **Lemma D.14** `lem:c10-grid`: Finite grid approximation.

Manuscript: For T ≥ 1 and the preceding grid, R_E(T) ≤ (5/2)√(QT) + 4bT.

Lean: `NewC10.c10_grid` (`JointRootCert/NewC10.lean`). The standing conditions of the surrounding
text are hypotheses: 2^{−j} ≤ b ≤ 1 (the range 1/n_j ≤ b ≤ 1 with n_j = 2^j) and 0 ≤ Q ≤ 2b
(`eq:c10-Q-range`); they are not in the lemma's statement. -/
theorem lem_c10_grid
    {b : ℝ}
    {Q : ℝ}
    {T : ℝ}
    {j : ℕ}
    (hb : 0 < b)
    (hb1 : b ≤ 1)
    (hbj : 1 / 2 ^ j ≤ b)
    (hQ0 : 0 ≤ Q)
    (hQb : Q ≤ 2 * b)
    (hT : 1 ≤ T) :
      NewC10.RE b Q T j ≤ 5 / 2 * √(Q * T) + 4 * b * T :=
  @NewC10.c10_grid b Q T j hb hb1 hbj hQ0 hQb hT

/-! ### `thm:c10-safety`: Theorem D.15 (Ever-error safety with observed-residual tuning) -/

/-- **Theorem D.15** `thm:c10-safety`: Ever-error safety with observed-residual tuning.

Manuscript: Under the bounded-contrast policy's bounded conditional-mean model, the probability
that this procedure ever returns an incorrect action is at most δ. Arbitrary history-based
planning and shared observations between contrasts are allowed, with the frozen-block conditions
above. No error allocation over the number of outsiders is needed.

Lean: `CloseC10.c10_safety_policy` (`JointRootCert/CloseC10.lean`). Blocks as in Theorem D.8, with
a frozen pilot centre `c j ∈ [0,1]^K`; the block returns its action iff the combined test
`eq:c10-test` (`CloseC10.Accept10`, the minimum of the Hoeffding and the empirical grid radius)
passes for every outsider, with T_j ≥ log((j+2)/α_j). The offending outsider of a wrong action is
selected by `Classical.choose`, not as the least index. Uses δ ≤ 1. Companions: the form with the
action layer abstracted, and an instance on Bernoulli tables. -/
theorem thm_c10_safety
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (hcnt : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < NewDF.cnt (I j ω) (N j ω) i)
    (c : ℕ → Ω → ι → ℝ)
    (hcm : ∀ (j : ℕ) (i : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => c j ω i)
    (hc : ∀ (j : ℕ) (ω : Ω) (i : ι), c j ω i ∈ Set.Icc 0 1)
    (reach : ℕ → Set Ω)
    (hreach : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) ≤ T j) :
      (μ : Set Ω → ℝ≥0∞)
          (⋃ j,
            reach j ∩
              {ω |
                NewDF.Incorrect θ ε (supp (act j ω)) ∧
                  CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (c j ω) (I j ω) (N j ω) fun t => Y j t ω}) ≤
        ENNReal.ofReal δ :=
  @CloseC10.c10_safety_policy Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ hε hδ0 hδ1 ℱ Y I N hC act hact p hp hmix hcnt c hcm hc reach hreach T hT

/-- Companion to Theorem D.15 `thm:c10-safety`: the probability step alone, with the wrong-action
event and the offending contrast's raw coefficients as data. Lean: `NewC10.c10_safety`
(`JointRootCert/NewC10.lean`). -/
theorem thm_c10_safety_abstract
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsProbabilityMeasure μ]
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → ℕ → Ω → ℝ}
    {m : ℕ → ℕ → Ω → ℝ}
    {a : ℕ → ℕ → Ω → ℝ}
    {c : ℕ → ℕ → Ω → ℝ}
    {b : ℕ → Ω → ℝ}
    {len : ℕ → Ω → ℕ}
    {W : ℕ → Set Ω}
    {ε : ℝ}
    {δ : ℝ}
    {T : ℕ → ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hT : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) ≤ T j)
    (hYm : ∀ (j t : ℕ), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) (t + 1)] (Y j t))
    (hY : ∀ (j t : ℕ) (ω : Ω), Y j t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (j t : ℕ), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) t] (m j t))
    (hm : ∀ (j t : ℕ) (ω : Ω), m j t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (j t : ℕ), μ[Y j t | (↑(ℱ j) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m j t)
    (ham : ∀ (j t : ℕ), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (a j t))
    (hcm : ∀ (j t : ℕ), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (c j t))
    (hc : ∀ (j t : ℕ) (ω : Ω), c j t ω ∈ Set.Icc 0 1)
    (hbm : ∀ (j : ℕ), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (b j))
    (hlen : ∀ (j k : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | len j ω = k})
    (hW : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (W j))
    (hWb : ∀ (j : ℕ), ∀ ω ∈ W j, 0 < b j ω ∧ ∀ t < len j ω, |a j t ω| ≤ b j ω)
    (hWv : ∀ (j : ℕ), ∀ ω ∈ W j, 0 < ∑ t ∈ Finset.range (len j ω), a j t ω ^ 2)
    (hWε : ∀ (j : ℕ), ∀ ω ∈ W j, ε < ∑ t ∈ Finset.range (len j ω), a j t ω * m j t ω) :
      (μ : Set Ω → ℝ≥0∞)
          (⋃ j,
            W j ∩
              {ω |
                ∑ t ∈ Finset.range (len j ω), a j t ω * Y j t ω +
                    min (NewC10.RH (∑ t ∈ Finset.range (len j ω), a j t ω ^ 2) (T j))
                      (NewC10.RE (b j ω) (∑ t ∈ Finset.range (len j ω), a j t ω ^ 2 * (Y j t ω - c j t ω) ^ 2) (T j) j) ≤
                  ε}) ≤
        ENNReal.ofReal δ :=
  @NewC10.c10_safety Ω m0 μ _ _ ℱ Y m a c b len W ε δ T hδ hδ1 hT hYm hY hmm hm hmean ham hcm hc hbm hlen hW hWb hWv hWε

/-- Companion to Theorem D.15 `thm:c10-safety`: an instance with every hypothesis discharged: the
fallback policy on independent Bernoulli observations. Lean:
`FinalGap.InstC10.c10_safety_bernoulli` (`JointRootCert/FinalGap.lean`). -/
theorem thm_c10_safety_bernoulli
    {K : ℕ}
    [NeZero K]
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
          (⋃ j,
            FinalGap.InstC10.reach ε δ j ∩
              {ω |
                NewDF.Incorrect θ ε (FinalGap.InstC10.supp1 (FinalGap.InstC10.act j ω)) ∧
                  CloseC10.Accept10 FinalGap.InstC10.supp1 ε (FinalGap.InstC10.Tb δ j) j (FinalGap.InstC10.act j ω)
                    (FinalGap.InstC10.pmix j ω) (FinalGap.InstC10.pbar j ω) (FinalGap.InstC10.rr K)
                    (K * FinalGap.InstC10.nj K j) fun t => FinalGap.InstC10.Yv j t ω}) ≤
        ENNReal.ofReal δ :=
  @FinalGap.InstC10.c10_safety_bernoulli K _ θ hθ ε δ hε hδ0 hδ1

/-! ### `lem:c10-bernstein`: Lemma D.16 (Two conditional Bernstein bounds) -/

/-- **Lemma D.16** `lem:c10-bernstein`: Two conditional Bernstein bounds.

Manuscript: Suppose a fixed block has raw signed coefficients bounded in magnitude by b, squared
sum v, and a frozen centre with ‖c − θ‖_∞ ≤ h. Put V = s_* v and W = (s_* + h²)v. For every u > 0,
except on an event of conditional probability at most 2e^{−u}, both μ̂ − gᵀθ ≤ √(2Vu) + bu/3 and Q
≤ W + √(2b²Wu) + b²u/3 ≤ 2W + (5/6) b²u hold.

Lean: `CloseC10.c10_bernstein` (`JointRootCert/CloseC10.lean`). Observations in [0,1] with
conditional mean m_t and conditional variance at most s (`eq:c10-variance-contract`); the
coefficients and centres may be predictable, b and v are history-measurable with Σ a_t² ≤ v.
Integrated form over every history event H. The second inequality for Q is pointwise and is a
companion. -/
theorem lem_c10_bernstein
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {a : ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ}
    {b : Ω → ℝ}
    {v : Ω → ℝ}
    {s : ℝ}
    {h : ℝ}
    {u : ℝ}
    (hs : 0 ≤ s)
    (hu : 0 < u)
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (hvar : ∀ (t : ℕ), μ[fun ω => (Y t ω - m t ω) ^ 2 | (↑ℱ : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (ham : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (a t))
    (hbm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] b)
    (hvm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] v)
    (hcm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (c t))
    (hc : ∀ (t : ℕ) (ω : Ω), c t ω ∈ Set.Icc 0 1)
    (hch : ∀ (t : ℕ) (ω : Ω), |c t ω - m t ω| ≤ h)
    (n : ℕ)
    (hb0 : ∀ (ω : Ω), 0 ≤ b ω)
    (hab : ∀ t < n, ∀ (ω : Ω), |a t ω| ≤ b ω)
    (hav : ∀ (ω : Ω), ∑ t ∈ Finset.range n, a t ω ^ 2 ≤ v ω)
    {H : Set Ω}
    (hH : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] H) :
      μ.real
          ({ω |
              √(2 * (s * v ω) * u) + b ω * u / 3 < ∑ t ∈ Finset.range n, a t ω * (Y t ω - m t ω) ∨
                (s + h ^ 2) * v ω + √(2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) + b ω ^ 2 * u / 3 <
                  ∑ t ∈ Finset.range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} ∩
            H) ≤
        2 * Real.exp (-u) * μ.real H :=
  @CloseC10.c10_bernstein Ω m0 μ _ ℱ Y m a c b v s h u hs hu hYm hY hmm hm hmean hvar ham hbm hvm hcm hc hch n hb0 hab hav H hH

/-- Companion to Lemma D.16 `lem:c10-bernstein`: the bound `eq:c10-mean-upper` alone, with probability
e^{−u}. Lean: `CloseC10.c10_bernstein_mean` (`JointRootCert/CloseC10.lean`). -/
theorem lem_c10_bernstein_mean
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {a : ℕ → Ω → ℝ}
    {b : Ω → ℝ}
    {v : Ω → ℝ}
    {s : ℝ}
    {u : ℝ}
    (hs : 0 ≤ s)
    (hu : 0 < u)
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (hvar : ∀ (t : ℕ), μ[fun ω => (Y t ω - m t ω) ^ 2 | (↑ℱ : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (ham : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (a t))
    (hbm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] b)
    (hvm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] v)
    (n : ℕ)
    (hb0 : ∀ (ω : Ω), 0 ≤ b ω)
    (hab : ∀ t < n, ∀ (ω : Ω), |a t ω| ≤ b ω)
    (hav : ∀ (ω : Ω), ∑ t ∈ Finset.range n, a t ω ^ 2 ≤ v ω) :
      μ[{ω | √(2 * (s * v ω) * u) + b ω * u / 3 < ∑ t ∈ Finset.range n, a t ω * (Y t ω - m t ω)}.indicator fun x => 1 |
          (↑ℱ : ℕ → MeasurableSpace Ω) 0] ≤ᵐ[μ]
        fun x => Real.exp (-u) :=
  @CloseC10.c10_bernstein_mean Ω m0 μ _ ℱ Y m a b v s u hs hu hYm hY hmm hm hmean hvar ham hbm hvm n hb0 hab hav

/-- Companion to Lemma D.16 `lem:c10-bernstein`: the first inequality of `eq:c10-Q-upper` alone, with
probability e^{−u}. Lean: `CloseC10.c10_bernstein_resid` (`JointRootCert/CloseC10.lean`). -/
theorem lem_c10_bernstein_resid
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {a : ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ}
    {b : Ω → ℝ}
    {v : Ω → ℝ}
    {s : ℝ}
    {h : ℝ}
    {u : ℝ}
    (hs : 0 ≤ s)
    (hu : 0 < u)
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (hvar : ∀ (t : ℕ), μ[fun ω => (Y t ω - m t ω) ^ 2 | (↑ℱ : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (ham : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (a t))
    (hbm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] b)
    (hvm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] v)
    (hcm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (c t))
    (hc : ∀ (t : ℕ) (ω : Ω), c t ω ∈ Set.Icc 0 1)
    (hch : ∀ (t : ℕ) (ω : Ω), |c t ω - m t ω| ≤ h)
    (n : ℕ)
    (hb0 : ∀ (ω : Ω), 0 ≤ b ω)
    (hab : ∀ t < n, ∀ (ω : Ω), |a t ω| ≤ b ω)
    (hav : ∀ (ω : Ω), ∑ t ∈ Finset.range n, a t ω ^ 2 ≤ v ω) :
      μ[{ω |
                (s + h ^ 2) * v ω + √(2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) + b ω ^ 2 * u / 3 <
                  ∑ t ∈ Finset.range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2}.indicator
            fun x => 1 |
          (↑ℱ : ℕ → MeasurableSpace Ω) 0] ≤ᵐ[μ]
        fun x => Real.exp (-u) :=
  @CloseC10.c10_bernstein_resid Ω m0 μ _ ℱ Y m a c b v s h u hs hu hYm hY hmm hm hmean hvar ham hbm hvm hcm hc hch n hb0 hab hav

/-- Companion to Lemma D.16 `lem:c10-bernstein`: the second, pointwise inequality of `eq:c10-Q-upper`.
Lean: `CloseC10.c10_Q_upper_second` (`JointRootCert/CloseC10.lean`). -/
theorem lem_c10_bernstein_Q_second
    {b : ℝ}
    {W : ℝ}
    {u : ℝ}
    (hW : 0 ≤ W)
    (hu : 0 ≤ u) :
      W + √(2 * (b ^ 2 * W) * u) + b ^ 2 * u / 3 ≤ 2 * W + 5 / 6 * b ^ 2 * u :=
  @CloseC10.c10_Q_upper_second b W u hW hu

/-! ### `lem:c10-power`: Lemma D.17 (A sufficient empirical acceptance margin) -/

/-- **Lemma D.17** `lem:c10-power`: A sufficient empirical acceptance margin.

Manuscript: On a pilot with ‖c − θ‖_∞ ≤ ε/8, take u ≥ T_j. For one contrast, except with
conditional probability 2e^{−u}, μ̂ − gᵀθ + R_E(T_j) ≤ 5√(Wu) + 7bu with W = (s_* + ε²/64)v. In
particular its empirical test accepts whenever the right side is at most m_z/2.

Lean: `CloseC10.c10_power` (`JointRootCert/CloseC10.lean`). H is an event of the planning history
on which the pilot is good; the frozen raw coefficients satisfy |a_t| ≤ b, Σ|a_t| ≤ 2 (‖g‖₁ = 2)
and the grid conditions 2^{−j} ≤ b ≤ 1; 1 ≤ T_j ≤ u. The bound is P(H ∩ {the inequality fails}) ≤
2e^{−u} P(H). -/
theorem lem_c10_power
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → Ω → ℝ}
    {m : ℕ → Ω → ℝ}
    {a : ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ}
    {b : Ω → ℝ}
    {len : Ω → ℕ}
    {H : Set Ω}
    {s : ℝ}
    {ε : ℝ}
    {T : ℝ}
    {u : ℝ}
    (j : ℕ)
    (hs : 0 ≤ s)
    (hε : 0 ≤ ε)
    (hT : 1 ≤ T)
    (hTu : T ≤ u)
    (hYm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] (Y t))
    (hY : ∀ (t : ℕ) (ω : Ω), Y t ω ∈ Set.Icc 0 1)
    (hmm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (m t))
    (hm : ∀ (t : ℕ) (ω : Ω), m t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (t : ℕ), μ[Y t | (↑ℱ : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] m t)
    (hvar : ∀ (t : ℕ), μ[fun ω => (Y t ω - m t ω) ^ 2 | (↑ℱ : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (ham : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] (a t))
    (hcm : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] (c t))
    (hc : ∀ (t : ℕ) (ω : Ω), c t ω ∈ Set.Icc 0 1)
    (hbm : Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] b)
    (hlen : ∀ (k : ℕ), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] {ω | len ω = k})
    (hH : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] H)
    (hHb : ∀ ω ∈ H, 0 < b ω ∧ b ω ≤ 1 ∧ 1 / 2 ^ j ≤ b ω ∧ ∀ t < len ω, |a t ω| ≤ b ω)
    (hHa : ∀ ω ∈ H, ∑ t ∈ Finset.range (len ω), |a t ω| ≤ 2)
    (hHc : ∀ ω ∈ H, ∀ t < len ω, |c t ω - m t ω| ≤ ε / 8) :
      (μ : Set Ω → ℝ≥0∞)
          (H ∩
            {ω |
              5 * √(((s + ε ^ 2 / 64) * ∑ t ∈ Finset.range (len ω), a t ω ^ 2) * u) + 7 * b ω * u <
                ∑ t ∈ Finset.range (len ω), a t ω * (Y t ω - m t ω) +
                  NewC10.RE (b ω) (∑ t ∈ Finset.range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j}) ≤
        ENNReal.ofReal (2 * Real.exp (-u)) * (μ : Set Ω → ℝ≥0∞) H :=
  @CloseC10.c10_power Ω m0 μ _ ℱ Y m a c b len H s ε T u j hs hε hT hTu hYm hY hmm hm hmean hvar ham hcm hc hbm hlen hH hHb hHa hHc

/-- Companion to Lemma D.17 `lem:c10-power`: the acceptance assertion: if the right side is at most
m_z/2 and the true margin is at least m_z/2, the test μ̂ + R_E(T_j) ≤ ε accepts. Lean:
`CloseC10.c10_power_accept` (`JointRootCert/CloseC10.lean`). -/
theorem lem_c10_power_accept
    {muhat : ℝ}
    {gθ : ℝ}
    {R : ℝ}
    {rhs : ℝ}
    {mz : ℝ}
    {ε : ℝ}
    (h : muhat - gθ + R ≤ rhs)
    (hr : rhs ≤ mz / 2)
    (hmarg : mz / 2 ≤ ε - gθ) :
      muhat + R ≤ ε :=
  @CloseC10.c10_power_accept muhat gθ R rhs mz ε h hr hmarg

/-- Companion to Lemma D.17 `lem:c10-power`: the deterministic step: on the event of Lemma D.16 the
inequality `eq:c10-power-error` holds. Lean: `NewC10.c10_power_det` (`JointRootCert/NewC10.lean`). -/
theorem lem_c10_power_det
    {b : ℝ}
    {Q : ℝ}
    {T : ℝ}
    {u : ℝ}
    {V : ℝ}
    {Wv : ℝ}
    {D : ℝ}
    {j : ℕ}
    (hb : 0 < b)
    (hb1 : b ≤ 1)
    (hbj : 1 / 2 ^ j ≤ b)
    (hQ0 : 0 ≤ Q)
    (hQb : Q ≤ 2 * b)
    (hT : 1 ≤ T)
    (hTu : T ≤ u)
    (hV0 : 0 ≤ V)
    (hVW : V ≤ Wv)
    (hmean : D ≤ √(2 * V * u) + b * u / 3)
    (hQ : Q ≤ 2 * Wv + 5 / 6 * b ^ 2 * u) :
      D + NewC10.RE b Q T j ≤ 5 * √(Wv * u) + 7 * b * u :=
  @NewC10.c10_power_det b Q T u V Wv D j hb hb1 hbj hQ0 hQb hT hTu hV0 hVW hmean hQ

/-! ### `thm:c10-completion`: Theorem D.18 (Variance-sensitive completion with a Hoeffding fallback) -/

/-- **Theorem D.18** `thm:c10-completion`: Variance-sensitive completion with a Hoeffding fallback.

Manuscript: Under `eq:c9-model` and the variance contract `eq:c10-variance-contract`, the
specified combined policy is δ-safe and returns almost surely. Set γ = 1/(2D) and A_0 = log(4/δ) +
1. Let j_0 ≥ 1 be the first integer with 2^{j_0} ≥ D max{A_0 + 3 j_0 log 2, 2 log(4K)}; t_0 =
2^{j_0}, e_0 = e^{−γ t_0/2}. Conditionally on a fixed initial history of charged cost N_init, the
total observation count τ and the number H of reached epochs obey E[τ | F_init] ≤ N_init + 4t_0 +
2K(j_0+1) + (8/γ + 4K/(γ t_0)) e_0 and E[H | F_init] ≤ j_0 + 1 + 2e_0/(γ t_0); for j ≥ j_0, P{τ >
N_init + 4·2^j + 2K(j+1) | F_init} ≤ e^{−γ 2^j}. For random initial histories, unconditional
expected costs require integrable initial observation and preparation costs.

Lean: `FinalGap.c10_completion_all` (`JointRootCert/FinalGap.lean`). D = min{D_H, D_E} with D_H =
32K/ε², D_E = K(800 s_*/ε² + 32/ε) (`eq:c10-D`). The policy enters as a hypothesis bundle (pilot
and validation blocks under both contracts, frozen candidate passing the gate, ceiling counts, the
design caps R ≤ 2K/ε² and L ≤ K/ε of `eq:c10-design-geometry`, at most n_j validation observations
per outsider, combined test `eq:c10-test`, budgets `eq:c10-budget`, epoch cost ≤ 2·2^j + 2K);
these conditions are in the surrounding text, not in the theorem. The main statement holds for
every ε > 0 and any j_0 ≥ 1 satisfying `eq:c10-j0`, with a deterministic N_init (unconditional
form); the companion with the first j_0 proves that it exists. The bundle is shown satisfiable on
Bernoulli tables. The form conditional on F_init events and the random-initial-cost clause are not
restated for this policy (they are for Theorem D.12). -/
theorem thm_c10_completion
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    {s : ℝ}
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hs : 0 ≤ s)
    (Pf : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yp : ℕ → ℕ → Ω → ℝ)
    (Ip : ℕ → Ω → ℕ → ι)
    (Np : ℕ → Ω → ℕ)
    (hCp : ∀ (j : ℕ), NewDF.Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hvarp : ∀ (j t : ℕ), μ[fun ω => (Yp j t ω - θ (Ip j ω t)) ^ 2 | (↑(Pf j) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hNp : ∀ (j : ℕ) (ω : Ω) (i : ι), 2 ^ j / (↑(Fintype.card ι) : ℝ) ≤ (↑(NewDF.cnt (Ip j ω) (Np j ω) i) : ℝ))
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hvar : ∀ (j t : ℕ), μ[fun ω => (Y j t ω - θ (I j ω t)) ^ 2 | (↑(ℱ j) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hpil : ∀ (j : ℕ) (i : ι),
  Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < w j ω i ∧ 2 ^ j * w j ω i ≤ (↑(NewDF.cnt (I j ω) (N j ω) i) : ℝ))
    (hscore : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    NewDF.cscore (NewDF.contrast (p j ω z) z) (w j ω)
        (ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i) ≤
      2 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (hrange : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι),
      NewDF.contrast (p j ω z) z i ≠ 0 →
        |NewDF.contrast (p j ω z) z i| /
            (w j ω i * (ε - ∑ x, NewDF.contrast (p j ω z) z x * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) x)) ≤
          (↑(Fintype.card ι) : ℝ) / ε)
    (hNz : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), (↑(NewDF.cnt (I j ω) (N j ω) z) : ℝ) ≤ 2 ^ j)
    (reach : ℕ → Set Ω)
    (hreachp : ∀ (j : ℕ), MeasurableSet[(↑(Pf j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (hreachv : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) ≤ T j)
    (hT2 : ∀ (j : ℕ), T j ≤ Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) + 1)
    (hfail : ∀ (j : ℕ),
  reach (j + 1) ⊆
    reach j ∩
      {ω |
        ¬CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω) (I j ω)
            (N j ω) fun t => Y j t ω})
    (hcost : ∀ (j : ℕ) (ω : Ω), (↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ) ≤ 2 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ))
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    {D : ℝ}
    (hDdef : D = min (32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2) ((↑(Fintype.card ι) : ℝ) * (800 * s / ε ^ 2 + 32 / ε)))
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (4 * (↑(Fintype.card ι) : ℝ))) ≤ 2 ^ j0) :
      (μ : Set Ω → ℝ≥0∞)
            (⋃ j,
              reach j ∩
                {ω |
                  NewDF.Incorrect θ ε (supp (act j ω)) ∧
                    CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω)
                      (I j ω) (N j ω) fun t => Y j t ω}) ≤
          ENNReal.ofReal δ ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ j, reach j) = 0 ∧
          ∫⁻ (ω : Ω), ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
              ENNReal.ofReal ((↑j0 : ℝ) + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2)) / (1 / (2 * D) * 2 ^ j0)) ∧
            ∫⁻ (ω : Ω),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (1 / (2 * D)) + 4 * (↑(Fintype.card ι) : ℝ) / (1 / (2 * D) * 2 ^ j0)) *
                      Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (μ : Set Ω → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ), (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω} ≤
                    ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) :=
  @FinalGap.c10_completion_all Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ s hε hδ0 hδ1 hs Pf Yp Ip Np hCp hvarp hNp ℱ Y I N hC hvar hpil act hact p hp hmix w hgate hw hscore hrange hNz reach hreachp hreachv T hT1 hT2 hfail hcost Ninit hNinit j0 hj0 D hDdef hj0'

/-- Companion to Theorem D.18 `thm:c10-completion`: as worded: the first integer j_0 ≥ 1 satisfying
`eq:c10-j0` exists, and the five conclusions hold with it. Lean: `FinalGap.c10_completion_first`
(`JointRootCert/FinalGap.lean`). -/
theorem thm_c10_completion_first
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    {s : ℝ}
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hs : 0 ≤ s)
    (Pf : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yp : ℕ → ℕ → Ω → ℝ)
    (Ip : ℕ → Ω → ℕ → ι)
    (Np : ℕ → Ω → ℕ)
    (hCp : ∀ (j : ℕ), NewDF.Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hvarp : ∀ (j t : ℕ), μ[fun ω => (Yp j t ω - θ (Ip j ω t)) ^ 2 | (↑(Pf j) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hNp : ∀ (j : ℕ) (ω : Ω) (i : ι), 2 ^ j / (↑(Fintype.card ι) : ℝ) ≤ (↑(NewDF.cnt (Ip j ω) (Np j ω) i) : ℝ))
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hvar : ∀ (j t : ℕ), μ[fun ω => (Y j t ω - θ (I j ω t)) ^ 2 | (↑(ℱ j) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hpil : ∀ (j : ℕ) (i : ι),
  Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < w j ω i ∧ 2 ^ j * w j ω i ≤ (↑(NewDF.cnt (I j ω) (N j ω) i) : ℝ))
    (hscore : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    NewDF.cscore (NewDF.contrast (p j ω z) z) (w j ω)
        (ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i) ≤
      2 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (hrange : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι),
      NewDF.contrast (p j ω z) z i ≠ 0 →
        |NewDF.contrast (p j ω z) z i| /
            (w j ω i * (ε - ∑ x, NewDF.contrast (p j ω z) z x * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) x)) ≤
          (↑(Fintype.card ι) : ℝ) / ε)
    (hNz : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), (↑(NewDF.cnt (I j ω) (N j ω) z) : ℝ) ≤ 2 ^ j)
    (reach : ℕ → Set Ω)
    (hreachp : ∀ (j : ℕ), MeasurableSet[(↑(Pf j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (hreachv : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) ≤ T j)
    (hT2 : ∀ (j : ℕ), T j ≤ Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) + 1)
    (hfail : ∀ (j : ℕ),
  reach (j + 1) ⊆
    reach j ∩
      {ω |
        ¬CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω) (I j ω)
            (N j ω) fun t => Y j t ω})
    (hcost : ∀ (j : ℕ) (ω : Ω), (↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ) ≤ 2 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ))
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {D : ℝ}
    (hDdef : D = min (32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2) ((↑(Fintype.card ι) : ℝ) * (800 * s / ε ^ 2 + 32 / ε))) :
      ∃ j0,
        FinalGap.IsFirstThr D (Real.log (4 / δ) + 1) (2 * Real.log (4 * (↑(Fintype.card ι) : ℝ))) j0 ∧
          (μ : Set Ω → ℝ≥0∞)
                (⋃ j,
                  reach j ∩
                    {ω |
                      NewDF.Incorrect θ ε (supp (act j ω)) ∧
                        CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω)
                          (I j ω) (N j ω) fun t => Y j t ω}) ≤
              ENNReal.ofReal δ ∧
            (μ : Set Ω → ℝ≥0∞) (⋂ j, reach j) = 0 ∧
              ∫⁻ (ω : Ω), ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
                  ENNReal.ofReal ((↑j0 : ℝ) + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2)) / (1 / (2 * D) * 2 ^ j0)) ∧
                ∫⁻ (ω : Ω),
                      ENNReal.ofReal Ninit +
                        ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                    ENNReal.ofReal
                      (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                        (8 / (1 / (2 * D)) + 4 * (↑(Fintype.card ι) : ℝ) / (1 / (2 * D) * 2 ^ j0)) *
                          Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
                  ∀ (j : ℕ),
                    j0 ≤ j →
                      (μ : Set Ω → ℝ≥0∞)
                          {ω |
                            ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                              ENNReal.ofReal Ninit +
                                ∑' (i : ℕ),
                                  (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω} ≤
                        ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) :=
  @FinalGap.c10_completion_first Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ s hε hδ0 hδ1 hs Pf Yp Ip Np hCp hvarp hNp ℱ Y I N hC hvar hpil act hact p hp hmix w hgate hw hscore hrange hNz reach hreachp hreachv T hT1 hT2 hfail hcost Ninit hNinit D hDdef

/-- Companion to Theorem D.18 `thm:c10-completion`: the form with D = min{D_H, D_E} under the extra
hypothesis ε ≤ 1. Lean: `CloseC10.c10_completion` (`JointRootCert/CloseC10.lean`). -/
theorem thm_c10_completion_variance
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    {s : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hs : 0 ≤ s)
    (Pf : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yp : ℕ → ℕ → Ω → ℝ)
    (Ip : ℕ → Ω → ℕ → ι)
    (Np : ℕ → Ω → ℕ)
    (hCp : ∀ (j : ℕ), NewDF.Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hvarp : ∀ (j t : ℕ), μ[fun ω => (Yp j t ω - θ (Ip j ω t)) ^ 2 | (↑(Pf j) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hNp : ∀ (j : ℕ) (ω : Ω) (i : ι), 2 ^ j / (↑(Fintype.card ι) : ℝ) ≤ (↑(NewDF.cnt (Ip j ω) (Np j ω) i) : ℝ))
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hvar : ∀ (j t : ℕ), μ[fun ω => (Y j t ω - θ (I j ω t)) ^ 2 | (↑(ℱ j) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hpil : ∀ (j : ℕ) (i : ι),
  Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < w j ω i ∧ 2 ^ j * w j ω i ≤ (↑(NewDF.cnt (I j ω) (N j ω) i) : ℝ))
    (hscore : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    NewDF.cscore (NewDF.contrast (p j ω z) z) (w j ω)
        (ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i) ≤
      2 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (hrange : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι),
      NewDF.contrast (p j ω z) z i ≠ 0 →
        |NewDF.contrast (p j ω z) z i| /
            (w j ω i * (ε - ∑ x, NewDF.contrast (p j ω z) z x * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) x)) ≤
          (↑(Fintype.card ι) : ℝ) / ε)
    (hNz : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), (↑(NewDF.cnt (I j ω) (N j ω) z) : ℝ) ≤ 2 ^ j)
    (reach : ℕ → Set Ω)
    (hreachp : ∀ (j : ℕ), MeasurableSet[(↑(Pf j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (hreachv : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) ≤ T j)
    (hT2 : ∀ (j : ℕ), T j ≤ Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) + 1)
    (hfail : ∀ (j : ℕ),
  reach (j + 1) ⊆
    reach j ∩
      {ω |
        ¬CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω) (I j ω)
            (N j ω) fun t => Y j t ω})
    (hcost : ∀ (j : ℕ) (ω : Ω), (↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ) ≤ 2 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ))
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    {D : ℝ}
    (hDdef : D = min (32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2) ((↑(Fintype.card ι) : ℝ) * (800 * s / ε ^ 2 + 32 / ε)))
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (4 * (↑(Fintype.card ι) : ℝ))) ≤ 2 ^ j0) :
      (μ : Set Ω → ℝ≥0∞)
            (⋃ j,
              reach j ∩
                {ω |
                  NewDF.Incorrect θ ε (supp (act j ω)) ∧
                    CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω)
                      (I j ω) (N j ω) fun t => Y j t ω}) ≤
          ENNReal.ofReal δ ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ j, reach j) = 0 ∧
          ∫⁻ (ω : Ω), ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
              ENNReal.ofReal ((↑j0 : ℝ) + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2)) / (1 / (2 * D) * 2 ^ j0)) ∧
            ∫⁻ (ω : Ω),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (1 / (2 * D)) + 4 * (↑(Fintype.card ι) : ℝ) / (1 / (2 * D) * 2 ^ j0)) *
                      Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (μ : Set Ω → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ), (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω} ≤
                    ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) :=
  @CloseC10.c10_completion Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ s hε hε1 hδ0 hδ1 hs Pf Yp Ip Np hCp hvarp hNp ℱ Y I N hC hvar hpil act hact p hp hmix w hgate hw hscore hrange hNz reach hreachp hreachv T hT1 hT2 hfail hcost Ninit hNinit j0 hj0 D hDdef hj0'

/-- Companion to Theorem D.18 `thm:c10-completion`: the Hoeffding branch D = D_H = 32K/ε², with no
variance contract. Lean: `CloseC10.c10_completion_hoeffding` (`JointRootCert/CloseC10.lean`). -/
theorem thm_c10_completion_hoeffding
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (Pf : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yp : ℕ → ℕ → Ω → ℝ)
    (Ip : ℕ → Ω → ℕ → ι)
    (Np : ℕ → Ω → ℕ)
    (hCp : ∀ (j : ℕ), NewDF.Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hNp : ∀ (j : ℕ) (ω : Ω) (i : ι), 2 ^ j / (↑(Fintype.card ι) : ℝ) ≤ (↑(NewDF.cnt (Ip j ω) (Np j ω) i) : ℝ))
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Y : ℕ → ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ → ι)
    (N : ℕ → Ω → ℕ)
    (hC : ∀ (j : ℕ), NewDF.Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hpil : ∀ (j : ℕ) (i : ι),
  Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∉ supp (act j ω), NewDF.IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < w j ω i ∧ 2 ^ j * w j ω i ≤ (↑(NewDF.cnt (I j ω) (N j ω) i) : ℝ))
    (hscore : ∀ (j : ℕ) (ω : Ω),
  ∀ z ∉ supp (act j ω),
    NewDF.cscore (NewDF.contrast (p j ω z) z) (w j ω)
        (ε - ∑ i, NewDF.contrast (p j ω z) z i * NewDF.ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i) ≤
      2 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (reach : ℕ → Set Ω)
    (hreachp : ∀ (j : ℕ), MeasurableSet[(↑(Pf j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (hreachv : ∀ (j : ℕ), MeasurableSet[(↑(ℱ j) : ℕ → MeasurableSpace Ω) 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ (j : ℕ), Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) ≤ T j)
    (hT2 : ∀ (j : ℕ), T j ≤ Real.log (((↑j : ℝ) + 2) / (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)))) + 1)
    (hfail : ∀ (j : ℕ),
  reach (j + 1) ⊆
    reach j ∩
      {ω |
        ¬CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω) (I j ω)
            (N j ω) fun t => Y j t ω})
    (hcost : ∀ (j : ℕ) (ω : Ω), (↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ) ≤ 2 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ))
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    {D : ℝ}
    (hDdef : D = 32 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (4 * (↑(Fintype.card ι) : ℝ))) ≤ 2 ^ j0) :
      (μ : Set Ω → ℝ≥0∞)
            (⋃ j,
              reach j ∩
                {ω |
                  NewDF.Incorrect θ ε (supp (act j ω)) ∧
                    CloseC10.Accept10 supp ε (T j) j (act j ω) (p j ω) (NewDF.ybar (Ip j ω) (Np j ω) fun t => Yp j t ω)
                      (I j ω) (N j ω) fun t => Y j t ω}) ≤
          ENNReal.ofReal δ ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ j, reach j) = 0 ∧
          ∫⁻ (ω : Ω), ∑' (j : ℕ), (reach j).indicator (fun x => 1) ω ∂μ ≤
              ENNReal.ofReal ((↑j0 : ℝ) + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2)) / (1 / (2 * D) * 2 ^ j0)) ∧
            ∫⁻ (ω : Ω),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ), (reach j).indicator (fun ω => ENNReal.ofReal ((↑(Np j ω) : ℝ) + (↑(N j ω) : ℝ))) ω ∂μ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (1 / (2 * D)) + 4 * (↑(Fintype.card ι) : ℝ) / (1 / (2 * D) * 2 ^ j0)) *
                      Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (μ : Set Ω → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑(Fintype.card ι) : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ), (reach i).indicator (fun ω => ENNReal.ofReal ((↑(Np i ω) : ℝ) + (↑(N i ω) : ℝ))) ω} ≤
                    ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) :=
  @CloseC10.c10_completion_hoeffding Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ hε hδ0 hδ1 Pf Yp Ip Np hCp hNp ℱ Y I N hC hpil act hact p hp hmix w hgate hw hscore reach hreachp hreachv T hT1 hT2 hfail hcost Ninit hNinit j0 hj0 D hDdef hj0'

/-- Companion to Theorem D.18 `thm:c10-completion`: the variance-sensitive epoch-failure bound 4K
e^{−n/D_E} used in the proof. Lean: `CloseC10.c10_epoch_fail_E` (`JointRootCert/CloseC10.lean`). -/
theorem thm_c10_completion_epoch_fail
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsFiniteMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {s : ℝ}
    {n : ℝ}
    {T : ℝ}
    {j : ℕ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hs : 0 ≤ s)
    (hn : 0 < n)
    (hT : 1 ≤ T)
    (hnT : (↑(Fintype.card ι) : ℝ) * (800 * s / ε ^ 2 + 32 / ε) * T ≤ n)
    {Pf : MeasureTheory.Filtration ℕ m0}
    {Yp : ℕ → Ω → ℝ}
    {Ip : Ω → ℕ → ι}
    {Np : Ω → ℕ}
    (hCp : NewDF.Contract μ Pf Yp θ Ip Np)
    (hvarp : ∀ (t : ℕ), μ[fun ω => (Yp t ω - θ (Ip ω t)) ^ 2 | (↑Pf : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hNp : ∀ (ω : Ω) (i : ι), n / (↑(Fintype.card ι) : ℝ) ≤ (↑(NewDF.cnt (Ip ω) (Np ω) i) : ℝ))
    {ℱ : MeasureTheory.Filtration ℕ m0}
    {Y : ℕ → Ω → ℝ}
    {I : Ω → ℕ → ι}
    {N : Ω → ℕ}
    (hC : NewDF.Contract μ ℱ Y θ I N)
    (hvar : ∀ (t : ℕ), μ[fun ω => (Y t ω - θ (I ω t)) ^ 2 | (↑ℱ : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hpil : ∀ (i : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => NewDF.ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
    {act : Ω → A}
    (hact : ∀ (a : A), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] {ω | act ω = a})
    {p : Ω → ι → ι → ℝ}
    (hp : ∀ (z y : ι), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) 0] fun ω => p ω z y)
    (hmix : ∀ (ω : Ω), ∀ z ∉ supp (act ω), NewDF.IsMix (supp (act ω)) (p ω z))
    {w : Ω → ι → ℝ}
    (hgate : ∀ (ω : Ω),
  ∀ z ∉ supp (act ω), ε / 2 ≤ ε - ∑ i, NewDF.contrast (p ω z) z i * NewDF.ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
    (hw : ∀ (ω : Ω),
  ∀ z ∉ supp (act ω),
    ∀ (i : ι), NewDF.contrast (p ω z) z i ≠ 0 → 0 < w ω i ∧ n * w ω i ≤ (↑(NewDF.cnt (I ω) (N ω) i) : ℝ))
    (hscore : ∀ (ω : Ω),
  ∀ z ∉ supp (act ω),
    NewDF.cscore (NewDF.contrast (p ω z) z) (w ω)
        (ε - ∑ i, NewDF.contrast (p ω z) z i * NewDF.ybar (Ip ω) (Np ω) (fun t => Yp t ω) i) ≤
      2 * (↑(Fintype.card ι) : ℝ) / ε ^ 2)
    (hrange : ∀ (ω : Ω),
  ∀ z ∉ supp (act ω),
    ∀ (i : ι),
      NewDF.contrast (p ω z) z i ≠ 0 →
        |NewDF.contrast (p ω z) z i| /
            (w ω i * (ε - ∑ x, NewDF.contrast (p ω z) z x * NewDF.ybar (Ip ω) (Np ω) (fun t => Yp t ω) x)) ≤
          (↑(Fintype.card ι) : ℝ) / ε)
    (hNz : ∀ (ω : Ω), ∀ z ∉ supp (act ω), (↑(NewDF.cnt (I ω) (N ω) z) : ℝ) ≤ 2 ^ j)
    {R : Set Ω}
    (hRp : MeasurableSet[(↑Pf : ℕ → MeasurableSpace Ω) 0] R)
    (hRv : MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) 0] R) :
      (μ : Set Ω → ℝ≥0∞)
          (R ∩
            {ω |
              ¬CloseC10.Accept10 supp ε T j (act ω) (p ω) (NewDF.ybar (Ip ω) (Np ω) fun t => Yp t ω) (I ω) (N ω) fun t =>
                  Y t ω}) ≤
        ENNReal.ofReal
            (4 * (↑(Fintype.card ι) : ℝ) * Real.exp (-(n / ((↑(Fintype.card ι) : ℝ) * (800 * s / ε ^ 2 + 32 / ε))))) *
          (μ : Set Ω → ℝ≥0∞) R :=
  @CloseC10.c10_epoch_fail_E Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε s n T j hε hε1 hs hn hT hnT Pf Yp Ip Np hCp hvarp hNp ℱ Y I N hC hvar hpil act hact p hp hmix w hgate hw hscore hrange hNz R hRp hRv

/-- Companion to Theorem D.18 `thm:c10-completion`: the hypothesis bundle is satisfiable: the fallback
policy on independent Bernoulli observations (s = 1/4), for ε ≤ 1. Lean:
`FinalGap.InstC10.c10_completion_bernoulli` (`JointRootCert/FinalGap.lean`). -/
theorem thm_c10_completion_bernoulli
    {K : ℕ}
    [NeZero K]
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {j0 : ℕ}
    (hj0 : 1 ≤ j0)
    {D : ℝ}
    (hDdef : D = min (32 * (↑K : ℝ) / ε ^ 2) ((↑K : ℝ) * (800 * (1 / 4) / ε ^ 2 + 32 / ε)))
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * (↑j0 : ℝ) * Real.log 2) (2 * Real.log (4 * (↑K : ℝ))) ≤ 2 ^ j0) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
            (⋃ j,
              FinalGap.InstC10.reach ε δ j ∩
                {ω |
                  NewDF.Incorrect θ ε (FinalGap.InstC10.supp1 (FinalGap.InstC10.act j ω)) ∧
                    CloseC10.Accept10 FinalGap.InstC10.supp1 ε (FinalGap.InstC10.Tb δ j) j (FinalGap.InstC10.act j ω)
                      (FinalGap.InstC10.pmix j ω) (FinalGap.InstC10.pbar j ω) (FinalGap.InstC10.rr K)
                      (K * FinalGap.InstC10.nj K j) fun t => FinalGap.InstC10.Yv j t ω}) ≤
          ENNReal.ofReal δ ∧
        (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞) (⋂ j, FinalGap.InstC10.reach ε δ j) = 0 ∧
          ∫⁻ (ω : CloseC12.Slot K → ℝ),
                ∑' (j : ℕ), (FinalGap.InstC10.reach ε δ j).indicator (fun x => 1) ω ∂CloseC12.bernSpace θ ≤
              ENNReal.ofReal ((↑j0 : ℝ) + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2)) / (1 / (2 * D) * 2 ^ j0)) ∧
            ∫⁻ (ω : CloseC12.Slot K → ℝ),
                  ENNReal.ofReal Ninit +
                    ∑' (j : ℕ),
                      (FinalGap.InstC10.reach ε δ j).indicator
                        (fun x =>
                          ENNReal.ofReal ((↑(K * FinalGap.InstC10.nj K j) : ℝ) + (↑(K * FinalGap.InstC10.nj K j) : ℝ)))
                        ω ∂CloseC12.bernSpace θ ≤
                ENNReal.ofReal
                  (Ninit + 4 * 2 ^ j0 + 2 * (↑K : ℝ) * ((↑j0 : ℝ) + 1) +
                    (8 / (1 / (2 * D)) + 4 * (↑K : ℝ) / (1 / (2 * D) * 2 ^ j0)) * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
              ∀ (j : ℕ),
                j0 ≤ j →
                  (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
                      {ω |
                        ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑K : ℝ) * ((↑j : ℝ) + 1)) <
                          ENNReal.ofReal Ninit +
                            ∑' (i : ℕ),
                              (FinalGap.InstC10.reach ε δ i).indicator
                                (fun x =>
                                  ENNReal.ofReal
                                    ((↑(K * FinalGap.InstC10.nj K i) : ℝ) + (↑(K * FinalGap.InstC10.nj K i) : ℝ)))
                                ω} ≤
                    ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) :=
  @FinalGap.InstC10.c10_completion_bernoulli K _ θ hθ ε δ hε hε1 hδ0 hδ1 Ninit hNinit j0 hj0 D hDdef hj0'

/-- Companion to Theorem D.18 `thm:c10-completion`: the Bernoulli instance for every ε > 0 with the
first j_0, no hypothesis beyond the parameter ranges. Lean:
`FinalGap.InstC10.c10_completion_bernoulli_first` (`JointRootCert/FinalGap.lean`). -/
theorem thm_c10_completion_bernoulli_first
    {K : ℕ}
    [NeZero K]
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    {Ninit : ℝ}
    (hNinit : 0 ≤ Ninit)
    {D : ℝ}
    (hDdef : D = min (32 * (↑K : ℝ) / ε ^ 2) ((↑K : ℝ) * (800 * (1 / 4) / ε ^ 2 + 32 / ε))) :
      ∃ j0,
        FinalGap.IsFirstThr D (Real.log (4 / δ) + 1) (2 * Real.log (4 * (↑K : ℝ))) j0 ∧
          (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
                (⋃ j,
                  FinalGap.InstC10.reach ε δ j ∩
                    {ω |
                      NewDF.Incorrect θ ε (FinalGap.InstC10.supp1 (FinalGap.InstC10.act j ω)) ∧
                        CloseC10.Accept10 FinalGap.InstC10.supp1 ε (FinalGap.InstC10.Tb δ j) j (FinalGap.InstC10.act j ω)
                          (FinalGap.InstC10.pmix j ω) (FinalGap.InstC10.pbar j ω) (FinalGap.InstC10.rr K)
                          (K * FinalGap.InstC10.nj K j) fun t => FinalGap.InstC10.Yv j t ω}) ≤
              ENNReal.ofReal δ ∧
            (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞) (⋂ j, FinalGap.InstC10.reach ε δ j) = 0 ∧
              ∫⁻ (ω : CloseC12.Slot K → ℝ),
                    ∑' (j : ℕ), (FinalGap.InstC10.reach ε δ j).indicator (fun x => 1) ω ∂CloseC12.bernSpace θ ≤
                  ENNReal.ofReal ((↑j0 : ℝ) + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2)) / (1 / (2 * D) * 2 ^ j0)) ∧
                ∫⁻ (ω : CloseC12.Slot K → ℝ),
                      ENNReal.ofReal Ninit +
                        ∑' (j : ℕ),
                          (FinalGap.InstC10.reach ε δ j).indicator
                            (fun x =>
                              ENNReal.ofReal ((↑(K * FinalGap.InstC10.nj K j) : ℝ) + (↑(K * FinalGap.InstC10.nj K j) : ℝ)))
                            ω ∂CloseC12.bernSpace θ ≤
                    ENNReal.ofReal
                      (Ninit + 4 * 2 ^ j0 + 2 * (↑K : ℝ) * ((↑j0 : ℝ) + 1) +
                        (8 / (1 / (2 * D)) + 4 * (↑K : ℝ) / (1 / (2 * D) * 2 ^ j0)) *
                          Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
                  ∀ (j : ℕ),
                    j0 ≤ j →
                      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
                          {ω |
                            ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (↑K : ℝ) * ((↑j : ℝ) + 1)) <
                              ENNReal.ofReal Ninit +
                                ∑' (i : ℕ),
                                  (FinalGap.InstC10.reach ε δ i).indicator
                                    (fun x =>
                                      ENNReal.ofReal
                                        ((↑(K * FinalGap.InstC10.nj K i) : ℝ) + (↑(K * FinalGap.InstC10.nj K i) : ℝ)))
                                    ω} ≤
                        ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) :=
  @FinalGap.InstC10.c10_completion_bernoulli_first K _ θ hθ ε δ hε hδ0 hδ1 Ninit hNinit D hDdef

/-! ### `thm:c10-lower`: Theorem D.19 (A deterministic-instance lower bound) -/

/-- **Theorem D.19** `thm:c10-lower`: A deterministic-instance lower bound.

Manuscript: Let 0 < ε ≤ 1/4 and 0 < δ < 1/2. Consider two terminals and the two singleton retained
actions. Any adaptive procedure that is δ-safe for every pair of independent identically
distributed [0,1]-valued terminal observation laws, and that returns almost surely at the instance
with both observations identically zero, has E_0 τ ≥ log(1/(2δ))/(8ε). Here τ counts all
observations, including any pilot or exploration.

Lean: `NewC10.c10_lower` (`JointRootCert/NewC10.lean`). Procedures are randomised samplers in tape
form (`Rand.RSampler`, internal randomness of law ν). Safety is assumed only at the two
alternatives in which one terminal is Bernoulli(2ε) and the other identically zero, so the
hypothesis is weaker than the manuscript's. E_0 τ ≤ B is expressed as E_0[τ ∧ n] ≤ B for all n.
The proof obtains the constant 1/(4ε) internally; the statement has the printed 1/(8ε). -/
theorem thm_c10_lower
    {Sd : Type u_2}
    [MeasurableSpace Sd]
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (R : Rand.RSampler Bool Sd)
    {dec : Sd → List Bool → Bool}
    (hdec : ∀ (l : List Bool) (a : Bool), MeasurableSet {s | dec s l = a})
    {ε : ℝ}
    {δ : ℝ}
    {B : ℝ}
    (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4)
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hsafe : ∀ (i : Bool), (Rand.rprobInf ν R (NewC10.altMu i (2 * ε)) fun s => {l | dec s l ≠ i}) ≤ δ)
    (hret : (Rand.rprobInf ν R (fun x => 0) fun x => Set.univ) = 1)
    (hB : ∀ (n : ℕ), Rand.rexpTime ν R (fun x => 0) n ≤ B) :
      Real.log (1 / (2 * δ)) / (8 * ε) ≤ B :=
  @NewC10.c10_lower Sd _ ν _ R dec hdec ε δ B hε hε4 hδ hδ2 hsafe hret hB

/-! ### `lem:c11-single-safety`: Lemma D.20 (Validity and termination) -/

/-- **Lemma D.20** `lem:c11-single-safety`: Validity and termination.

Manuscript: Conditionally on any entry history, the precision routine terminates after finitely
many observations, and its returned interval covers θ_i with conditional probability at least 1 −
η. On coverage, |c − θ_i| ≤ r, U ≤ θ_i + 2r, and L ≥ θ_i − 2r. The observation bound for
termination can be chosen deterministically from r, η, independently of the data.

Lean: `NewC10.c11_single_safety` (`JointRootCert/NewC10.lean`). Stage ℓ has an evaluation
filtration `ℱ ℓ` whose time 0 contains the entry history and the stage's calibration block, and
T_ℓ ≥ log(2(ℓ+2)/η_ℓ), η_ℓ = η/((ℓ+1)(ℓ+2)). The main statement is coverage in integrated form:
for every event H of the entry history and any returning stage with radius ≤ r, the returned
centre misses θ by more than r with probability at most η P(H). Uses η ≤ 1. -/
theorem lem_c11_single_safety
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    {Y : ℕ → ℕ → Ω → ℝ}
    {cal : ℕ → Ω → ℝ}
    {θ : ℝ}
    {r : ℝ}
    {η : ℝ}
    {T : ℕ → ℝ}
    {stop : Ω → ℕ}
    {H : Set Ω}
    (hη : 0 < η)
    (hη1 : η ≤ 1)
    (hT : ∀ (ℓ : ℕ), Real.log (2 * ((↑ℓ : ℝ) + 2) / (η / (((↑ℓ : ℝ) + 1) * ((↑ℓ : ℝ) + 2)))) ≤ T ℓ)
    (hYm : ∀ (ℓ t : ℕ), Measurable[(↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) (t + 1)] (Y ℓ t))
    (hY : ∀ (ℓ t : ℕ) (ω : Ω), Y ℓ t ω ∈ Set.Icc 0 1)
    (hθ : θ ∈ Set.Icc 0 1)
    (hmean : ∀ (ℓ t : ℕ), μ[Y ℓ t | (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun x => θ)
    (hcalm : ∀ (ℓ : ℕ), Measurable[(↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) 0] (cal ℓ))
    (hcal : ∀ (ℓ : ℕ) (ω : Ω), cal ℓ ω ∈ Set.Icc 0 1)
    (hH : ∀ (ℓ : ℕ), MeasurableSet[(↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) 0] H)
    (hstop : ∀ ω ∈ H, NewC10.stageR (Y (stop ω)) (cal (stop ω)) (T (stop ω)) (stop ω) ω ≤ r) :
      (μ : Set Ω → ℝ≥0∞) (H ∩ {ω | r < |NewC10.stageMean (Y (stop ω)) (stop ω) ω - θ|}) ≤
        ENNReal.ofReal η * (μ : Set Ω → ℝ≥0∞) H :=
  @NewC10.c11_single_safety Ω m0 μ _ ℱ Y cal θ r η T stop H hη hη1 hT hYm hY hθ hmean hcalm hcal hH hstop

/-- Companion to Lemma D.20 `lem:c11-single-safety`: on coverage the clipped interval [max 0 (c − r),
min 1 (c + r)] contains θ_i, U ≤ θ_i + 2r and L ≥ θ_i − 2r. Lean: `NewC10.c11_interval`
(`JointRootCert/NewC10.lean`). -/
theorem lem_c11_single_safety_interval
    {c : ℝ}
    {θ : ℝ}
    {r : ℝ}
    (hθ : θ ∈ Set.Icc 0 1)
    (h : |c - θ| ≤ r) :
      θ ∈ Set.Icc (max 0 (c - r)) (min 1 (c + r)) ∧ min 1 (c + r) ≤ θ + 2 * r ∧ θ - 2 * r ≤ max 0 (c - r) :=
  @NewC10.c11_interval c θ r hθ h

/-- Companion to Lemma D.20 `lem:c11-single-safety`: termination: a stage L₀ depending only on r, η
and the budgets at which the Hoeffding radius alone is at most r, whatever the data. Lean:
`NewC10.c11_termination` (`JointRootCert/NewC10.lean`). -/
theorem lem_c11_single_safety_termination
    {Ω : Type u_1}
    {η : ℝ}
    {r : ℝ}
    (hη : 0 < η)
    (hr : 0 < r)
    {T : ℕ → ℝ}
    (hTup : ∀ (ℓ : ℕ), T ℓ ≤ Real.log (2 * ((↑ℓ : ℝ) + 2) / (η / (((↑ℓ : ℝ) + 1) * ((↑ℓ : ℝ) + 2)))) + 1) :
      ∃ L0, ∀ (Y : ℕ → Ω → ℝ) (cal : Ω → ℝ) (ω : Ω), NewC10.stageR Y cal (T L0) L0 ω ≤ r :=
  @NewC10.c11_termination Ω η r hη hr T hTup

/-! ### `thm:c11-single-cost`: Theorem D.21 (Cost of adaptive coordinate precision) -/

/-- **Theorem D.21** `thm:c11-single-cost`: Cost of adaptive coordinate precision.

Manuscript: If N_i(r, η) is the total number of observations in one call, then, conditionally on
every entry history, E N_i(r, η) ≤ 4t_i + (8/γ_i) e_i ≤ B_i(η), where Q_i(η) = A(η) + 2 log 3 + 3
log(32 D_i) + 6 and B_i(η) = 128 D_i Q_i(η) + 16 D_i. For ℓ ≥ h_i, the conditional probability of
reaching stage ℓ + 1 is at most e^{−γ_i 2^ℓ}.

Lean: `FinalGap.c11_single_cost_full` (`JointRootCert/FinalGap.lean`). One call with 0 < r ≤ 1/16,
0 < η < 1; stage ℓ has 2^ℓ calibration and 2^ℓ evaluation observations in [0,1] with conditional
mean θ and conditional variance at most s; `stop` is the first stage with R_ℓ ≤ r. D_i =
`CloseC10.Dr s r` (`eq:c11-D`), γ_i = 1/(2D_i), A(η) = log(8/η) + 1, B_i = `CloseC10.Br`. The
statement asserts that the first integer h_i ≥ 1 of `eq:c11-single-threshold` exists and gives the
three clauses for it, in integrated form over every event H of the entry history. -/
theorem thm_c11_single_cost
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (𝒞 : ℕ → MeasureTheory.Filtration ℕ m0)
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yc : ℕ → ℕ → Ω → ℝ)
    (Ye : ℕ → ℕ → Ω → ℝ)
    (θ : ℝ)
    (s : ℝ)
    (r : ℝ)
    (η : ℝ)
    (T : ℕ → ℝ)
    (stop : Ω → ℕ)
    (H : Set Ω)
    (hr : (0 : ℝ) < r)
    (hr16 : r ≤ (1 / 16 : ℝ))
    (hη : (0 : ℝ) < η)
    (hη1 : η < (1 : ℝ))
    (hs : (0 : ℝ) ≤ s)
    (_hs4 : s ≤ (1 / 4 : ℝ))
    (hθ : θ ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hT : ∀ (ℓ : ℕ),
  Real.log ((2 : ℝ) * ((↑ℓ : ℝ) + (2 : ℝ)) / (η / (((↑ℓ : ℝ) + (1 : ℝ)) * ((↑ℓ : ℝ) + (2 : ℝ))))) ≤ T ℓ ∧
    T ℓ ≤ Real.log ((2 : ℝ) * ((↑ℓ : ℝ) + (2 : ℝ)) / (η / (((↑ℓ : ℝ) + (1 : ℝ)) * ((↑ℓ : ℝ) + (2 : ℝ))))) + (1 : ℝ))
    (hYcm : ∀ (ℓ t : ℕ), Measurable[(↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) (t + (1 : ℕ))] (Yc ℓ t))
    (hYc : ∀ (ℓ t : ℕ) (ω : Ω), Yc ℓ t ω ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hcmean : ∀ (ℓ t : ℕ), μ[Yc ℓ t | (↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun x => θ)
    (hcvar : ∀ (ℓ t : ℕ), μ[fun ω => (Yc ℓ t ω - θ) ^ (2 : ℕ) | (↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hle : ∀ (ℓ t : ℕ), (↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) t ≤ (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) (0 : ℕ))
    (hYem : ∀ (ℓ t : ℕ), Measurable[(↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) (t + (1 : ℕ))] (Ye ℓ t))
    (hYe : ∀ (ℓ t : ℕ) (ω : Ω), Ye ℓ t ω ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hemean : ∀ (ℓ t : ℕ), μ[Ye ℓ t | (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun x => θ)
    (hevar : ∀ (ℓ t : ℕ), μ[fun ω => (Ye ℓ t ω - θ) ^ (2 : ℕ) | (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hH : ∀ (ℓ : ℕ), MeasurableSet[(↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) (0 : ℕ)] H)
    (hstop : (∀ (ω : Ω), NewC10.stageR (Ye (stop ω)) (NewC10.stageMean (Yc (stop ω)) (stop ω)) (T (stop ω)) (stop ω) ω ≤ r) ∧
  ∀ (ω : Ω), ∀ ℓ < stop ω, r < NewC10.stageR (Ye ℓ) (NewC10.stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω) :
      ∃ hi,
        FinalGap.IsFirstThr (CloseC10.Dr s r) (Real.log ((8 : ℝ) / η) + (1 : ℝ)) ((2 : ℝ) * Real.log (3 : ℝ)) hi ∧
          ∫⁻ (ω : Ω) in H, (↑(∑ ℓ ∈ Finset.range (stop ω + (1 : ℕ)), (2 : ℕ) * (2 : ℕ) ^ ℓ) : ℝ≥0∞) ∂μ ≤
              ENNReal.ofReal
                  ((4 : ℝ) * (2 : ℝ) ^ hi +
                    (8 : ℝ) / ((1 : ℝ) / ((2 : ℝ) * CloseC10.Dr s r)) *
                      Real.exp (-((1 : ℝ) / ((2 : ℝ) * CloseC10.Dr s r) * (2 : ℝ) ^ hi) / (2 : ℝ))) *
                (μ : Set Ω → ℝ≥0∞) H ∧
            (4 : ℝ) * (2 : ℝ) ^ hi +
                  (8 : ℝ) / ((1 : ℝ) / ((2 : ℝ) * CloseC10.Dr s r)) *
                    Real.exp (-((1 : ℝ) / ((2 : ℝ) * CloseC10.Dr s r) * (2 : ℝ) ^ hi) / (2 : ℝ)) ≤
                CloseC10.Br η s r ∧
              ∀ (ℓ : ℕ),
                hi ≤ ℓ →
                  (μ : Set Ω → ℝ≥0∞) (H ∩ {ω | ℓ + (1 : ℕ) ≤ stop ω}) ≤
                    ENNReal.ofReal (Real.exp (-((1 : ℝ) / ((2 : ℝ) * CloseC10.Dr s r) * (2 : ℝ) ^ ℓ))) * (μ : Set Ω → ℝ≥0∞) H :=
  @FinalGap.c11_single_cost_full Ω m0 μ _ 𝒞 ℱ Yc Ye θ s r η T stop H hr hr16 hη hη1 hs _hs4 hθ hT hYcm hYc hcmean hcvar hle hYem hYe hemean hevar hH hstop

/-- Companion to Theorem D.21 `thm:c11-single-cost`: the closed bound alone, E[N; H] ≤ B_i(η) P(H),
the form consumed by the C12 and C13 cost theorems. Lean: `CloseC10.c11_single_cost`
(`JointRootCert/CloseC10.lean`). -/
theorem thm_c11_single_cost_closed
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (𝒞 : ℕ → MeasureTheory.Filtration ℕ m0)
    (ℱ : ℕ → MeasureTheory.Filtration ℕ m0)
    (Yc : ℕ → ℕ → Ω → ℝ)
    (Ye : ℕ → ℕ → Ω → ℝ)
    (θ : ℝ)
    (s : ℝ)
    (r : ℝ)
    (η : ℝ)
    (T : ℕ → ℝ)
    (stop : Ω → ℕ)
    (H : Set Ω)
    (hr : (0 : ℝ) < r)
    (hr16 : r ≤ (1 / 16 : ℝ))
    (hη : (0 : ℝ) < η)
    (hη1 : η < (1 : ℝ))
    (hs : (0 : ℝ) ≤ s)
    (_hs4 : s ≤ (1 / 4 : ℝ))
    (hθ : θ ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hT : ∀ (ℓ : ℕ),
  Real.log ((2 : ℝ) * ((↑ℓ : ℝ) + (2 : ℝ)) / (η / (((↑ℓ : ℝ) + (1 : ℝ)) * ((↑ℓ : ℝ) + (2 : ℝ))))) ≤ T ℓ ∧
    T ℓ ≤ Real.log ((2 : ℝ) * ((↑ℓ : ℝ) + (2 : ℝ)) / (η / (((↑ℓ : ℝ) + (1 : ℝ)) * ((↑ℓ : ℝ) + (2 : ℝ))))) + (1 : ℝ))
    (hYcm : ∀ (ℓ t : ℕ), Measurable[(↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) (t + (1 : ℕ))] (Yc ℓ t))
    (hYc : ∀ (ℓ t : ℕ) (ω : Ω), Yc ℓ t ω ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hcmean : ∀ (ℓ t : ℕ), μ[Yc ℓ t | (↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun x => θ)
    (hcvar : ∀ (ℓ t : ℕ), μ[fun ω => (Yc ℓ t ω - θ) ^ (2 : ℕ) | (↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hle : ∀ (ℓ t : ℕ), (↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) t ≤ (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) (0 : ℕ))
    (hYem : ∀ (ℓ t : ℕ), Measurable[(↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) (t + (1 : ℕ))] (Ye ℓ t))
    (hYe : ∀ (ℓ t : ℕ) (ω : Ω), Ye ℓ t ω ∈ Set.Icc (0 : ℝ) (1 : ℝ))
    (hemean : ∀ (ℓ t : ℕ), μ[Ye ℓ t | (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun x => θ)
    (hevar : ∀ (ℓ t : ℕ), μ[fun ω => (Ye ℓ t ω - θ) ^ (2 : ℕ) | (↑(ℱ ℓ) : ℕ → MeasurableSpace Ω) t] ≤ᵐ[μ] fun x => s)
    (hH : ∀ (ℓ : ℕ), MeasurableSet[(↑(𝒞 ℓ) : ℕ → MeasurableSpace Ω) (0 : ℕ)] H)
    (hstop : (∀ (ω : Ω), NewC10.stageR (Ye (stop ω)) (NewC10.stageMean (Yc (stop ω)) (stop ω)) (T (stop ω)) (stop ω) ω ≤ r) ∧
  ∀ (ω : Ω), ∀ ℓ < stop ω, r < NewC10.stageR (Ye ℓ) (NewC10.stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω) :
      ∫⁻ (ω : Ω) in H, (↑(∑ ℓ ∈ Finset.range (stop ω + (1 : ℕ)), (2 : ℕ) * (2 : ℕ) ^ ℓ) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (CloseC10.Br η s r) * (μ : Set Ω → ℝ≥0∞) H :=
  @CloseC10.c11_single_cost Ω m0 μ _ 𝒞 ℱ Yc Ye θ s r η T stop H hr hr16 hη hη1 hs _hs4 hθ hT hYcm hYc hcmean hcvar hle hYem hYe hemean hevar hH hstop

/-! ### `thm:c11-safety`: Theorem D.22 (Safety with adaptive coordinate counts and witness selection) -/

/-- **Theorem D.22** `thm:c11-safety`: Safety with adaptive coordinate counts and witness selection.

Manuscript: Using the coordinate test `eq:c11-coordinate-test` over repeated attempts gives
ever-error probability at most δ. The retained witness attaining the displayed maximum may be
chosen after all validation data are observed. More generally, validation-selected mixtures on the
fixed set U may be used via U_z − Σ_{y∈U} p_{z,y} L_y ≤ ε. No error split across the number of
outsiders is required. The action and the eligible retained set U are fixed before validation.

Lean: `CloseC10.c11_safety_policy` (`JointRootCert/CloseC10.lean`). Attempt j has a planning
history `plan j` in which the reach event, the action and the retained set are measurable; each
coordinate is measured by a fresh call of the precision routine at the levels of
`eq:c11-validation-budgets`, and the coverage of each call is derived from Lemma D.20. The action
is returned iff U_z ≤ ε + max_{y∈U} L_y for every outsider z. Companions: the mixture test, the
abstract form with coverage as hypotheses, and an instance. -/
theorem thm_c11_safety
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    {r : ℝ}
    (hε : 0 ≤ ε)
    (hδ0 : 0 < δ)
    (plan : ℕ → MeasurableSpace Ω)
    (ℱc : ℕ → ι → ℕ → MeasureTheory.Filtration ℕ m0)
    (Yc : ℕ → ι → ℕ → ℕ → Ω → ℝ)
    (cal : ℕ → ι → ℕ → Ω → ℝ)
    (hplan : ∀ (j : ℕ) (i : ι) (ℓ : ℕ), plan j ≤ (↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) 0)
    (hYm : ∀ (j : ℕ) (i : ι) (ℓ t : ℕ), Measurable[(↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) (t + 1)] (Yc j i ℓ t))
    (hY : ∀ (j : ℕ) (i : ι) (ℓ t : ℕ) (ω : Ω), Yc j i ℓ t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (j : ℕ) (i : ι) (ℓ t : ℕ), μ[Yc j i ℓ t | (↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun x => θ i)
    (hcalm : ∀ (j : ℕ) (i : ι) (ℓ : ℕ), Measurable[(↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) 0] (cal j i ℓ))
    (hcal : ∀ (j : ℕ) (i : ι) (ℓ : ℕ) (ω : Ω), cal j i ℓ ω ∈ Set.Icc 0 1)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[plan j] {ω | act j ω = a})
    (Uset : ℕ → Ω → Finset ι)
    (hUm : ∀ (j : ℕ) (V : Finset ι), MeasurableSet[plan j] {ω | Uset j ω = V})
    (hUsub : ∀ (j : ℕ) (ω : Ω), Uset j ω ⊆ supp (act j ω))
    (reach : ℕ → Set Ω)
    (hreach : ∀ (j : ℕ), MeasurableSet[plan j] (reach j))
    (T : ℕ → A → Finset ι → ι → ℕ → ℝ)
    (hTU : ∀ (j : ℕ) (a : A) (V : Finset ι),
  ∀ z ∉ supp a,
    ∀ (ℓ : ℕ),
      Real.log
          (2 * ((↑ℓ : ℝ) + 2) /
            (min (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)) / 2) (1 / (16 * (↑(Fintype.card ι) : ℝ))) /
              (((↑ℓ : ℝ) + 1) * ((↑ℓ : ℝ) + 2)))) ≤
        T j a V z ℓ)
    (hTL : ∀ (j : ℕ) (a : A) (V : Finset ι) (y : ι),
  V ⊆ supp a →
    y ∈ V →
      ∀ (ℓ : ℕ),
        Real.log
            (2 * ((↑ℓ : ℝ) + 2) /
              (min (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)) / (2 * (↑V.card : ℝ))) (1 / (16 * (↑(Fintype.card ι) : ℝ))) /
                (((↑ℓ : ℝ) + 1) * ((↑ℓ : ℝ) + 2)))) ≤
          T j a V y ℓ)
    (stop : ℕ → ι → Ω → ℕ)
    (hstop : ∀ (j : ℕ) (i : ι),
  ∀ ω ∈ reach j,
    NewC10.stageR (Yc j i (stop j i ω)) (cal j i (stop j i ω)) (T j (act j ω) (Uset j ω) i (stop j i ω)) (stop j i ω)
        ω ≤
      r) :
      (μ : Set Ω → ℝ≥0∞)
          (⋃ j,
            reach j ∩
              {ω |
                NewDF.Incorrect θ ε (supp (act j ω)) ∧
                  ∀ z ∉ supp (act j ω),
                    ∃ y ∈ Uset j ω,
                      min 1 (NewC10.stageMean (Yc j z (stop j z ω)) (stop j z ω) ω + r) ≤
                        ε + max 0 (NewC10.stageMean (Yc j y (stop j y ω)) (stop j y ω) ω - r)}) ≤
        ENNReal.ofReal δ :=
  @CloseC10.c11_safety_policy Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ r hε hδ0 plan ℱc Yc cal hplan hYm hY hmean hcalm hcal act hact Uset hUm hUsub reach hreach T hTU hTL stop hstop

/-- Companion to Theorem D.22 `thm:c11-safety`: validation-selected mixtures: the action is returned
iff for every outsider some mixture q on U, chosen after the data, has U_z − Σ q_y L_y ≤ ε. Lean:
`CloseC10.c11_safety_policy_mixture` (`JointRootCert/CloseC10.lean`). -/
theorem thm_c11_safety_mixture
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {ι : Type u_2}
    [Fintype ι]
    [DecidableEq ι]
    [MeasureTheory.IsProbabilityMeasure μ]
    [Nonempty ι]
    {A : Type u_3}
    [Countable A]
    (supp : A → Finset ι)
    {θ : ι → ℝ}
    (hθ : ∀ (i : ι), θ i ∈ Set.Icc 0 1)
    {ε : ℝ}
    {δ : ℝ}
    {r : ℝ}
    (hε : 0 ≤ ε)
    (hδ0 : 0 < δ)
    (plan : ℕ → MeasurableSpace Ω)
    (ℱc : ℕ → ι → ℕ → MeasureTheory.Filtration ℕ m0)
    (Yc : ℕ → ι → ℕ → ℕ → Ω → ℝ)
    (cal : ℕ → ι → ℕ → Ω → ℝ)
    (hplan : ∀ (j : ℕ) (i : ι) (ℓ : ℕ), plan j ≤ (↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) 0)
    (hYm : ∀ (j : ℕ) (i : ι) (ℓ t : ℕ), Measurable[(↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) (t + 1)] (Yc j i ℓ t))
    (hY : ∀ (j : ℕ) (i : ι) (ℓ t : ℕ) (ω : Ω), Yc j i ℓ t ω ∈ Set.Icc 0 1)
    (hmean : ∀ (j : ℕ) (i : ι) (ℓ t : ℕ), μ[Yc j i ℓ t | (↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) t] =ᵐ[μ] fun (x : Ω) => θ i)
    (hcalm : ∀ (j : ℕ) (i : ι) (ℓ : ℕ), Measurable[(↑(ℱc j i ℓ) : ℕ → MeasurableSpace Ω) 0] (cal j i ℓ))
    (hcal : ∀ (j : ℕ) (i : ι) (ℓ : ℕ) (ω : Ω), cal j i ℓ ω ∈ Set.Icc 0 1)
    (act : ℕ → Ω → A)
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[plan j] {ω : Ω | act j ω = a})
    (Uset : ℕ → Ω → Finset ι)
    (hUm : ∀ (j : ℕ) (V : Finset ι), MeasurableSet[plan j] {ω : Ω | Uset j ω = V})
    (hUsub : ∀ (j : ℕ) (ω : Ω), Uset j ω ⊆ supp (act j ω))
    (reach : ℕ → Set Ω)
    (hreach : ∀ (j : ℕ), MeasurableSet[plan j] (reach j))
    (T : ℕ → A → Finset ι → ι → ℕ → ℝ)
    (hTU : ∀ (j : ℕ) (a : A) (V : Finset ι),
  ∀ z ∉ supp a,
    ∀ (ℓ : ℕ),
      Real.log
          (2 * ((↑ℓ : ℝ) + 2) /
            (min (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)) / 2) (1 / (16 * (↑(Fintype.card ι) : ℝ))) /
              (((↑ℓ : ℝ) + 1) * ((↑ℓ : ℝ) + 2)))) ≤
        T j a V z ℓ)
    (hTL : ∀ (j : ℕ) (a : A) (V : Finset ι) (y : ι),
  V ⊆ supp a →
    y ∈ V →
      ∀ (ℓ : ℕ),
        Real.log
            (2 * ((↑ℓ : ℝ) + 2) /
              (min (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)) / (2 * (↑V.card : ℝ))) (1 / (16 * (↑(Fintype.card ι) : ℝ))) /
                (((↑ℓ : ℝ) + 1) * ((↑ℓ : ℝ) + 2)))) ≤
          T j a V y ℓ)
    (stop : ℕ → ι → Ω → ℕ)
    (hstop : ∀ (j : ℕ) (i : ι),
  ∀ ω ∈ reach j,
    NewC10.stageR (Yc j i (stop j i ω)) (cal j i (stop j i ω)) (T j (act j ω) (Uset j ω) i (stop j i ω)) (stop j i ω)
        ω ≤
      r) :
      (μ : Set Ω → ℝ≥0∞)
          (⋃ (j : ℕ),
            reach j ∩
              {ω : Ω |
                NewDF.Incorrect θ ε (supp (act j ω)) ∧
                  ∀ z ∉ supp (act j ω),
                    ∃ (q : ι → ℝ),
                      (∀ y ∈ Uset j ω, 0 ≤ q y) ∧
                        ∑ y ∈ Uset j ω, q y = 1 ∧
                          min 1 (NewC10.stageMean (Yc j z (stop j z ω)) (stop j z ω) ω + r) -
                              ∑ y ∈ Uset j ω, q y * max 0 (NewC10.stageMean (Yc j y (stop j y ω)) (stop j y ω) ω - r) ≤
                            ε}) ≤
        ENNReal.ofReal δ :=
  @CloseC10.c11_safety_policy_mixture Ω m0 μ ι _ _ _ _ A _ supp θ hθ ε δ r hε hδ0 plan ℱc Yc cal hplan hYm hY hmean hcalm hcal act hact Uset hUm hUsub reach hreach T hTU hTL stop hstop

/-- Companion to Theorem D.22 `thm:c11-safety`: the union-bound step with the coverage of the calls as
hypotheses. Lean: `NewC10.c11_safety` (`JointRootCert/NewC10.lean`). -/
theorem thm_c11_safety_abstract
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ι : Type u_2}
    [Fintype ι]
    {θ : ι → ℝ}
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    {W : ℕ → Set Ω}
    {zst : ℕ → Ω → ι}
    {Uset : ℕ → Ω → Finset ι}
    {U : ℕ → ι → Ω → ℝ}
    {L : ℕ → ι → Ω → ℝ}
    (hW : ∀ (j : ℕ), MeasurableSet[m0] (W j))
    (hz : ∀ (j : ℕ) (z : ι), MeasurableSet[m0] {ω | zst j ω = z})
    (hU : ∀ (j : ℕ) (V : Finset ι), MeasurableSet[m0] {ω | Uset j ω = V})
    (hwrong : ∀ (j : ℕ), ∀ ω ∈ W j, ∀ y ∈ Uset j ω, θ y + ε < θ (zst j ω))
    (hcovU : ∀ (j : ℕ) (z : ι),
  (μ : Set Ω → ℝ≥0∞) (W j ∩ {ω | zst j ω = z} ∩ {ω | U j z ω < θ z}) ≤
    ENNReal.ofReal (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)) / 2) * (μ : Set Ω → ℝ≥0∞) (W j ∩ {ω | zst j ω = z}))
    (hcovL : ∀ (j : ℕ) (V : Finset ι),
  ∀ y ∈ V,
    (μ : Set Ω → ℝ≥0∞) (W j ∩ {ω | Uset j ω = V} ∩ {ω | θ y < L j y ω}) ≤
      ENNReal.ofReal (δ / (((↑j : ℝ) + 1) * ((↑j : ℝ) + 2)) / (2 * (↑V.card : ℝ))) *
        (μ : Set Ω → ℝ≥0∞) (W j ∩ {ω | Uset j ω = V})) :
      (μ : Set Ω → ℝ≥0∞) (⋃ j, W j ∩ {ω | ∃ y ∈ Uset j ω, U j (zst j ω) ω ≤ ε + L j y ω}) ≤ ENNReal.ofReal δ :=
  @NewC10.c11_safety Ω m0 μ _ ι _ θ ε δ hδ W zst Uset U L hW hz hU hwrong hcovU hcovL

/-- Companion to Theorem D.22 `thm:c11-safety`: an instance with every hypothesis discharged: a
data-dependent policy on independent Bernoulli observations. Lean:
`FinalGap.InstC11.c11_safety_bernoulli` (`JointRootCert/FinalGap.lean`). -/
theorem thm_c11_safety_bernoulli
    {K : ℕ}
    [NeZero K]
    {A : Type u_1}
    (supp : A → Finset (Fin K))
    (f : Fin K → A)
    [Countable A]
    (hf : ∀ (i : Fin K), i ∈ supp (f i))
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    {r : ℝ}
    (hε : 0 ≤ ε)
    (hδ : 0 < δ)
    (hr : 0 < r) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
          (⋃ j,
            FinalGap.InstC11.reach supp f ε δ r j ∩
              {ω |
                NewDF.Incorrect θ ε (supp (FinalGap.InstC11.act f j ω)) ∧
                  ∀ z ∉ supp (FinalGap.InstC11.act f j ω),
                    ∃ y ∈ FinalGap.InstC11.Uset j ω,
                      min 1
                          (NewC10.stageMean (FinalGap.InstC11.Yc j z (FinalGap.InstC11.stop δ r j z ω))
                              (FinalGap.InstC11.stop δ r j z ω) ω +
                            r) ≤
                        ε +
                          max 0
                            (NewC10.stageMean (FinalGap.InstC11.Yc j y (FinalGap.InstC11.stop δ r j y ω))
                                (FinalGap.InstC11.stop δ r j y ω) ω -
                              r)}) ≤
        ENNReal.ofReal δ :=
  @FinalGap.InstC11.c11_safety_bernoulli K _ A supp f _ hf θ hθ ε δ r hε hδ hr

/-! ### `thm:c11-total`: Theorem D.23 (Completion and explicit heterogeneous total cost) -/

/-- **Theorem D.23** `thm:c11-total`: Completion and explicit heterogeneous total cost.

Manuscript: The policy is δ-safe and returns almost surely. If H counts attempts, then
conditionally on every initial history P(H > j) ≤ (1/8)^j for j ≥ 0 and E H ≤ 8/7. With r = ε/16,
S_D = Σ_i D_i and S_B = Σ_i B_i(η_p), for a fixed initial history of charged observation cost
N_init, E τ ≤ N_init + (16/7) S_B + (1024/7) S_D log(2/δ) + (2048 log 2/49) S_D. In particular,
with absolute implicit constants, E τ ≤ N_init + O[(Σ_i s_i/ε² + K/ε)(log(K/δ) + log(1/ε))].
Random initial costs require integrability for an unconditional expected bound. No s_i is needed
as a policy input.

Lean: `FinalC11.Pol.c11_total` (`JointRootCert/FinalC11.lean`). Table model: a run is driven by a
table of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and position,
with an epoch index for the restarted policy) under the contracts `CloseC12.EpochContract`
(observations in [0,1], conditional mean θ_i given the past) and `CloseC12.EpochCostContract`
(conditional variance at most s_i); no independence is assumed. The policy is the structure
`FinalC11.Pol` (attempt loop: pilots, one planner proposal per attempt, validation by fresh
precision calls, coordinate test) with the side conditions `Pol.Adm` (ranges 0 < ε ≤ 1, 0 < δ ≤ 1,
admissible budgets, planner measurable in the planning history); the conclusions are integrated
over any event E0 of the initial history. Corrections: the theorem needs ε ≤ 1 and a bound on δ
(the cost bound is false for large δ), and `eq:c11-order` is false as printed at K = 1 (δ = ε = 1:
the bracket is 0 while a pilot costs at least 2 observations); the order form is proved with 1 +
log(K/δ) + log(1/ε), and as printed for K ≥ 2. The random-initial-cost sentence is not restated
for this policy. Sequential model: `FinalGap.SeqExp`, `FinalGap.SeqVar` describe one observation
per step, the coordinate of step n chosen from the past (`eq:c9-model`); the policy is run by a
program counter (`SeqSched.arm`, `SeqSched.polSteps`), the cost is the number of sequential
observations before return, and no schedule is assumed. In the sequential form the planner must be
local (`SeqSched11.PlanLocal`: its proposal depends only on observations already made), which the
text's "all available history" should say. -/
theorem thm_c11_total
    {Ω : Type u_1}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {P : FinalC11.Pol Ω K α}
    [Countable α]
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    (hA : P.Adm θ s)
    (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞)
    {E0 : Set Ω}
    (hE0 : ∀ (j : ℕ) (i : Fin K) (m ℓ : ℕ), MeasurableSet[(↑(𝒞 j i m ℓ) : ℕ → MeasurableSpace Ω) 0] E0)
    {Ninit : ℝ}
    (hN : 0 ≤ Ninit) :
      (μ : Set Ω → ℝ≥0∞) (⋃ j, P.reach j ∩ {ω | P.Acc j ω ∧ NewDF.Incorrect θ P.ε (P.S (P.act j ω))}) ≤ ENNReal.ofReal P.δ ∧
        (μ : Set Ω → ℝ≥0∞) (E0 ∩ ⋂ j, P.reach j) = 0 ∧
          (∀ (j : ℕ), (μ : Set Ω → ℝ≥0∞) (E0 ∩ P.reach j) ≤ ENNReal.ofReal ((1 / 8) ^ j) * (μ : Set Ω → ℝ≥0∞) E0) ∧
            ∫⁻ (ω : Ω) in E0, P.attempts ω ∂μ ≤ ENNReal.ofReal (8 / 7) * (μ : Set Ω → ℝ≥0∞) E0 ∧
              ∫⁻ (ω : Ω) in E0, P.tau Ninit ω ∂μ ≤
                ENNReal.ofReal
                    (Ninit + 16 / 7 * P.SB s + 1024 / 7 * P.SD s * Real.log (2 / P.δ) + 2048 * Real.log 2 / 49 * P.SD s) *
                  (μ : Set Ω → ℝ≥0∞) E0 :=
  @FinalC11.Pol.c11_total Ω K _ α P _ θ s m0 μ _ ℱ 𝒞 hA hC hK E0 hE0 Ninit hN

/-- Companion to Theorem D.23 `thm:c11-total`: the order form `eq:c11-order`: with the additive 1 for
every K (C = 12000·32768), and as printed for K ≥ 2. Lean: `FinalC11.Pol.c11_total_order`
(`JointRootCert/FinalC11.lean`). -/
theorem thm_c11_total_order
    {Ω : Type u_1}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {P : FinalC11.Pol Ω K α}
    [Countable α]
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    (hA : P.Adm θ s)
    (hC : CloseC12.EpochContract μ θ P.Yev P.Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s P.Yev P.Ycal ℱ 𝒞)
    {E0 : Set Ω}
    (hE0 : ∀ (j : ℕ) (i : Fin K) (m ℓ : ℕ), MeasurableSet[(↑(𝒞 j i m ℓ) : ℕ → MeasurableSpace Ω) 0] E0)
    {Ninit : ℝ}
    (hN : 0 ≤ Ninit) :
      ∫⁻ (ω : Ω) in E0, P.tau Ninit ω ∂μ ≤
          ENNReal.ofReal
              (Ninit +
                12000 * 32768 *
                  ((∑ i, s i / P.ε ^ 2 + (↑K : ℝ) / P.ε) * (1 + Real.log ((↑K : ℝ) / P.δ) + Real.log (1 / P.ε)))) *
            (μ : Set Ω → ℝ≥0∞) E0 ∧
        (2 ≤ K →
          ∫⁻ (ω : Ω) in E0, P.tau Ninit ω ∂μ ≤
            ENNReal.ofReal
                (Ninit +
                  3 * 12000 * 32768 *
                    ((∑ i, s i / P.ε ^ 2 + (↑K : ℝ) / P.ε) * (Real.log ((↑K : ℝ) / P.δ) + Real.log (1 / P.ε)))) *
              (μ : Set Ω → ℝ≥0∞) E0) :=
  @FinalC11.Pol.c11_total_order Ω K _ α P _ θ s m0 μ _ ℱ 𝒞 hA hC hK E0 hE0 Ninit hN

/-- Companion to Theorem D.23 `thm:c11-total`: the table-model theorem on the Bernoulli product space
with no hypothesis on the observations. Lean: `FinalC11.c11_total_bernoulli`
(`JointRootCert/FinalC11.lean`). -/
theorem thm_c11_total_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    [Countable α]
    (S : α → Finset (Fin K))
    (fb : Fin K → α)
    (hfb : ∀ (y : Fin K), y ∈ S (fb y))
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    {Ninit : ℝ}
    (hN : 0 ≤ Ninit) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
            (⋃ j,
              (FinalC11.bernPol S fb ε δ).reach j ∩
                {ω | (FinalC11.bernPol S fb ε δ).Acc j ω ∧ NewDF.Incorrect θ ε (S ((FinalC11.bernPol S fb ε δ).act j ω))}) ≤
          ENNReal.ofReal δ ∧
        (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞) (⋂ j, (FinalC11.bernPol S fb ε δ).reach j) = 0 ∧
          (∀ (j : ℕ),
              (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞) ((FinalC11.bernPol S fb ε δ).reach j) ≤
                ENNReal.ofReal ((1 / 8) ^ j)) ∧
            ∫⁻ (ω : CloseC12.Slot K → ℝ), (FinalC11.bernPol S fb ε δ).attempts ω ∂CloseC12.bernSpace θ ≤
                ENNReal.ofReal (8 / 7) ∧
              ∫⁻ (ω : CloseC12.Slot K → ℝ), (FinalC11.bernPol S fb ε δ).tau Ninit ω ∂CloseC12.bernSpace θ ≤
                ENNReal.ofReal
                  ((Ninit + 16 / 7 * (FinalC11.bernPol S fb ε δ).SB fun i => θ i * (1 - θ i)) +
                      (1024 / 7 * (FinalC11.bernPol S fb ε δ).SD fun i => θ i * (1 - θ i)) * Real.log (2 / δ) +
                    2048 * Real.log 2 / 49 * (FinalC11.bernPol S fb ε δ).SD fun i => θ i * (1 - θ i)) :=
  @FinalC11.c11_total_bernoulli K _ α _ S fb hfb θ hθ ε δ hε hε1 hδ hδ1 Ninit hN

/-- Companion to Theorem D.23 `thm:c11-total`: the sequential experiment: the attempt-loop policy run
on a potential-outcome environment `R n i` (one potential reply per step and terminal); the run is
a sequential experiment and satisfies `SeqSched11.SeqC11Result` (safety, attempts, cost as number
of sequential observations, order form). Lean: `SeqSched11.c11_total_sequential`
(`JointRootCert/SeqSched11.lean`). -/
theorem thm_c11_total_sequential
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    [Countable α]
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {𝒢 : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (Q : SeqSched11.Planner K α)
    (hA : Q.can.Adm θ s)
    (hloc : SeqSched11.PlanLocal Q)
    {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ (n : ℕ) (i : Fin K), Measurable[(↑𝒢 : ℕ → MeasurableSpace Ω) (n + 1)] (R n i))
    (hRr : ∀ (n : ℕ) (i : Fin K) (ω : Ω), R n i ω ∈ Set.Icc 0 1)
    (hRmean : ∀ (n : ℕ) (i : Fin K), μ[R n i | (↑𝒢 : ℕ → MeasurableSpace Ω) n] =ᵐ[μ] fun x => θ i)
    (hRvar : ∀ (n : ℕ) (i : Fin K), μ[fun ω => (R n i ω - θ i) ^ 2 | (↑𝒢 : ℕ → MeasurableSpace Ω) n] ≤ᵐ[μ] fun x => s i)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      FinalGap.SeqExp μ θ 𝒢 (SeqSched.polI (SeqSched11.need11 Q) θ R) (SeqSched.polY (SeqSched11.need11 Q) θ R) ∧
        FinalGap.SeqVar μ θ s 𝒢 (SeqSched.polI (SeqSched11.need11 Q) θ R) (SeqSched.polY (SeqSched11.need11 Q) θ R) ∧
          SeqSched11.SeqC11Result μ Q θ s 𝒢 Ninit (SeqSched.polI (SeqSched11.need11 Q) θ R)
            (SeqSched.polY (SeqSched11.need11 Q) θ R) :=
  @SeqSched11.c11_total_sequential Ω m0 K _ α _ μ θ s 𝒢 _ Q hA hloc R hRm hRr hRmean hRvar Ninit hNi

/-- Companion to Theorem D.23 `thm:c11-total`: the sequential experiment: any sequential experiment
`(I, Y)` whose coordinates are those asked for by the policy's program counter. Lean:
`SeqSched11.c11_total_driven` (`JointRootCert/SeqSched11.lean`). -/
theorem thm_c11_total_driven
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    [Countable α]
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {𝒢 : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (Q : SeqSched11.Planner K α)
    (hA : Q.can.Adm θ s)
    (hloc : SeqSched11.PlanLocal Q)
    {I : ℕ → Ω → Fin K}
    {Y : ℕ → Ω → ℝ}
    (hE : FinalGap.SeqExp μ θ 𝒢 I Y)
    (hV : FinalGap.SeqVar μ θ s 𝒢 I Y)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit)
    (hdrv : ∀ (n : ℕ) (ω : Ω), I n ω = SeqSched.arm (SeqSched11.need11 Q) (SeqSched.pad θ) (fun k => Y k ω) n) :
      SeqSched11.SeqC11Result μ Q θ s 𝒢 Ninit I Y :=
  @SeqSched11.c11_total_driven Ω m0 K _ α _ μ θ s 𝒢 _ Q hA hloc I Y hE hV Ninit hNi hdrv

/-- Companion to Theorem D.23 `thm:c11-total`: the sequential experiment for independent streams, each
pull returning the next unread entry of the terminal's stream. Lean:
`SeqSched11.c11_total_streams_sequential` (`JointRootCert/SeqSched11.lean`). -/
theorem thm_c11_total_streams_sequential
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    [Countable α]
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    [MeasureTheory.IsProbabilityMeasure μ]
    (Q : SeqSched11.Planner K α)
    (hA : Q.can.Adm θ s)
    (hloc : SeqSched11.PlanLocal Q)
    {Z : Fin K → ℕ → Ω → ℝ}
    (hZ : ∀ (i : Fin K) (k : ℕ), Measurable[m0] (Z i k))
    (hZr : ∀ (i : Fin K) (k : ℕ) (ω : Ω), Z i k ω ∈ Set.Icc 0 1)
    (hInd : ProbabilityTheory.iIndepFun (fun (q : Fin K × ℕ) => Z q.1 q.2) μ)
    (hmean : ∀ (i : Fin K) (k : ℕ), ∫ (ω : Ω), Z i k ω ∂μ = θ i)
    (hvar : ∀ (i : Fin K) (k : ℕ), ∫ (ω : Ω), (Z i k ω - θ i) ^ 2 ∂μ ≤ s i)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      SeqSched11.SeqC11Result μ Q θ s
        (SeqSchedb.natF (SeqSched11.need11 Q) θ Z (SeqSchedb.measurable_strY (SeqSched11.need11_req hA hloc) hZ)) Ninit
        (SeqSchedb.strI (SeqSched11.need11 Q) θ Z) (SeqSchedb.strY (SeqSched11.need11 Q) θ Z) :=
  @SeqSched11.c11_total_streams_sequential Ω m0 K _ α _ μ θ s _ Q hA hloc Z hZ hZr hInd hmean hvar Ninit hNi

/-- Companion to Theorem D.23 `thm:c11-total`: the sequential theorem on the Bernoulli environment
with the fallback-only planner: its hypotheses are jointly satisfiable. Lean:
`SeqSched11.c11_total_sequential_bernoulli` (`JointRootCert/SeqSched11.lean`). -/
theorem thm_c11_total_sequential_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    [Countable α]
    (S : α → Finset (Fin K))
    (fb : Fin K → α)
    (hfb : ∀ (y : Fin K), y ∈ S (fb y))
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      SeqSched11.SeqC11Result (CloseC12.bernSpace θ) (SeqSched11.fbPlanner S fb ε δ) θ (fun i => θ i * (1 - θ i))
        FinalGap.bernG Ninit (SeqSched.polI (SeqSched11.need11 (SeqSched11.fbPlanner S fb ε δ)) θ FinalGap.bernR)
        (SeqSched.polY (SeqSched11.need11 (SeqSched11.fbPlanner S fb ε δ)) θ FinalGap.bernR) :=
  @SeqSched11.c11_total_sequential_bernoulli K _ α _ S fb hfb θ hθ ε δ hε hε1 hδ hδ1 Ninit hNi

/-! ### `thm:c11-lower`: Theorem D.24 (A K-terminal deterministic-instance lower bound) -/

/-- **Theorem D.24** `thm:c11-lower`: A K-terminal deterministic-instance lower bound.

Manuscript: Let the actions be the K ≥ 2 singleton retained sets, 0 < ε ≤ 1/4 and 0 < δ < 1/2. Any
procedure that is δ-safe over all bounded iid terminal laws and returns almost surely at the
all-zero deterministic instance satisfies E_0 τ ≥ (K−1) log((K−1)/(Kδ))/(−log(1−2ε)) ≥
((K−1)/(4ε)) log(1/(2δ)). All exploration, pilot, and validation observations are counted.

Lean: `NewC10.c11_lower` (`JointRootCert/NewC10.lean`). Randomised samplers in tape form; safety
is assumed only at the K alternatives in which one terminal is Bernoulli(2ε) and the others are
identically zero (a weaker hypothesis). E_0 τ ≤ B is expressed as E_0[τ ∧ n] ≤ B for all n. -/
theorem thm_c11_lower
    {Z : Type u_1}
    {Sd : Type u_2}
    [MeasurableSpace Sd]
    [DecidableEq Z]
    [Fintype Z]
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (R : Rand.RSampler Z Sd)
    {dec : Sd → List Bool → Z}
    (hdec : ∀ (l : List Bool) (a : Z), MeasurableSet {s | dec s l = a})
    {ε : ℝ}
    {δ : ℝ}
    {B : ℝ}
    (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4)
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hK : 2 ≤ Fintype.card Z)
    (hsafe : ∀ (i : Z), (Rand.rprobInf ν R (NewC10.altMu i (2 * ε)) fun s => {l | dec s l ≠ i}) ≤ δ)
    (hret : (Rand.rprobInf ν R (fun x => 0) fun x => Set.univ) = 1)
    (hB : ∀ (n : ℕ), Rand.rexpTime ν R (fun x => 0) n ≤ B) :
      ((↑(Fintype.card Z) : ℝ) - 1) * Real.log (((↑(Fintype.card Z) : ℝ) - 1) / ((↑(Fintype.card Z) : ℝ) * δ)) /
            -Real.log (1 - 2 * ε) ≤
          B ∧
        ((↑(Fintype.card Z) : ℝ) - 1) / (4 * ε) * Real.log (1 / (2 * δ)) ≤
          ((↑(Fintype.card Z) : ℝ) - 1) * Real.log (((↑(Fintype.card Z) : ℝ) - 1) / ((↑(Fintype.card Z) : ℝ) * δ)) /
            -Real.log (1 - 2 * ε) :=
  @NewC10.c11_lower Z Sd _ _ _ ν _ R dec hdec ε δ B hε hε4 hδ hδ2 hK hsafe hret hB

/-! ### `thm:c12-safe`: Theorem D.25 (Simultaneous reuse and safety) -/

/-- **Theorem D.25** `thm:c12-safe`: Simultaneous reuse and safety.

Manuscript: Conditionally on every initial history, with probability at least 1 − ζ, all endpoint
records at all decision rounds cover their terminal means. On this event every action passing the
test `eq:c12-action-test` is ε-correct, even if its action, retained witness, and selection time
depend on the observations. In particular, the policy is δ-safe.

Lean: `CloseC12.c12_safe_concrete` (`JointRootCert/CloseC12.lean`). Table model: a run is driven
by a table of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and
position, with an epoch index for the restarted policy) under the contracts
`CloseC12.EpochContract` (observations in [0,1], conditional mean θ_i given the past) and
`CloseC12.EpochCostContract` (conditional variance at most s_i); no independence is assumed. The
policy is the recursion of `NewC12` (`stAt`, `dec`) run on the intervals returned by the concrete
routine of `NewC10` with η = ζ/(K(M+1)), ζ = δε²/64; coverage is derived, not assumed. The
statement is unconditional (the initial history is absorbed in the contract). Sequential model:
`FinalGap.SeqExp`, `FinalGap.SeqVar` describe one observation per step, the coordinate of step n
chosen from the past (`eq:c9-model`); the policy is run by a program counter (`SeqSched.arm`,
`SeqSched.polSteps`), the cost is the number of sequential observations before return, and no
schedule is assumed. The sequential companion contains the three clauses, both lines of
`eq:c12-cost`, completion, and the returned action. -/
theorem thm_c12_safe
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : CloseC12.Contract μ θ Yev Ycal ℱ)
    {T : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) T) :
      (μ : Set Ω → ℝ≥0∞) (NewC12.GoodSet F ε θ (CloseC12.lo Yev Ycal T) (CloseC12.hi Yev Ycal T) (NewC12.Mc ε))ᶜ ≤
          ENNReal.ofReal (NewC12.zetaC δ ε) ∧
        (∀ ω ∈ NewC12.GoodSet F ε θ (CloseC12.lo Yev Ycal T) (CloseC12.hi Yev Ycal T) (NewC12.Mc ε),
            ∀ m ≤ NewC12.Mc ε,
              NewC12.NoRet F ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m →
                (∀ (i : Fin K),
                    (NewC12.dec ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m).L i ≤ θ i ∧
                      θ i ≤ (NewC12.dec ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m).U i) ∧
                  ∀ (a : α),
                    NewC12.Passes F ε (NewC12.dec ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m) a →
                      NewC12.Correct F ε θ a) ∧
          (μ : Set Ω → ℝ≥0∞)
                {ω |
                  ∃ m ≤ NewC12.Mc ε,
                    NewC12.NoRet F ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m ∧
                      ∃ a,
                        NewC12.Passes F ε (NewC12.dec ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m) a ∧
                          ¬NewC12.Correct F ε θ a} ≤
              ENNReal.ofReal δ ∧
            NewC12.zetaC δ ε ≤ δ :=
  @CloseC12.c12_safe_concrete Ω m0 K _ α μ θ Yev Ycal ℱ _ F ε δ hδ hδ1 hε hε1 hθ hC T hT

/-- Companion to Theorem D.25 `thm:c12-safe`: the table-model theorem on independent Bernoulli
observations, with no hypothesis on the observations. Lean: `CloseC12.c12_safe_bernoulli`
(`JointRootCert/CloseC12.lean`). -/
theorem thm_c12_safe_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    (F : NewC12.Family K α)
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
            (NewC12.GoodSet F ε θ
                (CloseC12.lo (CloseC12.evOf CloseC12.bernObs 0) (CloseC12.calOf CloseC12.bernObs 0)
                  (CloseC12.Tstd (NewC12.etaC K δ ε)))
                (CloseC12.hi (CloseC12.evOf CloseC12.bernObs 0) (CloseC12.calOf CloseC12.bernObs 0)
                  (CloseC12.Tstd (NewC12.etaC K δ ε)))
                (NewC12.Mc ε))ᶜ ≤
          ENNReal.ofReal (NewC12.zetaC δ ε) ∧
        (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
            {ω |
              ∃ m ≤ NewC12.Mc ε,
                NewC12.NoRet F ε
                    (CloseC12.lo (CloseC12.evOf CloseC12.bernObs 0) (CloseC12.calOf CloseC12.bernObs 0)
                      (CloseC12.Tstd (NewC12.etaC K δ ε)) ω)
                    (CloseC12.hi (CloseC12.evOf CloseC12.bernObs 0) (CloseC12.calOf CloseC12.bernObs 0)
                      (CloseC12.Tstd (NewC12.etaC K δ ε)) ω)
                    m ∧
                  ∃ a,
                    NewC12.Passes F ε
                        (NewC12.dec ε
                          (CloseC12.lo (CloseC12.evOf CloseC12.bernObs 0) (CloseC12.calOf CloseC12.bernObs 0)
                            (CloseC12.Tstd (NewC12.etaC K δ ε)) ω)
                          (CloseC12.hi (CloseC12.evOf CloseC12.bernObs 0) (CloseC12.calOf CloseC12.bernObs 0)
                            (CloseC12.Tstd (NewC12.etaC K δ ε)) ω)
                          m)
                        a ∧
                      ¬NewC12.Correct F ε θ a} ≤
          ENNReal.ofReal δ :=
  @CloseC12.c12_safe_bernoulli K _ α F θ hθ ε δ hδ hδ1 hε hε1

/-- Companion to Theorem D.25 `thm:c12-safe`: the sequential experiment: Theorems D.25, D.26 and D.28
for the sequentially executed single-epoch policy; the run always outputs an action, incorrect
with probability at most δ. Lean: `SeqSched11.c12_sequential_full`
(`JointRootCert/SeqSched11.lean`). -/
theorem thm_c12_safe_sequential
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {𝒢 : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K}
    {Y : ℕ → Ω → ℝ}
    (hE : FinalGap.SeqExp μ θ 𝒢 I Y)
    (hV : FinalGap.SeqVar μ θ s 𝒢 I Y)
    {Tt : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) Tt)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit)
    (hdrv : ∀ (n : ℕ) (ω : Ω), I n ω = SeqSched.arm (SeqSched.need12 F ε Tt) (SeqSched.pad θ) (fun k => Y k ω) n) :
      SeqSched.SeqC12Result μ F ε δ θ s 𝒢 Tt Ninit I Y ∧
        (μ : Set Ω → ℝ≥0∞)
              (NewC12.GoodSet F ε θ
                  (CloseC12.lo (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                    (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt)
                  (CloseC12.hi (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                    (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt)
                  (NewC12.Mc ε))ᶜ ≤
            ENNReal.ofReal (NewC12.zetaC δ ε) ∧
          (∀
              ω ∈
                NewC12.GoodSet F ε θ
                  (CloseC12.lo (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                    (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt)
                  (CloseC12.hi (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                    (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt)
                  (NewC12.Mc ε),
              ∀ m ≤ NewC12.Mc ε,
                NewC12.NoRet F ε
                    (CloseC12.lo (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                      (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                    (CloseC12.hi (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                      (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                    m →
                  (∀ (i : Fin K),
                      (NewC12.dec ε
                                (CloseC12.lo (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                                  (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                                (CloseC12.hi (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                                  (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                                m).L
                            i ≤
                          θ i ∧
                        θ i ≤
                          (NewC12.dec ε
                                (CloseC12.lo (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                                  (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                                (CloseC12.hi (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                                  (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                                m).U
                            i) ∧
                    ∀ (a : α),
                      NewC12.Passes F ε
                          (NewC12.dec ε
                            (CloseC12.lo (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                              (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                            (CloseC12.hi (CloseC12.evOf (SeqSched11.tab12 F ε Tt θ Y) 0)
                              (CloseC12.calOf (SeqSched11.tab12 F ε Tt θ Y) 0) Tt ω)
                            m)
                          a →
                        NewC12.Correct F ε θ a) ∧
            NewC12.zetaC δ ε ≤ δ ∧
              Ninit +
                    2 * NewC12.Cstar K δ ε *
                      ∑ i,
                        (NewC12.Dsc (s i) (NewC12.kIdx (NewC12.gI F ε θ i)) +
                          NewC12.zetaC δ ε * NewC12.Dsc (s i) (NewC12.Mc ε)) ≤
                  Ninit + 2 * NewC12.Cstar K δ ε * (1 + δ / 64) * ∑ i, NewC12.Dsc (s i) (NewC12.kIdx (NewC12.gI F ε θ i)) ∧
                (∀ (ω : Ω), ∃ a, SeqSched11.polOut12 F ε Tt θ Y ω = some a) ∧
                  (μ : Set Ω → ℝ≥0∞) {ω | ∃ a, SeqSched11.polOut12 F ε Tt θ Y ω = some a ∧ ¬NewC12.Correct F ε θ a} ≤
                    ENNReal.ofReal δ :=
  @SeqSched11.c12_sequential_full Ω m0 K _ α μ θ s 𝒢 _ F ε δ hδ hδ1 hε hε1 hθ hs I Y hE hV Tt hT Ninit hNi hdrv

/-! ### `thm:c12-finite`: Theorem D.26 (Completion on every observation path) -/

/-- **Theorem D.26** `thm:c12-finite`: Completion on every observation path.

Manuscript: The policy returns by the end of round M, on every path with bounded observations.
This does not require the coverage event. Every precision call and every finite action scan also
terminates.

Lean: `CloseC12.c12_finite_concrete` (`JointRootCert/CloseC12.lean`). Pathwise statement for every
table of observations (no probabilistic assumption) and admissible budgets: return by round M, no
round beyond M is reached, a deterministic stage L₀ by which every call stops after fewer than
4·2^{L₀} observations, and the cap 4K(M+1)2^{L₀} on the total number of new observations
(`eq:c12-pathwise`). The action scan ranges over a `Finset`. The sequential form is part of
`thm_c12_safe_sequential`. -/
theorem thm_c12_finite
    {Ω : Type u_1}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    (F : NewC12.Family K α)
    {ε : ℝ}
    (hε : 0 < ε)
    (Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    {η : ℝ}
    (hη : 0 < η)
    {T : ℕ → ℝ}
    (hT : CloseC12.TOK η T) :
      (∀ (ω : Ω),
          ∃ m ≤ NewC12.Mc ε, NewC12.Returns F ε (NewC12.dec ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m)) ∧
        (∀ (ω : Ω) (m : ℕ), NewC12.Mc ε < m → ¬NewC12.NoRet F ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) m) ∧
          ∃ L0,
            (∀ (i : Fin K) (m : ℕ) (ω : Ω),
                m ≤ NewC12.Mc ε →
                  CloseC12.StopAt Yev Ycal T i m (CloseC12.stp Yev Ycal T i m ω) ω ∧
                    CloseC12.stp Yev Ycal T i m ω ≤ L0 ∧ CloseC12.obs Yev Ycal T i m ω < 4 * 2 ^ L0) ∧
              ∀ (ω : Ω),
                ∑ i, ∑ m ∈ Finset.range (NewC12.Mc ε + 1), CloseC12.obs Yev Ycal T i m ω < 4 * K * (NewC12.Mc ε + 1) * 2 ^ L0 :=
  @CloseC12.c12_finite_concrete Ω K _ α F ε hε Yev Ycal η hη T hT

/-- Companion to Theorem D.26 `thm:c12-finite`: every precision call terminates: a stage L₀ depending
only on r_m, η and the budgets. Lean: `CloseC12.call_terminates` (`JointRootCert/CloseC12.lean`). -/
theorem thm_c12_finite_call
    {Ω : Type u_1}
    {K : ℕ}
    (Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℝ)
    {η : ℝ}
    (hη : 0 < η)
    (hT : CloseC12.TOK η T)
    (m : ℕ) :
      ∃ L0,
        ∀ (i : Fin K) (ω : Ω),
          CloseC12.StopAt Yev Ycal T i m (CloseC12.stp Yev Ycal T i m ω) ω ∧
            CloseC12.stp Yev Ycal T i m ω ≤ L0 ∧ CloseC12.obs Yev Ycal T i m ω < 4 * 2 ^ L0 :=
  @CloseC12.call_terminates Ω K Yev Ycal T η hη hT m

/-! ### `lem:c12-stop-gaps`: Lemma D.27 (No late queries on the coverage event) -/

/-- **Lemma D.27** `lem:c12-stop-gaps`: No late queries on the coverage event.

Manuscript: On the coverage event G, terminal i is never queried in a round m > k_i.

Lean: `CloseC12.c12_stop_gaps_concrete` (`JointRootCert/CloseC12.lean`). Table model, concrete
routine; k_i = `NewC12.kIdx` of the gap g_i = `NewC12.gI`. -/
theorem lem_c12_stop_gaps
    {Ω : Type u_1}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    (F : NewC12.Family K α)
    (θ : Fin K → ℝ)
    {ε : ℝ}
    (hε : 0 < ε)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℝ)
    (ω : Ω)
    (hG : ω ∈ NewC12.GoodSet F ε θ (CloseC12.lo Yev Ycal T) (CloseC12.hi Yev Ycal T) (NewC12.Mc ε))
    (i : Fin K)
    {m : ℕ}
    (hm : NewC12.kIdx (NewC12.gI F ε θ i) < m) :
      ¬NewC12.Queried F ε (CloseC12.lo Yev Ycal T ω) (CloseC12.hi Yev Ycal T ω) i m :=
  @CloseC12.c12_stop_gaps_concrete Ω K _ α F θ ε hε hθ Yev Ycal T ω hG i m hm

/-! ### `thm:c12-cost`: Theorem D.28 (Explicit gap-sensitive expected cost) -/

/-- **Theorem D.28** `thm:c12-cost`: Explicit gap-sensitive expected cost.

Manuscript: For every fixed initial history, the policy satisfies E τ ≤ N_init + 2C_* Σ_i
(D_{i,k_i} + ζ D_{i,M}) ≤ N_init + 2C_*(1 + δ/64) Σ_i D_{i,k_i}. In particular, with absolute
implicit constants, E τ ≤ N_init + O[Σ_i (s_i/g_i² + 1/g_i)(log(K/δ) + log(1/ε))]. This is an
unconditional expected bound over the new observations, not an expectation conditional on G. A
random initial cost requires integrability when the initial history is averaged out.

Lean: `CloseGap.c12_cost` (`JointRootCert/CloseGap.lean`). Table model: a run is driven by a table
of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and position, with an
epoch index for the restarted policy) under the contracts `CloseC12.EpochContract` (observations
in [0,1], conditional mean θ_i given the past) and `CloseC12.EpochCostContract` (conditional
variance at most s_i); no independence is assumed. τ = N_init + Σ_{i, m ≤ M} N_{i,m} with N_{i,m}
the number of observations of the call (i, m) (zero if not entered); N_init is deterministic. The
cost of the coordinate routine is Theorem D.21 (no cost hypothesis: `CloseGap.c12_cost` is
`CloseC12.c12_cost_concrete` with `C11SingleCost` discharged). The order form has the explicit
constant 3·7312·32768 and assumes K ≥ 2, δ < 1/2, ε ≤ 1. Sequential model: `FinalGap.SeqExp`,
`FinalGap.SeqVar` describe one observation per step, the coordinate of step n chosen from the past
(`eq:c9-model`); the policy is run by a program counter (`SeqSched.arm`, `SeqSched.polSteps`), the
cost is the number of sequential observations before return, and no schedule is assumed. The
random-initial-cost sentence is not restated. -/
theorem thm_c12_cost
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.Contract μ θ Yev Ycal ℱ)
    (hK : CloseC12.CostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) T)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      ∫⁻ (ω : Ω), ENNReal.ofReal Ninit + ∑ i, ∑ m ∈ Finset.range (NewC12.Mc ε + 1), CloseC12.Ncall F ε Yev Ycal T i m ω ∂μ ≤
          ENNReal.ofReal
            (Ninit +
              2 * NewC12.Cstar K δ ε *
                ∑ i,
                  (NewC12.Dsc (s i) (NewC12.kIdx (NewC12.gI F ε θ i)) + NewC12.zetaC δ ε * NewC12.Dsc (s i) (NewC12.Mc ε))) ∧
        Ninit +
            2 * NewC12.Cstar K δ ε *
              ∑ i, (NewC12.Dsc (s i) (NewC12.kIdx (NewC12.gI F ε θ i)) + NewC12.zetaC δ ε * NewC12.Dsc (s i) (NewC12.Mc ε)) ≤
          Ninit + 2 * NewC12.Cstar K δ ε * (1 + δ / 64) * ∑ i, NewC12.Dsc (s i) (NewC12.kIdx (NewC12.gI F ε θ i)) :=
  @CloseGap.c12_cost Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F ε δ hδ hδ1 hε hε1 hθ hs hC hK T hT Ninit hNi

/-- Companion to Theorem D.28 `thm:c12-cost`: the order form `eq:c12-order` with an explicit constant.
Lean: `CloseGap.c12_cost_order` (`JointRootCert/CloseGap.lean`). -/
theorem thm_c12_cost_order
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    (hK2 : 2 ≤ K)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.Contract μ θ Yev Ycal ℱ)
    (hK : CloseC12.CostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) T)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      ∫⁻ (ω : Ω), ENNReal.ofReal Ninit + ∑ i, ∑ m ∈ Finset.range (NewC12.Mc ε + 1), CloseC12.Ncall F ε Yev Ycal T i m ω ∂μ ≤
        ENNReal.ofReal
          (Ninit +
            3 * 7312 * 32768 *
              ∑ i, (s i / NewC12.gI F ε θ i ^ 2 + 1 / NewC12.gI F ε θ i) * (Real.log ((↑K : ℝ) / δ) + Real.log (1 / ε))) :=
  @CloseGap.c12_cost_order Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F hK2 ε δ hδ hδ2 hε hε1 hθ hs hC hK T hT Ninit hNi

/-- Companion to Theorem D.28 `thm:c12-cost`: the sequential experiment: the single-epoch policy run
on a potential-outcome environment satisfies `SeqSched.SeqC12Result` (safety, completion, cost
identity, first line of `eq:c12-cost`, order form). Lean: `SeqSched.c12_sequential`
(`JointRootCert/SeqSched.lean`). -/
theorem thm_c12_cost_sequential
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {𝒢 : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ (n : ℕ) (i : Fin K), Measurable[(↑𝒢 : ℕ → MeasurableSpace Ω) (n + 1)] (R n i))
    (hRr : ∀ (n : ℕ) (i : Fin K) (ω : Ω), R n i ω ∈ Set.Icc 0 1)
    (hRmean : ∀ (n : ℕ) (i : Fin K), μ[R n i | (↑𝒢 : ℕ → MeasurableSpace Ω) n] =ᵐ[μ] fun x => θ i)
    (hRvar : ∀ (n : ℕ) (i : Fin K), μ[fun ω => (R n i ω - θ i) ^ 2 | (↑𝒢 : ℕ → MeasurableSpace Ω) n] ≤ᵐ[μ] fun x => s i)
    {Tt : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) Tt)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      FinalGap.SeqExp μ θ 𝒢 (SeqSched.polI (SeqSched.need12 F ε Tt) θ R) (SeqSched.polY (SeqSched.need12 F ε Tt) θ R) ∧
        FinalGap.SeqVar μ θ s 𝒢 (SeqSched.polI (SeqSched.need12 F ε Tt) θ R) (SeqSched.polY (SeqSched.need12 F ε Tt) θ R) ∧
          SeqSched.SeqC12Result μ F ε δ θ s 𝒢 Tt Ninit (SeqSched.polI (SeqSched.need12 F ε Tt) θ R)
            (SeqSched.polY (SeqSched.need12 F ε Tt) θ R) :=
  @SeqSched.c12_sequential Ω m0 K _ α μ θ s 𝒢 _ F ε δ hδ hδ1 hε hε1 hθ hs R hRm hRr hRmean hRvar Tt hT Ninit hNi

/-- Companion to Theorem D.28 `thm:c12-cost`: the sequential experiment: any sequential experiment
whose coordinates are those asked for by the policy's program counter. Lean:
`SeqSched.c12_sequential_driven` (`JointRootCert/SeqSched.lean`). -/
theorem thm_c12_cost_sequential_driven
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {𝒢 : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K}
    {Y : ℕ → Ω → ℝ}
    (hE : FinalGap.SeqExp μ θ 𝒢 I Y)
    (hV : FinalGap.SeqVar μ θ s 𝒢 I Y)
    {Tt : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) Tt)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit)
    (hdrv : ∀ (n : ℕ) (ω : Ω), I n ω = SeqSched.arm (SeqSched.need12 F ε Tt) (SeqSched.pad θ) (fun k => Y k ω) n) :
      SeqSched.SeqC12Result μ F ε δ θ s 𝒢 Tt Ninit I Y :=
  @SeqSched.c12_sequential_driven Ω m0 K _ α μ θ s 𝒢 _ F ε δ hδ hδ1 hε hε1 hθ hs I Y hE hV Tt hT Ninit hNi hdrv

/-- Companion to Theorem D.28 `thm:c12-cost`: the sequential experiment for independent streams read
in order. Lean: `SeqSchedb.c12_streams_sequential` (`JointRootCert/SeqSchedb.lean`). -/
theorem thm_c12_cost_streams_sequential
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Z : Fin K → ℕ → Ω → ℝ}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hZ : ∀ (i : Fin K) (k : ℕ), Measurable[m0] (Z i k))
    (hZr : ∀ (i : Fin K) (k : ℕ) (ω : Ω), Z i k ω ∈ Set.Icc 0 1)
    (hInd : ProbabilityTheory.iIndepFun (fun (q : Fin K × ℕ) => Z q.1 q.2) μ)
    (hmean : ∀ (i : Fin K) (k : ℕ), ∫ (ω : Ω), Z i k ω ∂μ = θ i)
    (hvar : ∀ (i : Fin K) (k : ℕ), ∫ (ω : Ω), (Z i k ω - θ i) ^ 2 ∂μ ≤ s i)
    {Tt : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) Tt)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      SeqSched.SeqC12Result μ F ε δ θ s
        (SeqSchedb.natF (SeqSched.need12 F ε Tt) θ Z
          (SeqSchedb.measurable_strY (SeqSched.need12_req F ε (SeqSched.stops12_of_tok (NewC12.etaC_pos K hδ hε) hT)) hZ))
        Tt Ninit (SeqSchedb.strI (SeqSched.need12 F ε Tt) θ Z) (SeqSchedb.strY (SeqSched.need12 F ε Tt) θ Z) :=
  @SeqSchedb.c12_streams_sequential Ω m0 K _ α μ θ s Z _ F ε δ hδ hδ1 hε hε1 hθ hs hZ hZr hInd hmean hvar Tt hT Ninit hNi

/-- Companion to Theorem D.28 `thm:c12-cost`: the sequential theorem on the Bernoulli environment: its
hypotheses are jointly satisfiable. Lean: `SeqSched.c12_sequential_bernoulli`
(`JointRootCert/SeqSched.lean`). -/
theorem thm_c12_cost_sequential_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 < ε)
    (hε1 : ε ≤ 1)
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {Tt : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaC K δ ε) Tt)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      SeqSched.SeqC12Result (CloseC12.bernSpace θ) F ε δ θ (fun i => θ i * (1 - θ i)) FinalGap.bernG Tt Ninit
        (SeqSched.polI (SeqSched.need12 F ε Tt) θ FinalGap.bernR) (SeqSched.polY (SeqSched.need12 F ε Tt) θ FinalGap.bernR) :=
  @SeqSched.c12_sequential_bernoulli K _ α F ε δ hδ hδ1 hε hε1 θ hθ Tt hT Ninit hNi

/-! ### `thm:c13-safe`: Theorem D.29 (Safety across epochs) -/

/-- **Theorem D.29** `thm:c13-safe`: Safety across epochs.

Manuscript: The probability of ever returning an incorrect action is at most Σ_{h≥0} ζ_h = δ/15 <
δ. This holds also at ε = 0, without a separation assumption. Each individual epoch terminates
after finitely many observations and scalar operations, even on an incorrect-interval history.

Lean: `CloseC12.c13_safe_concrete` (`JointRootCert/CloseC12.lean`). Table model: a run is driven
by a table of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and
position, with an epoch index for the restarted policy) under the contracts
`CloseC12.EpochContract` (observations in [0,1], conditional mean θ_i given the past) and
`CloseC12.EpochCostContract` (conditional variance at most s_i); no independence is assumed. The
restarted policy calls the concrete routine with η_h = ζ_h/(K(h+1)), ζ_h = δ/16^{h+1}. Termination
of an epoch is pathwise: epoch h uses fewer than 4K(h+1)2^{L_h} observations for a deterministic
L_h. Scalar operations are not counted (no cost model). For the sequential experiment, safety of
the returned action is part of the main-text gap-exact theorem
(`SeqSched.main_gap_exact_sequential`, `SeqSched11.main_gap_exact_returned`). -/
theorem thm_c13_safe
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    (ε : ℝ)
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h)) :
      (μ : Set Ω → ℝ≥0∞)
            {ω |
              ∃ h,
                NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                  ∃ m ≤ h,
                    NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                      ∃ a,
                        NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                          ¬NewC12.Correct F ε θ a} ≤
          ENNReal.ofReal (δ / 15) ∧
        HasSum (NewC12.zetaE δ) (δ / 15) ∧
          δ / 15 < δ ∧
            ∀ (h : ℕ),
              ∃ L,
                (∀ (i : Fin K) (m : ℕ) (ω : Ω),
                    m ≤ h →
                      CloseC12.StopAt (Yev h) (Ycal h) (T h) i m (CloseC12.stp (Yev h) (Ycal h) (T h) i m ω) ω ∧
                        CloseC12.stp (Yev h) (Ycal h) (T h) i m ω ≤ L ∧
                          CloseC12.obs (Yev h) (Ycal h) (T h) i m ω < 4 * 2 ^ L) ∧
                  ∀ (ω : Ω),
                    ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.obs (Yev h) (Ycal h) (T h) i m ω < 4 * K * (h + 1) * 2 ^ L :=
  @CloseC12.c13_safe_concrete Ω m0 K _ α μ θ Yev Ycal ℱ _ F ε δ hδ hδ1 hθ hC T hT

/-- Companion to Theorem D.29 `thm:c13-safe`: Theorems D.29 and D.31 on independent Bernoulli
observations, with no hypothesis on the observations. Lean: `CloseC12.c13_safe_complete_bernoulli`
(`JointRootCert/CloseC12.lean`). -/
theorem thm_c13_safe_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    (F : NewC12.Family K α)
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (ε : ℝ)
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
      (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
            {ω |
              ∃ h,
                NewC12.Entered F ε
                    (CloseC12.loE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                      (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) ω)
                    (CloseC12.hiE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                      (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) ω)
                    h ∧
                  ∃ m ≤ h,
                    NewC12.NoRet F ε
                        (CloseC12.loE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                          (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) ω h)
                        (CloseC12.hiE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                          (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) ω h)
                        m ∧
                      ∃ a,
                        NewC12.Passes F ε
                            (NewC12.dec ε
                              (CloseC12.loE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                                (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) ω h)
                              (CloseC12.hiE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                                (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) ω h)
                              m)
                            a ∧
                          ¬NewC12.Correct F ε θ a} ≤
          ENNReal.ofReal (δ / 15) ∧
        (0 ≤ ε →
          0 < NewC12.Gsep F ε θ →
            (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ℝ≥0∞)
                (⋂ h,
                  NewC12.EntSet F ε
                    (CloseC12.loE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs) fun h =>
                      CloseC12.Tstd (NewC12.etaE K δ h))
                    (CloseC12.hiE (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs) fun h =>
                      CloseC12.Tstd (NewC12.etaE K δ h))
                    h) =
              0) :=
  @CloseC12.c13_safe_complete_bernoulli K _ α F θ hθ ε δ hδ hδ1

/-! ### `lem:c13-progress`: Lemma D.30 (Progress inside one good epoch) -/

/-- **Lemma D.30** `lem:c13-progress`: Progress inside one good epoch.

Manuscript: On the epoch coverage event G_h, no terminal i is queried at an inner round greater
than k_i. If h ≥ H, the epoch returns an action by inner round H. The assertions refer only to
rounds within the epoch horizon.

Lean: `CloseC12.c13_progress_concrete` (`JointRootCert/CloseC12.lean`). Table model, concrete
routine; pathwise on the coverage event of epoch h. -/
theorem lem_c13_progress
    {Ω : Type u_1}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    (F : NewC12.Family K α)
    {ε : ℝ}
    (θ : Fin K → ℝ)
    (hε : 0 ≤ ε)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℕ → ℝ)
    (ω : Ω)
    {h : ℕ}
    (hG : ω ∈ NewC12.GE F ε θ (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h) :
      (∀ (i : Fin K) (m : ℕ),
          NewC12.kIdx (NewC12.gI F ε θ i) < m →
            m ≤ h → ¬NewC12.Queried F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) i m) ∧
        (NewC12.kIdx (NewC12.Gsep F ε θ) ≤ h →
          ∃ m ≤ NewC12.kIdx (NewC12.Gsep F ε θ),
            NewC12.Returns F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m)) :=
  @CloseC12.c13_progress_concrete Ω K _ α F ε θ hε hG0 hθ Yev Ycal T ω h hG

/-! ### `thm:c13-complete`: Theorem D.31 (Completion and epoch tail) -/

/-- **Theorem D.31** `thm:c13-complete`: Completion and epoch tail.

Manuscript: When G > 0, the policy returns almost surely. If T is the number of epochs executed,
then P{epoch H + t is entered} ≤ ρ^t for t ≥ 0 and E T ≤ H + 1 + ρ/(1−ρ). For ε > 0, return
additionally occurs on every bounded-data path by epoch M = min{m : r_m ≤ ε/8}. At ε = 0 the
asserted termination is almost sure under Γ_0 > 0, not a uniform deterministic horizon.

Lean: `CloseC12.c13_complete_concrete` (`JointRootCert/CloseC12.lean`). Table model: a run is
driven by a table of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and
position, with an epoch index for the restarted policy) under the contracts
`CloseC12.EpochContract` (observations in [0,1], conditional mean θ_i given the past) and
`CloseC12.EpochCostContract` (conditional variance at most s_i); no independence is assumed. G =
max{ε, Γ_0} = `NewC12.Gsep`. Measurability of the epoch-entry events, which the statement uses
silently, is derived from the contract. These clauses are not exported separately for the
sequential run (the sequential theorems give safety, almost-sure return and cost). -/
theorem thm_c13_complete
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h)) :
      (∀ (t : ℕ),
          (μ : Set Ω → ℝ≥0∞)
              (NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) (NewC12.kIdx (NewC12.Gsep F ε θ) + t)) ≤
            ENNReal.ofReal (NewC12.rhoE δ ^ t)) ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ h, NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h) = 0 ∧
          ∫⁻ (ω : Ω), ∑' (h : ℕ), (NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h).indicator 1 ω ∂μ ≤
              ENNReal.ofReal ((↑(NewC12.kIdx (NewC12.Gsep F ε θ)) : ℝ) + 1 + NewC12.rhoE δ / (1 - NewC12.rhoE δ)) ∧
            (0 < ε → ∀ (ω : Ω), ¬NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) (NewC12.Mc ε + 1)) :=
  @CloseC12.c13_complete_concrete Ω m0 K _ α μ θ Yev Ycal ℱ _ F ε δ hδ hδ1 hε hG0 hθ hC T hT

/-- Companion to Theorem D.31 `thm:c13-complete`: the positive-tolerance clause on every table of
observations, with no contract: return by epoch M. Lean: `CloseC12.c13_pathwise_concrete`
(`JointRootCert/CloseC12.lean`). -/
theorem thm_c13_complete_pathwise
    {Ω : Type u_1}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    (F : NewC12.Family K α)
    {ε : ℝ}
    (hε : 0 < ε)
    (Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℕ → ℝ)
    (ω : Ω) :
      ¬NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) (NewC12.Mc ε + 1) :=
  @CloseC12.c13_pathwise_concrete Ω K _ α F ε hε Yev Ycal T ω

/-! ### `lem:c13-epoch-cost`: Lemma D.32 (Conditional epoch cost) -/

/-- **Lemma D.32** `lem:c13-epoch-cost`: Conditional epoch cost.

Manuscript: Conditionally on every entry history of epoch h, its expected observation cost is at
most C_δ Σ_i B_{i,min{k_i,h}}(η_h). This bounds the entire epoch, on good and bad histories
together.

Lean: `CloseGap.c13_epoch_cost` (`JointRootCert/CloseGap.lean`). Table model for one epoch;
integrated form: for every event E of the epoch's entry history (in the past of every calibration
block of the epoch), the expected cost on E is at most the bound times P(E). No cost hypothesis
(`CloseC12.c13_epoch_cost_concrete` with `C11SingleCost` discharged). -/
theorem lem_c13_epoch_cost
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Yev : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (h : ℕ)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.Contract μ θ Yev Ycal ℱ)
    (hK : CloseC12.CostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℝ}
    (hT : CloseC12.TOK (NewC12.etaE K δ h) T)
    {E : Set Ω}
    (hE : ∀ (i : Fin K) (m ℓ : ℕ), MeasurableSet[(↑(𝒞 i m ℓ) : ℕ → MeasurableSpace Ω) 0] E) :
      ∫⁻ (ω : Ω) in E, ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.Ncall F ε Yev Ycal T i m ω ∂μ ≤
        ENNReal.ofReal (NewC12.Cdel δ * ∑ i, NewC12.Bc (NewC12.etaE K δ h) (s i) (min (NewC12.kIdx (NewC12.gI F ε θ i)) h)) *
          (μ : Set Ω → ℝ≥0∞) E :=
  @CloseGap.c13_epoch_cost Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F ε δ h hδ hδ1 hε hG0 hθ hs hC hK T hT E hE

/-! ### `thm:c13-total`: Theorem D.33 (Expected cost without a final-tolerance logarithm) -/

/-- **Theorem D.33** `thm:c13-total`: Expected cost without a final-tolerance logarithm.

Manuscript: If G > 0, the total observation count satisfies E τ ≤ N_init + C_δ Σ_i [(H − k_i + 2 +
ρ/(1−ρ)) B_{i,k_i}(η_H) + 128 D_{i,k_i} c_0 ρ/(1−ρ)²]. In particular, with absolute implicit
constants, E τ ≤ N_init + O[Σ_i (s_i/g_i² + 1/g_i)(1 + log(g_i/G))(log(K/δ) + log(1/G))]. All
calibration, evaluation, failed precision stages, failed epochs, and repeated coarse measurements
are included. Random initial costs require integrability when averaging the initial history.

Lean: `CloseGap.c13_total` (`JointRootCert/CloseGap.lean`). Table model: a run is driven by a
table of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and position,
with an epoch index for the restarted policy) under the contracts `CloseC12.EpochContract`
(observations in [0,1], conditional mean θ_i given the past) and `CloseC12.EpochCostContract`
(conditional variance at most s_i); no independence is assumed. τ = N_init + Σ_h Σ_{i, m ≤ h}
N_{h,i,m}; the bracket is `NewC12.totalTerm`; N_init is deterministic. No cost hypothesis
(`CloseC12.c13_total_concrete` with `C11SingleCost` discharged). The order form has the explicit
constant 3·36480·32768 and assumes K ≥ 2, δ < 1/2, ε ≤ 1; the sequential companion assumes K ≥ 2,
ε ≤ 1/4, δ < 1/2. Sequential model: `FinalGap.SeqExp`, `FinalGap.SeqVar` describe one observation
per step, the coordinate of step n chosen from the past (`eq:c9-model`); the policy is run by a
program counter (`SeqSched.arm`, `SeqSched.polSteps`), the cost is the number of sequential
observations before return, and no schedule is assumed. The random-initial-cost sentence is not
restated. -/
theorem thm_c13_total
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      ∫⁻ (ω : Ω),
          ENNReal.ofReal Ninit + ∑' (h : ℕ), ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂μ ≤
        ENNReal.ofReal
          (Ninit +
            NewC12.Cdel δ *
              ∑ i, NewC12.totalTerm K δ (s i) (NewC12.kIdx (NewC12.Gsep F ε θ)) (NewC12.kIdx (NewC12.gI F ε θ i))) :=
  @CloseGap.c13_total Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F ε δ hδ hδ1 hε hG0 hθ hs hC hK T hT Ninit hNi

/-- Companion to Theorem D.33 `thm:c13-total`: the order form `eq:c13-order` with an explicit
constant. Lean: `CloseGap.c13_total_order` (`JointRootCert/CloseGap.lean`). -/
theorem thm_c13_total_order
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    (hK2 : 2 ≤ K)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      ∫⁻ (ω : Ω),
          ENNReal.ofReal Ninit + ∑' (h : ℕ), ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂μ ≤
        ENNReal.ofReal
          (Ninit +
            3 * 36480 * 32768 *
              ∑ i,
                (s i / NewC12.gI F ε θ i ^ 2 + 1 / NewC12.gI F ε θ i) *
                    (1 + Real.log (NewC12.gI F ε θ i / NewC12.Gsep F ε θ)) *
                  (Real.log ((↑K : ℝ) / δ) + Real.log (1 / NewC12.Gsep F ε θ))) :=
  @CloseGap.c13_total_order Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F hK2 ε δ hδ hδ2 hε hε1 hG0 hθ hs hC hK T hT Ninit hNi

/-- Companion to Theorem D.33 `thm:c13-total`: `eq:c13-total` on independent Bernoulli observations,
s_i = θ_i(1 − θ_i), with no hypothesis on the observations. Lean: `CloseGap.c13_total_bernoulli`
(`JointRootCert/CloseGap.lean`). -/
theorem thm_c13_total_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    (F : NewC12.Family K α)
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      ∫⁻ (ω : CloseC12.Slot K → ℝ),
          ENNReal.ofReal Ninit +
            ∑' (h : ℕ),
              ∑ i,
                ∑ m ∈ Finset.range (h + 1),
                  CloseC12.NcallE F ε (CloseC12.evOf CloseC12.bernObs) (CloseC12.calOf CloseC12.bernObs)
                    (fun h => CloseC12.Tstd (NewC12.etaE K δ h)) h i m ω ∂CloseC12.bernSpace θ ≤
        ENNReal.ofReal
          (Ninit +
            NewC12.Cdel δ *
              ∑ i, NewC12.totalTerm K δ (θ i * (1 - θ i)) (NewC12.kIdx (NewC12.Gsep F ε θ)) (NewC12.kIdx (NewC12.gI F ε θ i))) :=
  @CloseGap.c13_total_bernoulli K _ α F θ hθ ε δ hδ hδ1 hε hG0 Ninit hNi

/-- Companion to Theorem D.33 `thm:c13-total`: the sequential experiment: in any sequential experiment
driven by the restart policy, N_init plus the expected number of sequential observations satisfies
`eq:c13-total`. Lean: `SeqSched.c13_total_driven` (`JointRootCert/SeqSched.lean`). -/
theorem thm_c13_total_sequential
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {𝒢 : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    (hK2 : 2 ≤ K)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hε4 : ε ≤ 1 / 4)
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hG0 : 0 < NewC12.Gsep F ε θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K}
    {Y : ℕ → Ω → ℝ}
    (hE : FinalGap.SeqExp μ θ 𝒢 I Y)
    (hV : FinalGap.SeqVar μ θ s 𝒢 I Y)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit)
    (hdrv : ∀ (n : ℕ) (ω : Ω), I n ω = SeqSched.arm (SeqSched.need13 F ε T) (SeqSched.pad θ) (fun k => Y k ω) n) :
      ∫⁻ (ω : Ω), ENNReal.ofReal Ninit + SeqSched.polSteps (SeqSched.need13 F ε T) θ Y ω ∂μ ≤
        ENNReal.ofReal
          (Ninit +
            NewC12.Cdel δ *
              ∑ i, NewC12.totalTerm K δ (s i) (NewC12.kIdx (NewC12.Gsep F ε θ)) (NewC12.kIdx (NewC12.gI F ε θ i))) :=
  @SeqSched.c13_total_driven Ω m0 K _ α μ θ s 𝒢 _ F hK2 ε δ hε hε4 hδ hδ2 hG0 hθ hs I Y hE hV T hT Ninit hNi hdrv

/-! ### `cor:c13-exact`: Corollary D.34 (Uniform bound down to zero tolerance) -/

/-- **Corollary D.34** `cor:c13-exact`: Uniform bound down to zero tolerance.

Manuscript: Fix a declared action pool with Γ_0 > 0. For every 0 ≤ ε ≤ min{1/4, Γ_0}, the policy
is δ-safe, returns almost surely, and has the same upper bound `eq:c13-total` with G = Γ_0 and g_i
= max{Γ_0, Δ_i}. At ε = 0 its returned action retains a global maximizer except with probability
at most δ/15.

Lean: `CloseGap.c13_exact` (`JointRootCert/CloseGap.lean`). Table model: a run is driven by a
table of potential observations (`Yev`, `Ycal`, indexed by terminal, round, stage and position,
with an epoch index for the restarted policy) under the contracts `CloseC12.EpochContract`
(observations in [0,1], conditional mean θ_i given the past) and `CloseC12.EpochCostContract`
(conditional variance at most s_i); no independence is assumed. The bound does not depend on ε. No
cost hypothesis (`CloseC12.c13_exact_concrete` with `C11SingleCost` discharged). -/
theorem cor_c13_exact
    {Ω : Type u}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {s : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    {𝒞 : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε)
    (hΓ : 0 < NewC12.Gam0 F θ)
    (hεΓ : ε ≤ NewC12.Gam0 F θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    (hK : CloseC12.EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      (μ : Set Ω → ℝ≥0∞)
            {ω |
              ∃ h,
                NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                  ∃ m ≤ h,
                    NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                      ∃ a,
                        NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                          ¬NewC12.Correct F ε θ a} ≤
          ENNReal.ofReal (δ / 15) ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ h, NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h) = 0 ∧
          ∫⁻ (ω : Ω),
              ENNReal.ofReal Ninit + ∑' (h : ℕ), ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂μ ≤
            ENNReal.ofReal
              (Ninit +
                NewC12.Cdel δ *
                  ∑ i,
                    NewC12.totalTerm K δ (s i) (NewC12.kIdx (NewC12.Gam0 F θ))
                      (NewC12.kIdx (max (NewC12.Gam0 F θ) (NewC12.gapD θ i)))) :=
  @CloseGap.c13_exact Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F ε δ hδ hδ1 hε hΓ hεΓ hθ hs hC hK T hT Ninit hNi

/-- Companion to Corollary D.34 `cor:c13-exact`: safety (error at most δ/15), almost-sure return and
the epoch tail governed by H = min{m : r_m ≤ Γ_0/8}, for 0 ≤ ε ≤ Γ_0. Lean:
`CloseC12.c13_exact_safe_return` (`JointRootCert/CloseC12.lean`). -/
theorem cor_c13_exact_safe_return
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {ε : ℝ}
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε)
    (hΓ : 0 < NewC12.Gam0 F θ)
    (hεΓ : ε ≤ NewC12.Gam0 F θ)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h)) :
      (μ : Set Ω → ℝ≥0∞)
            {ω |
              ∃ h,
                NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                  ∃ m ≤ h,
                    NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                      ∃ a,
                        NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                          ¬NewC12.Correct F ε θ a} ≤
          ENNReal.ofReal (δ / 15) ∧
        (μ : Set Ω → ℝ≥0∞) (⋂ h, NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h) = 0 ∧
          ∀ (t : ℕ),
            (μ : Set Ω → ℝ≥0∞)
                (NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) (NewC12.kIdx (NewC12.Gam0 F θ) + t)) ≤
              ENNReal.ofReal (NewC12.rhoE δ ^ t) :=
  @CloseC12.c13_exact_safe_return Ω m0 K _ α μ θ Yev Ycal ℱ _ F ε δ hδ hδ1 hε hΓ hεΓ hθ hC T hT

/-- Companion to Corollary D.34 `cor:c13-exact`: the zero-tolerance clause: at ε = 0 every action that
can pass at a reached round retains a global maximiser, except with probability at most δ/15.
Lean: `CloseC12.c13_exact_zero_concrete` (`JointRootCert/CloseC12.lean`). -/
theorem cor_c13_exact_zero
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {K : ℕ}
    [NeZero K]
    {α : Type u_2}
    {μ : MeasureTheory.Measure Ω}
    {θ : Fin K → ℝ}
    {Yev : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
    {ℱ : ℕ → Fin K → ℕ → ℕ → MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsProbabilityMeasure μ]
    (F : NewC12.Family K α)
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h)) :
      (μ : Set Ω → ℝ≥0∞)
          {ω |
            ∃ h,
              NewC12.Entered F 0 (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                ∃ m ≤ h,
                  NewC12.NoRet F 0 (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                    ∃ a,
                      NewC12.Passes F 0 (NewC12.dec 0 (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                        ¬∃ y ∈ F.S a, θ y = NewC12.thetaStar θ} ≤
        ENNReal.ofReal (δ / 15) :=
  @CloseC12.c13_exact_zero_concrete Ω m0 K _ α μ θ Yev Ycal ℱ _ F δ hδ hδ1 hθ hC T hT

/-! ### `prop:c13-tie`: Proposition D.35 (No universal exact completion at a tie) -/

/-- **Proposition D.35** `prop:c13-tie`: No universal exact completion at a tie.

Manuscript: For K ≥ 2 singleton actions and δ < 1 − 1/K, no procedure that is δ-safe at zero
tolerance over all bounded iid terminal laws can return after finitely many observations almost
surely at the all-zero instance.

Lean: `NewC12.c13_tie` (`JointRootCert/NewC12.lean`). Procedures are sequential, possibly
internally randomised, in tape form. Safety is assumed only on the instances in which one terminal
is iid Bernoulli(p), 0 < p < 1, and the others are identically zero (a weaker hypothesis). The
events "returns a at the zero instance" are assumed measurable (`hmeas`), which the text uses
silently. -/
theorem prop_c13_tie
    {K : ℕ}
    [NeZero K]
    {U : Type u_2}
    [MeasurableSpace U]
    (ν : MeasureTheory.Measure U)
    [MeasureTheory.IsProbabilityMeasure ν]
    (P : NewC12.TapeProc K U)
    {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 - 1 / (↑K : ℝ))
    (hmeas : ∀ (a : Fin K), MeasurableSet {u | ∃ N, P.out u NewC12.zeroTape = some (a, N)})
    (hsafe : ∀ (i : Fin K) (p : ℝ),
  0 < p →
    p < 1 →
      (ν.prod (MeasureTheory.Measure.infinitePi fun x => NewC12.bern p) : Set (U × (ℕ → ℝ)) → ℝ≥0∞)
          {z | ∃ a N, P.out z.1 (NewC12.altTape i z.2) = some (a, N) ∧ a ≠ i} ≤
        ENNReal.ofReal δ) :
      ¬∀ᵐ (u : U) ∂ν, (P.out u NewC12.zeroTape).isSome = true :=
  @NewC12.c13_tie K _ U _ ν _ P δ hδ0 hδ hmeas hsafe

/-! ### `thm:summed-tail-qp`: Theorem D.36 (Summed-tail Bayesian validity, weak dominance, and homogeneous-QP witness classification) -/

/-- **Theorem D.36** `thm:summed-tail-qp`: Summed-tail Bayesian validity, weak dominance, and homogeneous-QP witness classification.

Manuscript: Assume a correctly specified Gaussian prior and likelihood, so that μ | F_t ∼ N(m_t,
Σ_t) along any adaptive stopping time. (a) For any F_t-measurable action a and witnesses {p_z},
P(r(a) > ε | F_t) ≤ min(1, Q_t(a)). Consequently, if a policy stops at the first finite stopping
time τ with min_a Q_τ(a) ≤ δ (returning â in the argmin), then with R = {τ < ∞} and E = {R and
r(â) > ε}, P(E) ≤ δ P(R) (and P(r(â) > ε | τ < ∞) ≤ δ), without a union bound over check times.
(b) If equal-budget witnesses satisfy c_z + Φ^{−1}(1 − δ/|O_a|) √v_z ≤ ε for every z ∈ O_a, then
Q_t(a) ≤ δ; strict improvement occurs when a few risky outsiders dominate. (c) Fix an outsider z
and a retained pool S = {y_1, …, y_k} with margins a_i = ε − m_{t,z} + m_{t,y_i} and contrast
covariance K ⪰ 0. (i) A zero-tail witness exists iff the system p ≥ 0, 1ᵀp = 1, Kp = 0, aᵀp ≥ 0 is
feasible. (ii) If (i) is infeasible and max_i a_i ≤ 0, every mixture in Δ(S) has tail ≥ 1/2. (iii)
If max_i a_i > 0, the QP v_* = min{yᵀKy : y ≥ 0, aᵀy = 1} is feasible and attains its minimum
(also for singular K); any minimiser y_* has 1ᵀy_* > 0 and defines p_* = y_*/(1ᵀy_*) ∈ Δ(S); if
(i) is infeasible then v_* > 0 and p_* globally minimises the Gaussian tail over Δ(S), with value
q_* = Φ(−1/√v_*).

Lean: `NewST.summed_tail_posterior` (`JointRootCert/NewST.lean`). Φ is the standard normal
distribution function (`NewST.Phi`). The main statement is the posterior bound of (a) for a
posterior ν under which every witness contrast is Gaussian with the stated mean and variance (true
for N(m, Σ)); no independence across contrasts is used. In the stopping companions the posterior
is a kernel version `κ t ω` of the law of μ given F_t and the rule may be any stopping rule that
stops only when Q_τ(â) ≤ δ. (b) holds for any β with Φ(β) ≥ 1 − δ/|O_a|. The sentence on strict
improvement in (b) is qualitative and not formalized. -/
theorem thm_summed_tail_qp
    {Z : Type u_1}
    [Fintype Z]
    [DecidableEq Z]
    (ν : MeasureTheory.Measure (Z → ℝ))
    [MeasureTheory.IsProbabilityMeasure ν]
    (O : Finset Z)
    (S : Finset Z)
    (ε : ℝ)
    (m : Z → ℝ)
    (Sig : Matrix Z Z ℝ)
    (p : Z → Z → ℝ)
    (hp0 : ∀ z ∈ O, ∀ (y : Z), 0 ≤ p z y)
    (hpS : ∀ z ∈ O, ∀ y ∉ S, p z y = 0)
    (hp1 : ∀ z ∈ O, ∑ y, p z y = 1)
    (hvar : ∀ z ∈ O, 0 ≤ NewST.wit z (p z) ⬝ᵥ Sig *ᵥ NewST.wit z (p z))
    (hG : ∀ z ∈ O,
  MeasureTheory.Measure.map (fun x => NewST.wit z (p z) ⬝ᵥ x) ν =
    ProbabilityTheory.gaussianReal (NewST.wit z (p z) ⬝ᵥ m) (NewST.wit z (p z) ⬝ᵥ Sig *ᵥ NewST.wit z (p z)).toNNReal) :
      (ν : Set (Z → ℝ) → ℝ≥0∞) (NewST.exceedSet O S ε) ≤ min 1 (ENNReal.ofReal (NewST.Qsum O ε m Sig p)) :=
  @NewST.summed_tail_posterior Z _ _ ν _ O S ε m Sig p hp0 hpS hp1 hvar hG

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (a), stopping validity
`eq:summed-tail-valid`: P(τ < ∞, r(â_τ) > ε) ≤ δ P(τ < ∞). Lean: `NewST.summed_tail_stopping`
(`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_stopping
    {Z : Type u_1}
    [Fintype Z]
    [DecidableEq Z]
    {Ω : Type u_2}
    {m0 : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : ∀ (t : ℕ), ℱ t ≤ m0)
    {A : Type u_3}
    [Fintype A]
    (O : A → Finset Z)
    (S : A → Finset Z)
    (ε : ℝ)
    (δ : ℝ)
    (μ : Ω → Z → ℝ)
    (τ : Ω → ℕ∞)
    (hτ : ∀ (t : ℕ), MeasurableSet[ℱ t] {ω : Ω | τ ω = (↑t : ℕ∞)})
    (ahat : ℕ → Ω → A)
    (hahat : ∀ (t : ℕ) (a : A), MeasurableSet[ℱ t] {ω : Ω | ahat t ω = a})
    (κ : ℕ → Ω → MeasureTheory.Measure (Z → ℝ))
    [∀ (t : ℕ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (κ t ω)]
    (hκ : ∀ (t : ℕ) (B : Set Ω),
  MeasurableSet[ℱ t] B →
    ∀ (D : Set (Z → ℝ)),
      MeasurableSet D → (P : Set Ω → ℝ≥0∞) (B ∩ μ ⁻¹' D) = ∫⁻ (ω : Ω) in B, (κ t ω : Set (Z → ℝ) → ℝ≥0∞) D ∂P)
    (mean : ℕ → Ω → Z → ℝ)
    (Sig : ℕ → Ω → Matrix Z Z ℝ)
    (hSig : ∀ (t : ℕ) (ω : Ω) (g : Z → ℝ), 0 ≤ g ⬝ᵥ Sig t ω *ᵥ g)
    (hGauss : ∀ (t : ℕ) (ω : Ω) (g : Z → ℝ),
  MeasureTheory.Measure.map (fun (x : Z → ℝ) => g ⬝ᵥ x) (κ t ω) =
    ProbabilityTheory.gaussianReal (g ⬝ᵥ mean t ω) (g ⬝ᵥ Sig t ω *ᵥ g).toNNReal)
    (p : ℕ → Ω → A → Z → Z → ℝ)
    (hp0 : ∀ (t : ℕ) (ω : Ω) (a : A), ∀ z ∈ O a, ∀ (y : Z), 0 ≤ p t ω a z y)
    (hpS : ∀ (t : ℕ) (ω : Ω) (a : A), ∀ z ∈ O a, ∀ y ∉ S a, p t ω a z y = 0)
    (hp1 : ∀ (t : ℕ) (ω : Ω) (a : A), ∀ z ∈ O a, ∑ y : Z, p t ω a z y = 1)
    (hstop : ∀ (t : ℕ) (ω : Ω), τ ω = (↑t : ℕ∞) → NewST.Qsum (O (ahat t ω)) ε (mean t ω) (Sig t ω) (p t ω (ahat t ω)) ≤ δ) :
      (P : Set Ω → ℝ≥0∞) {ω : Ω | ∃ (t : ℕ), τ ω = (↑t : ℕ∞) ∧ μ ω ∈ NewST.exceedSet (O (ahat t ω)) (S (ahat t ω)) ε} ≤
        ENNReal.ofReal δ * (P : Set Ω → ℝ≥0∞) {ω : Ω | τ ω ≠ ⊤} :=
  @NewST.summed_tail_stopping Z _ _ Ω m0 P ℱ hℱ A _ O S ε δ μ τ hτ ahat hahat κ _ hκ mean Sig hSig hGauss p hp0 hpS hp1 hstop

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (a), conditional form: P(r(â) > ε | τ < ∞)
≤ δ. Lean: `NewST.summed_tail_stopping_cond` (`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_stopping_cond
    {Ω : Type u_2}
    {m0 : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure P]
    {δ : ℝ}
    {E : Set Ω}
    {R : Set Ω}
    (hR : MeasurableSet[m0] R)
    (hER : E ⊆ R)
    (h : (P : Set Ω → ℝ≥0∞) E ≤ ENNReal.ofReal δ * (P : Set Ω → ℝ≥0∞) R) :
      P[E | R] ≤ ENNReal.ofReal δ :=
  @NewST.summed_tail_stopping_cond Ω m0 P _ δ E R hR hER h

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (b), weak dominance over equal-budget
normal-quantile stopping. Lean: `NewST.summed_tail_weak_dominance` (`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_weak_dominance
    {Z : Type u_1}
    (O : Finset Z)
    (c : Z → ℝ)
    (v : Z → ℝ)
    (hv : ∀ z ∈ O, 0 ≤ v z)
    {δ : ℝ}
    {ε : ℝ}
    {β : ℝ}
    (hδ : 0 ≤ δ)
    (hβ : 1 - δ / (↑O.card : ℝ) ≤ NewST.Phi β)
    (h : ∀ z ∈ O, c z + β * √(v z) ≤ ε) :
      ∑ z ∈ O, NewST.qeps ε (c z) (v z) ≤ δ :=
  @NewST.summed_tail_weak_dominance Z O c v hv δ ε β hδ hβ h

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: the identification used in (c): for the contrast
e_z − p, ε − c_z = aᵀp and v_z = pᵀKp, so `mixTail` is the tail q_ε(c_z, v_z). Lean:
`NewST.mixTail_eq_qeps` (`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_mix_tail
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {Z : Type u_2}
    [Fintype Z]
    [DecidableEq Z]
    (m : Z → ℝ)
    (Sig : Matrix Z Z ℝ)
    (z : Z)
    (y : ι → Z)
    (ε : ℝ)
    {p : ι → ℝ}
    (hp : ∑ i, p i = 1) :
      have g := Pi.single z 1 - ∑ i, p i • Pi.single (y i) 1;
      NewST.mixTail (fun i => ε - m z + m (y i))
          ((Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) fun i j => Sig z z - Sig z (y j) - Sig (y i) z + Sig (y i) (y j)) p =
        NewST.qeps ε (g ⬝ᵥ m) (g ⬝ᵥ Sig *ᵥ g) :=
  @NewST.mixTail_eq_qeps ι _ _ Z _ _ m Sig z y ε p hp

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (c)(i): the tail of a mixture is zero iff
Kp = 0 and aᵀp ≥ 0. Lean: `NewST.qp_zero_tail_iff` (`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_zero_tail
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {a : ι → ℝ}
    {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) :
      (∃ p, NewST.IsMix p ∧ NewST.mixTail a K p = 0) ↔ ∃ p, NewST.IsMix p ∧ K *ᵥ p = 0 ∧ 0 ≤ a ⬝ᵥ p :=
  @NewST.qp_zero_tail_iff ι _ _ a K hK

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (c)(ii): if (i) is infeasible and max_i a_i
≤ 0, every mixture has tail at least 1/2. Lean: `NewST.qp_tail_ge_half`
(`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_tail_ge_half
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {a : ι → ℝ}
    {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef)
    (hinf : ¬∃ p, NewST.IsMix p ∧ K *ᵥ p = 0 ∧ 0 ≤ a ⬝ᵥ p)
    (ha : ∀ (i : ι), a i ≤ 0)
    {p : ι → ℝ}
    (hp : NewST.IsMix p) :
      1 / 2 ≤ NewST.mixTail a K p :=
  @NewST.qp_tail_ge_half ι _ _ a K hK hinf ha p hp

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (c)(iii): the homogeneous QP is feasible
and attains its minimum. Lean: `NewST.qp_attains` (`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_attains
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {a : ι → ℝ}
    {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef)
    {i : ι}
    (hi : 0 < a i) :
      ∃ y, NewST.QPFeas a Finset.univ y ∧ ∀ (y' : ι → ℝ), NewST.QPFeas a Finset.univ y' → y ⬝ᵥ K *ᵥ y ≤ y' ⬝ᵥ K *ᵥ y' :=
  @NewST.qp_attains ι _ _ a K hK i hi

/-- Companion to Theorem D.36 `thm:summed-tail-qp`: clause (c)(iii): any minimiser gives p_* in the
simplex; if (i) is infeasible, v_* > 0, the tail of p_* is Φ(−1/√v_*) and p_* minimises the tail
over the simplex. Lean: `NewST.qp_minimizer_optimal` (`JointRootCert/NewST.lean`). -/
theorem thm_summed_tail_qp_minimizer
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {a : ι → ℝ}
    {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef)
    {ys : ι → ℝ}
    (hys : NewST.QPFeas a Finset.univ ys)
    (hmin : ∀ (y' : ι → ℝ), NewST.QPFeas a Finset.univ y' → ys ⬝ᵥ K *ᵥ ys ≤ y' ⬝ᵥ K *ᵥ y') :
      0 < ∑ i, ys i ∧
        NewST.IsMix ((∑ i, ys i)⁻¹ • ys) ∧
          ((¬∃ p, NewST.IsMix p ∧ K *ᵥ p = 0 ∧ 0 ≤ a ⬝ᵥ p) →
            0 < ys ⬝ᵥ K *ᵥ ys ∧
              NewST.mixTail a K ((∑ i, ys i)⁻¹ • ys) = NewST.Phi (-1 / √(ys ⬝ᵥ K *ᵥ ys)) ∧
                ∀ (p : ι → ℝ), NewST.IsMix p → NewST.mixTail a K ((∑ i, ys i)⁻¹ • ys) ≤ NewST.mixTail a K p) :=
  @NewST.qp_minimizer_optimal ι _ _ a K hK ys hys hmin

/-! ### `thm:projected-score-nuisance`: Theorem D.38 (Projected-score mixture confidence set, exact nuisance floor, and Schur-complement hybrid) -/

/-- **Theorem D.38** `thm:projected-score-nuisance`: Projected-score mixture confidence set, exact nuisance floor, and Schur-complement hybrid.

Manuscript: Fix ρ > 0 and λ > 0, set W_t = ρ I_r + A_t and β_{proj,t} = √(log det(I_r + A_t/ρ) + 2
log(1/δ)). (a) Under conditionally σ-sub-Gaussian noise along any adaptive policy, the event ∩_t
{‖b_{D,t} − A_t α* − C_tᵀ ν*‖_{W_t^{−1}} ≤ β_{proj,t}} has probability at least 1 − δ. For a
decision contrast g = Uγ with γ ∈ range(A_t) and q = A_t⁺γ, the exact worst-case upper bound over
the projected confidence set P_t(B) = {(a, n) : ‖n‖₂ ≤ B, ‖b_{D,t} − A_t a − C_tᵀ n‖_{W_t^{−1}} ≤
β_{proj,t}} is qᵀb_{D,t} + β_{proj,t} √(qᵀW_t q) + B‖C_t q‖₂, and +∞ if γ ∉ range(A_t). (b) If all
arms share an unavoidable nuisance coupling (for example u_s = 1, v_s = κ ≠ 0), then C_t A_t⁺ γ =
κγ does not decay with t, an irreducible floor B|κ|‖γ‖₂. Conversely, with counter-coupled arms,
nuisance-balancing acquisition can be designed to drive ‖C_t q‖₂ → 0 when the counter-coupled
directions are available and sufficiently measured. When coupling is unavoidable, full-data
Schur-complement inference I_{dec,t} = (A_t + λI_r) − C_tᵀ(G_t + λI_{d−r})^{−1} C_t can learn the
coupled nuisance directions under an observability condition, and the δ/2 + δ/2 union envelope
(Schur-Hybrid CD) preserves anytime δ-validity.

Lean: `NewST.projected_score_coverage` (`JointRootCert/NewST.lean`). (a) is proved as written,
with the hypotheses the text leaves implicit: q in the range of A_t (the pseudoinverse solution),
ker A ⊆ ker C and b ∈ range A (true for the sufficient statistics, `NewST.projA_facts`), and β, B
≥ 0; the radius has the general-σ form of the library's self-normalized bound. (b): the floor
identity (for any shared coupling v_k = K u_k), the Schur block-inverse identity and the δ/2 + δ/2
union are proved. Not formalized: the qualitative sentences of (b) (nuisance-balancing acquisition
"can be designed to drive ‖C_t q‖₂ → 0", Schur-complement inference "can learn" the nuisance
directions, "best of both regimes"), which state no precise claim, and the reference to the code
file. -/
theorem thm_projected_score_nuisance
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {σ : ℝ}
    {ρ : ℝ}
    {δ : ℝ}
    (hσ : 0 < σ)
    (hρ : 0 < ρ)
    (hδ : 0 < δ)
    {η : ℕ → Ω → ℝ}
    {Y : ℕ → Ω → ℝ}
    {u : ℕ → Ω → r → ℝ}
    {v : ℕ → Ω → s → ℝ}
    (αs : r → ℝ)
    (νs : s → ℝ)
    (hY : ∀ (k : ℕ) (ω : Ω), Y k ω = σ * (u k ω ⬝ᵥ αs + v k ω ⬝ᵥ νs) + η k ω)
    (hu : ∀ (k : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) k] (u k))
    (hη : ∀ (k : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (k + 1)] (η k))
    (hsub : ∀ (k : ℕ), CondSubG μ ((↑ℱ : ℕ → MeasurableSpace Ω) k) (η k) σ) :
      (μ : Set Ω → ℝ≥0∞)
          {ω |
            ∃ t,
              NewST.betaProj ρ δ (NewST.projA (fun k => u k ω) t) <
                √(qinv (ρ • 1 + NewST.projA (fun k => u k ω) t)
                    (NewST.projB σ (fun k => Y k ω) (fun k => u k ω) t - NewST.projA (fun k => u k ω) t *ᵥ αs -
                      (NewST.projC (fun k => v k ω) (fun k => u k ω) t)ᵀ *ᵥ νs))} ≤
        ENNReal.ofReal δ :=
  @NewST.projected_score_coverage r s _ _ _ _ Ω m0 μ _ ℱ σ ρ δ hσ hρ hδ η Y u v αs νs hY hu hη hsub

/-- Companion to Theorem D.38 `thm:projected-score-nuisance`: clause (a), exact support
`eq:projected-support`: the supremum of γᵀa over the projected confidence set is attained and
equals qᵀb + β√(qᵀWq) + B‖Cq‖₂. Lean: `NewST.projected_support_exact`
(`JointRootCert/NewST.lean`). -/
theorem thm_projected_score_nuisance_support
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {A : Matrix r r ℝ}
    {C : Matrix s r ℝ}
    {ρ : ℝ}
    {β : ℝ}
    {Bn : ℝ}
    (hρ : 0 < ρ)
    (hβ : 0 ≤ β)
    (hBn : 0 ≤ Bn)
    (hAsym : Aᵀ = A)
    (hApsd : ∀ (x : r → ℝ), 0 ≤ x ⬝ᵥ A *ᵥ x)
    (hker : ∀ (x : r → ℝ), A *ᵥ x = 0 → C *ᵥ x = 0)
    (b : r → ℝ)
    (hb : ∃ a0, A *ᵥ a0 = b)
    (q : r → ℝ)
    (hq : ∃ w, A *ᵥ w = q) :
      IsGreatest {val | ∃ a n, n ⬝ᵥ n ≤ Bn ^ 2 ∧ √(qinv (ρ • 1 + A) (b - A *ᵥ a - Cᵀ *ᵥ n)) ≤ β ∧ val = A *ᵥ q ⬝ᵥ a}
        (q ⬝ᵥ b + β * √(q ⬝ᵥ (ρ • 1 + A) *ᵥ q) + Bn * √(C *ᵥ q ⬝ᵥ C *ᵥ q)) :=
  @NewST.projected_support_exact r s _ _ _ _ A C ρ β Bn hρ hβ hBn hAsym hApsd hker b hb q hq

/-- Companion to Theorem D.38 `thm:projected-score-nuisance`: clause (a): if γ is not in the range of
A and the set is nonempty, γᵀa is unbounded above on it. Lean: `NewST.projected_support_unbounded`
(`JointRootCert/NewST.lean`). -/
theorem thm_projected_score_nuisance_unbounded
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {A : Matrix r r ℝ}
    {C : Matrix s r ℝ}
    {ρ : ℝ}
    {β : ℝ}
    {Bn : ℝ}
    (hAsym : Aᵀ = A)
    (b : r → ℝ)
    (γ : r → ℝ)
    (hγ : ¬∃ q, A *ᵥ q = γ)
    (hne : ∃ a n, n ⬝ᵥ n ≤ Bn ^ 2 ∧ √(qinv (ρ • 1 + A) (b - A *ᵥ a - Cᵀ *ᵥ n)) ≤ β)
    (M : ℝ) :
      ∃ a n, n ⬝ᵥ n ≤ Bn ^ 2 ∧ √(qinv (ρ • 1 + A) (b - A *ᵥ a - Cᵀ *ᵥ n)) ≤ β ∧ M < γ ⬝ᵥ a :=
  @NewST.projected_support_unbounded r s _ _ _ _ A C ρ β Bn hAsym b γ hγ hne M

/-- Companion to Theorem D.38 `thm:projected-score-nuisance`: clause (b), nuisance floor: with shared
coupling v_k = K u_k, C_t q = K γ for every q with A_t q = γ. Lean: `NewST.nuisance_floor`
(`JointRootCert/NewST.lean`). -/
theorem thm_projected_score_nuisance_floor
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    (u : ℕ → r → ℝ)
    (v : ℕ → s → ℝ)
    (K : Matrix s r ℝ)
    (hv : ∀ (k : ℕ), v k = K *ᵥ u k)
    (t : ℕ)
    (q : r → ℝ)
    (γ : r → ℝ)
    (hq : NewST.projA u t *ᵥ q = γ) :
      NewST.projC v u t *ᵥ q = K *ᵥ γ :=
  @NewST.nuisance_floor r s _ _ _ _ u v K hv t q γ hq

/-- Companion to Theorem D.38 `thm:projected-score-nuisance`: clause (b), Schur-complement identity:
(g, 0)ᵀ V⁻¹ (g, 0) = gᵀ I_dec⁻¹ g. Lean: `NewST.schur_block_inverse` (`JointRootCert/NewST.lean`). -/
theorem thm_projected_score_nuisance_schur
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {A : Matrix r r ℝ}
    {B : Matrix r s ℝ}
    {D : Matrix s s ℝ}
    (hV : (Matrix.fromBlocks A B Bᵀ D).PosDef)
    (hD : D.PosDef)
    (hS : IsUnit (NewST.schurS A B D⁻¹).det)
    (g : r → ℝ) :
      (g ⊕ᵥ 0) ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D)⁻¹ *ᵥ (g ⊕ᵥ 0) = g ⬝ᵥ (NewST.schurS A B D⁻¹)⁻¹ *ᵥ g :=
  @NewST.schur_block_inverse r s _ _ _ _ A B D hV hD hS g

/-- Companion to Theorem D.38 `thm:projected-score-nuisance`: clause (b), the δ/2 + δ/2 hybrid
envelope is valid at level δ simultaneously for all t. Lean: `NewST.schur_hybrid_union`
(`JointRootCert/NewST.lean`). -/
theorem thm_projected_score_nuisance_hybrid
    {Ω : Type u_3}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {δ : ℝ}
    (hδ : 0 ≤ δ)
    (Eproj : Set Ω)
    (Eay : Set Ω)
    (h1 : (P : Set Ω → ℝ≥0∞) Eproj ≤ ENNReal.ofReal (δ / 2))
    (h2 : (P : Set Ω → ℝ≥0∞) Eay ≤ ENNReal.ofReal (δ / 2)) :
      (P : Set Ω → ℝ≥0∞) (Eproj ∪ Eay) ≤ ENNReal.ofReal δ :=
  @NewST.schur_hybrid_union Ω _ P δ hδ Eproj Eay h1 h2

/-! ### `thm:v8-estimability`: Theorem D.39 (Estimable contrast and minimum variance) -/

/-- **Theorem D.39** `thm:v8-estimability`: Estimable contrast and minimum variance.

Manuscript: A contrast hᵀθ has a linear unbiased estimator for every θ ∈ ℝ^d if and only if h ∈
range(Xᵀ) = range(V). When this holds, its minimum variance among linear unbiased estimators is
hᵀV⁺h, achieved by ℓ̂_h = hᵀV⁺XᵀΩ^{−1}Y. Its centred error is exactly Gaussian with that variance.
If h is not in this range, no estimator can be unbiased for all θ; moreover, no almost surely
finite upper confidence limit can have uniform coverage 1 − α > 0 for hᵀθ over ℝ^d.

Lean: `NewST.estimable_iff` (`JointRootCert/NewST.lean`). V = XᵀΩ⁻¹X with Ω positive definite. The
pseudoinverse is replaced by any generalised inverse `Pg` of V (V Pg V = V; the Moore-Penrose
pseudoinverse is one, and its existence is not proved here). "Gaussian noise N(0, Ω)" means every
linear functional aᵀξ is N(0, aᵀΩa). The non-estimability clauses hold for arbitrary measurable
estimators and, for unbiasedness, an arbitrary noise law. -/
theorem thm_v8_estimability
    {m : Type u_1}
    {d : Type u_2}
    [Fintype m]
    [Fintype d]
    [DecidableEq m]
    [DecidableEq d]
    (X : Matrix m d ℝ)
    {Om : Matrix m m ℝ}
    (hΩ : Om.PosDef)
    (h : d → ℝ) :
      (∀ (a : m → ℝ), (∀ (θ : d → ℝ), a ⬝ᵥ X *ᵥ θ = h ⬝ᵥ θ) ↔ Xᵀ *ᵥ a = h) ∧
        ((∃ a, Xᵀ *ᵥ a = h) ↔ ∃ x, NewST.infoMat X Om *ᵥ x = h) :=
  @NewST.estimable_iff m d _ _ _ _ X Om hΩ h

/-- Companion to Theorem D.39 `thm:v8-estimability`: minimum variance: the GLS weight is unbiased with
variance hᵀ Pg h, and every unbiased linear estimator has variance at least hᵀ Pg h. Lean:
`NewST.gls_min_variance` (`JointRootCert/NewST.lean`). -/
theorem thm_v8_estimability_min_variance
    {m : Type u_1}
    {d : Type u_2}
    [Fintype m]
    [Fintype d]
    [DecidableEq m]
    [DecidableEq d]
    (X : Matrix m d ℝ)
    {Om : Matrix m m ℝ}
    (hΩ : Om.PosDef)
    {Pg : Matrix d d ℝ}
    (hP : NewST.infoMat X Om * Pg * NewST.infoMat X Om = NewST.infoMat X Om)
    {h : d → ℝ}
    (hh : ∃ x, NewST.infoMat X Om *ᵥ x = h) :
      Xᵀ *ᵥ Om⁻¹ *ᵥ X *ᵥ Pg *ᵥ h = h ∧
        Om⁻¹ *ᵥ X *ᵥ Pg *ᵥ h ⬝ᵥ Om *ᵥ Om⁻¹ *ᵥ X *ᵥ Pg *ᵥ h = h ⬝ᵥ Pg *ᵥ h ∧
          ∀ (a : m → ℝ), Xᵀ *ᵥ a = h → h ⬝ᵥ Pg *ᵥ h ≤ a ⬝ᵥ Om *ᵥ a :=
  @NewST.gls_min_variance m d _ _ _ _ X Om hΩ Pg hP h hh

/-- Companion to Theorem D.39 `thm:v8-estimability`: the centred error of the GLS estimator is exactly
N(0, hᵀ Pg h). Lean: `NewST.gls_error_gaussian` (`JointRootCert/NewST.lean`). -/
theorem thm_v8_estimability_gaussian
    {m : Type u_1}
    {d : Type u_2}
    [Fintype m]
    [Fintype d]
    [DecidableEq m]
    [DecidableEq d]
    {Ωs : Type u_3}
    [MeasurableSpace Ωs]
    (P : MeasureTheory.Measure Ωs)
    (ξ : Ωs → m → ℝ)
    (X : Matrix m d ℝ)
    {Om : Matrix m m ℝ}
    (hΩ : Om.PosDef)
    {Pg : Matrix d d ℝ}
    (hP : NewST.infoMat X Om * Pg * NewST.infoMat X Om = NewST.infoMat X Om)
    {h : d → ℝ}
    (hh : ∃ x, NewST.infoMat X Om *ᵥ x = h)
    (hG : ∀ (a : m → ℝ),
  MeasureTheory.Measure.map (fun ω => a ⬝ᵥ ξ ω) P = ProbabilityTheory.gaussianReal 0 (a ⬝ᵥ Om *ᵥ a).toNNReal)
    (θ : d → ℝ) :
      MeasureTheory.Measure.map (fun ω => Om⁻¹ *ᵥ X *ᵥ Pg *ᵥ h ⬝ᵥ (X *ᵥ θ + ξ ω) - h ⬝ᵥ θ) P =
        ProbabilityTheory.gaussianReal 0 (h ⬝ᵥ Pg *ᵥ h).toNNReal :=
  @NewST.gls_error_gaussian m d _ _ _ _ Ωs _ P ξ X Om hΩ Pg hP h hh hG θ

/-- Companion to Theorem D.39 `thm:v8-estimability`: if h is not in range(Xᵀ), no estimator whatsoever
is unbiased for hᵀθ at every θ. Lean: `NewST.no_unbiased_estimator` (`JointRootCert/NewST.lean`). -/
theorem thm_v8_estimability_no_unbiased
    {m : Type u_1}
    {d : Type u_2}
    [Fintype m]
    [Fintype d]
    [DecidableEq m]
    [DecidableEq d]
    {Ωs : Type u_3}
    [MeasurableSpace Ωs]
    (P : MeasureTheory.Measure Ωs)
    (ξ : Ωs → m → ℝ)
    (X : Matrix m d ℝ)
    (h : d → ℝ)
    (hne : ¬∃ a, Xᵀ *ᵥ a = h)
    (T : (m → ℝ) → ℝ) :
      ¬∀ (θ : d → ℝ), ∫ (ω : Ωs), T (X *ᵥ θ + ξ ω) ∂P = h ⬝ᵥ θ :=
  @NewST.no_unbiased_estimator m d _ _ _ _ Ωs _ P ξ X h hne T

/-- Companion to Theorem D.39 `thm:v8-estimability`: if h is not in range(Xᵀ), no real-valued
measurable upper limit has coverage at least 1 − α > 0 uniformly over θ. Lean:
`NewST.no_finite_ucl` (`JointRootCert/NewST.lean`). -/
theorem thm_v8_estimability_no_ucl
    {m : Type u_1}
    {d : Type u_2}
    [Fintype m]
    [Fintype d]
    [DecidableEq m]
    [DecidableEq d]
    {Ωs : Type u_3}
    [MeasurableSpace Ωs]
    (P : MeasureTheory.Measure Ωs)
    [MeasureTheory.IsFiniteMeasure P]
    (ξ : Ωs → m → ℝ)
    (hξ : Measurable ξ)
    (X : Matrix m d ℝ)
    (h : d → ℝ)
    (hne : ¬∃ a, Xᵀ *ᵥ a = h)
    (U : (m → ℝ) → ℝ)
    (hU : Measurable U)
    {α : ℝ}
    (hα : α < 1) :
      ¬∀ (θ : d → ℝ), ENNReal.ofReal (1 - α) ≤ (P : Set Ωs → ℝ≥0∞) {ω | h ⬝ᵥ θ ≤ U (X *ᵥ θ + ξ ω)} :=
  @NewST.no_finite_ucl m d _ _ _ _ Ωs _ P _ ξ hξ X h hne U hU α hα

/-! ### `prop:v8-schur`: Proposition D.40 (Singular nuisance blocks must be retained) -/

/-- **Proposition D.40** `prop:v8-schur`: Singular nuisance blocks must be retained.

Manuscript: Partition the parameter as (ψ, ν) and write V = [[A, B], [Bᵀ, C]] ⪰ 0, S = A − B C⁺
Bᵀ. For a target h = (g, 0), estimability is equivalent to g ∈ range(S). When estimable, hᵀV⁺h =
gᵀS⁺g. In particular, if S and A are positive definite, S^{−1} ⪰ A^{−1}: discarding nuisance
coupling can understate the variance.

Lean: `NewST.schur_estimable_iff` (`JointRootCert/NewST.lean`). Stated for any symmetric
generalised inverse G of C (C G C = C) in S, and any generalised inverses of V and S in the
variance identity; the Moore-Penrose pseudoinverses are such. -/
theorem prop_v8_schur
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {A : Matrix r r ℝ}
    {B : Matrix r s ℝ}
    {C : Matrix s s ℝ}
    {G : Matrix s s ℝ}
    (hV : (Matrix.fromBlocks A B Bᵀ C).PosSemidef)
    (hG : C * G * C = C)
    (hGs : Gᵀ = G)
    (g : r → ℝ) :
      (∃ u, Matrix.fromBlocks A B Bᵀ C *ᵥ u = g ⊕ᵥ 0) ↔ ∃ x, NewST.schurS A B G *ᵥ x = g :=
  @NewST.schur_estimable_iff r s _ _ _ _ A B C G hV hG hGs g

/-- Companion to Proposition D.40 `prop:v8-schur`: when (g, 0) is estimable, hᵀV⁺h = gᵀS⁺g. Lean:
`NewST.schur_variance` (`JointRootCert/NewST.lean`). -/
theorem prop_v8_schur_variance
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {A : Matrix r r ℝ}
    {B : Matrix r s ℝ}
    {C : Matrix s s ℝ}
    {G : Matrix s s ℝ}
    (hV : (Matrix.fromBlocks A B Bᵀ C).PosSemidef)
    (hG : C * G * C = C)
    (hGs : Gᵀ = G)
    {Pg : Matrix (r ⊕ s) (r ⊕ s) ℝ}
    {Sg : Matrix r r ℝ}
    (hP : Matrix.fromBlocks A B Bᵀ C * Pg * Matrix.fromBlocks A B Bᵀ C = Matrix.fromBlocks A B Bᵀ C)
    (hSg : NewST.schurS A B G * Sg * NewST.schurS A B G = NewST.schurS A B G)
    {g : r → ℝ}
    (hest : ∃ u, Matrix.fromBlocks A B Bᵀ C *ᵥ u = g ⊕ᵥ 0) :
      (g ⊕ᵥ 0) ⬝ᵥ Pg *ᵥ (g ⊕ᵥ 0) = g ⬝ᵥ Sg *ᵥ g :=
  @NewST.schur_variance r s _ _ _ _ A B C G hV hG hGs Pg Sg hP hSg g hest

/-- Companion to Proposition D.40 `prop:v8-schur`: if S and A are positive definite then S⁻¹ ⪰ A⁻¹.
Lean: `NewST.schur_inv_order` (`JointRootCert/NewST.lean`). -/
theorem prop_v8_schur_inv_order
    {r : Type u_1}
    {s : Type u_2}
    [Fintype r]
    [Fintype s]
    [DecidableEq r]
    [DecidableEq s]
    {A : Matrix r r ℝ}
    {B : Matrix r s ℝ}
    {C : Matrix s s ℝ}
    {G : Matrix s s ℝ}
    (hV : (Matrix.fromBlocks A B Bᵀ C).PosSemidef)
    (hG : C * G * C = C)
    (hGs : Gᵀ = G)
    (hS : (NewST.schurS A B G).PosDef)
    (hA : A.PosDef)
    (x : r → ℝ) :
      x ⬝ᵥ A⁻¹ *ᵥ x ≤ x ⬝ᵥ (NewST.schurS A B G)⁻¹ *ᵥ x :=
  @NewST.schur_inv_order r s _ _ _ _ A B C G hV hG hGs hS hA x

/-! ### `prop:df-lower-bound`: Proposition E.6 (Nonparametric [0, 1] distribution-free verification and multi-answer PAC lower bounds) -/

/-- **Proposition E.6** `prop:df-lower-bound`: Nonparametric [0, 1] distribution-free verification and multi-answer PAC lower bounds.

Manuscript: For bounded product oracles P = (P_x) ∈ P([0,1])^M with means μ_x and ε-optimal action
set A_ε(P), let KL_inf⁺(P_x, ν) = inf{KL(P_x‖Q) : E_Q[Y] ≥ ν}, KL_inf⁻(P_x, ν) = inf{KL(P_x‖Q) :
E_Q[Y] ≤ ν}, and for S ⊊ [M] define T_DF*(P; S, ε)^{−1} = sup_{w∈Δ_M} min_{z∉S} inf_{t∈[ε,1]} (w_z
KL_inf⁺(P_z, t) + Σ_{y∈S: μ_y > t−ε} w_y KL_inf⁻(P_y, t−ε)). Then every uniformly (ε, δ)-PAC
algorithm over P([0,1])^M, δ ∈ (0, 1/2), satisfies: (a) if P_P(â = a) ≥ p_a > δ for some a ∈
A_ε(P), then E_P[τ] ≥ kl(p_a, δ) T_DF*(P; S(a), ε); when |A_ε(P)| = 1 (or when verifying a fixed a
∈ A_ε(P) with probability ≥ 1 − δ), E_P[τ] ≥ T_ver* = kl(1−δ, δ) min_{a∈A_ε(P)} T_DF*(P; S(a), ε).
(b) Even when |A_ε(P)| > 1, E_P[τ] ≥ max{kl(1−δ, δ) T_DF*(P; ∪_{a∈A_ε(P)} S(a), ε), kl(max(δ,
(1−δ)/|A_ε(P)|), δ) min_{a∈A_ε(P)} T_DF*(P; S(a), ε)}. Moreover, restricting to t_0 = min(1,
max_{y∈S} μ_y + ε) yields the outsider-only bound T_DF*(P; S, ε) ≥ T_out*(P; S, ε) = Σ_{z∉S}
KL_inf⁺(P_z, t_0)^{−1}, and replacing KL_inf^±(P_x, ν) by kl(μ_x, ν) yields the worst-case
Bernoulli bound T_DF,Bern* ≥ T_DF,NP*.

Lean: `FinalDFLB.df_fixed_action` (`JointRootCert/FinalDFLB.lean`). Procedures are adaptive
sampling-and-stopping procedures against arbitrary arm laws (`GenKL.Proc`, with a measurable
decision `dec`); E_P[τ] is `GenKL.expObs` in [0, ∞] and is not assumed finite; T_DF* is
`FinalDFLB.TDF` (as the inverse of the supremum, in [0, ∞]). The main statement is the
fixed-action bound of (a), where a ∈ A_ε(P) is not needed (it follows from p_a > δ). Corrections:
(1) the proposition needs 0 < ε < 1 (at ε = 1 the lower bounds are false: T_DF* = ∞ on an instance
where stopping at once is PAC), and every bound is proved for ε < 1; (2) the outsider-only bound
is false as printed when max_{y∈S} μ_y + ε > 1 and some outsider is the point mass at 1 (formal
counterexample), and is proved under max_{y∈S} μ_y + ε ≤ 1; (3) the Bernoulli ordering is true as
printed, but the printed proof step KL_inf⁺(P, ν) ≥ kl(μ, ν) is false for ν < μ (formal
counterexample) and is replaced by a monotonicity argument. Not proved: the outsider-only bound in
the clipped case when no outsider is the point mass at 1 (there T_out* = 0 and the bound is
trivial). PAC procedures exist only in a degenerate formal instance (`FinalDFLB.pac_nonvacuous`). -/
theorem prop_df_lower_bound
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_2}
    [Countable A]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    (S : A → Finset ι)
    (Pr : GenKL.Proc ι ℝ Sd)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (dec : Sd → List ℝ → A)
    {ε : ℝ}
    {δ : ℝ}
    (hdec : FinalDFLB.MeasDec dec)
    (hPAC : FinalDFLB.PAC S Pr ν dec ε δ)
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (hε1 : ε < 1)
    (a : A)
    {p : ℝ}
    (hδp : δ < p)
    (hp : p ≤ (GenKL.probStop Pr ν P fun s h => dec s h = a).toReal) :
      ENNReal.ofReal (bkl p δ) * FinalDFLB.TDF P (S a) ε ≤ FinalDFLB.expTau Pr ν P :=
  @FinalDFLB.df_fixed_action ι _ _ A _ Sd _ S Pr ν _ dec ε δ hdec hPAC P hP hε1 a p hδp hp

/-- Companion to Proposition E.6 `prop:df-lower-bound`: the common core of (a) and (b): if a set T of
actions with supports in U is returned with probability at least p > δ, then E_P[τ] ≥ kl(p, δ)
T_DF*(P; U, ε). Lean: `FinalDFLB.df_core` (`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_core
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_2}
    [Countable A]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    (S : A → Finset ι)
    (Pr : GenKL.Proc ι ℝ Sd)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (dec : Sd → List ℝ → A)
    {ε : ℝ}
    {δ : ℝ}
    (hdec : FinalDFLB.MeasDec dec)
    (hPAC : FinalDFLB.PAC S Pr ν dec ε δ)
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (hε1 : ε < 1)
    {T : A → Prop}
    {U : Finset ι}
    (hTU : ∀ (a : A), T a → S a ⊆ U)
    {p : ℝ}
    (hδp : δ < p)
    (hp : p ≤ (GenKL.probStop Pr ν P fun s h => T (dec s h)).toReal) :
      ENNReal.ofReal (bkl p δ) * FinalDFLB.TDF P U ε ≤ FinalDFLB.expTau Pr ν P :=
  @FinalDFLB.df_core ι _ _ A _ Sd _ S Pr ν _ dec ε δ hdec hPAC P hP hε1 T U hTU p hδp hp

/-- Companion to Proposition E.6 `prop:df-lower-bound`: clause (a), verification of a fixed action
returned with probability at least 1 − δ: E_P[τ] ≥ T_ver*. Lean: `FinalDFLB.df_verification`
(`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_verification
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_2}
    [Countable A]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    (S : A → Finset ι)
    (Pr : GenKL.Proc ι ℝ Sd)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (dec : Sd → List ℝ → A)
    {ε : ℝ}
    {δ : ℝ}
    (hdec : FinalDFLB.MeasDec dec)
    (hPAC : FinalDFLB.PAC S Pr ν dec ε δ)
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (hε1 : ε < 1)
    (hδ : δ < 1 / 2)
    (a : A)
    (ha : FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) a)
    (hver : 1 - δ ≤ (GenKL.probStop Pr ν P fun s h => dec s h = a).toReal) :
      ENNReal.ofReal (bkl (1 - δ) δ) *
          ⨅ b, ⨅ (_ : FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) b), FinalDFLB.TDF P (S b) ε ≤
        FinalDFLB.expTau Pr ν P :=
  @FinalDFLB.df_verification ι _ _ A _ Sd _ S Pr ν _ dec ε δ hdec hPAC P hP hε1 hδ a ha hver

/-- Companion to Proposition E.6 `prop:df-lower-bound`: clause (a), unique-answer bound: when at most
one action is ε-optimal, E_P[τ] ≥ T_ver*. Lean: `FinalDFLB.df_unique_answer`
(`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_unique
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_2}
    [Countable A]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    (S : A → Finset ι)
    (Pr : GenKL.Proc ι ℝ Sd)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (dec : Sd → List ℝ → A)
    {ε : ℝ}
    {δ : ℝ}
    (hdec : FinalDFLB.MeasDec dec)
    (hPAC : FinalDFLB.PAC S Pr ν dec ε δ)
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (hε1 : ε < 1)
    (hδ : δ < 1 / 2)
    (huniq : ∀ (a b : A),
  FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) a → FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) b → a = b) :
      ENNReal.ofReal (bkl (1 - δ) δ) *
          ⨅ b, ⨅ (_ : FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) b), FinalDFLB.TDF P (S b) ε ≤
        FinalDFLB.expTau Pr ν P :=
  @FinalDFLB.df_unique_answer ι _ _ A _ Sd _ S Pr ν _ dec ε δ hdec hPAC P hP hε1 hδ huniq

open Classical in
/-- Companion to Proposition E.6 `prop:df-lower-bound`: clause (b), `eq:df-pac-multi`: the maximum of
the union term and the pigeonhole term. Lean: `FinalDFLB.df_pac_multi`
(`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_pac_multi
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {A : Type u_2}
    [Fintype A]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    (S : A → Finset ι)
    (Pr : GenKL.Proc ι ℝ Sd)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (dec : Sd → List ℝ → A)
    {ε : ℝ}
    {δ : ℝ}
    (hdec : FinalDFLB.MeasDec dec)
    (hPAC : FinalDFLB.PAC S Pr ν dec ε δ)
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (hε1 : ε < 1)
    (hδ : δ < 1 / 2) :
      max
          (ENNReal.ofReal (bkl (1 - δ) δ) *
            FinalDFLB.TDF P (Finset.biUnion {a | FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) a} S) ε)
          (ENNReal.ofReal
              (bkl (max δ ((1 - δ) / (↑(Finset.card {a | FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) a}) : ℝ))) δ) *
            ⨅ b, ⨅ (_ : FinalDFLB.EpsOpt S ε (fun x => GenKL.mean (P x)) b), FinalDFLB.TDF P (S b) ε) ≤
        FinalDFLB.expTau Pr ν P :=
  @FinalDFLB.df_pac_multi ι _ _ A _ Sd _ S Pr ν _ dec ε δ hdec hPAC P hP hε1 hδ

/-- Companion to Proposition E.6 `prop:df-lower-bound`: clause (b), outsider-only bound in corrected
form, under max_{y∈S} μ_y + ε ≤ 1. Lean: `FinalDFLB.df_outsider` (`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_outsider
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    {S : Finset ι}
    (hS : S.Nonempty)
    {ε : ℝ}
    (hle : (S.sup' hS fun y => GenKL.mean (P y)) + ε ≤ 1) :
      ∑ z ∈ Sᶜ, (GenKL.KinfUp (P z) (min 1 ((S.sup' hS fun y => GenKL.mean (P y)) + ε)))⁻¹ ≤ FinalDFLB.TDF P S ε :=
  @FinalDFLB.df_outsider ι _ _ P hP S hS ε hle

/-- Companion to Proposition E.6 `prop:df-lower-bound`: counterexample to the outsider-only bound as
printed: one outsider with the point mass at 1, one retained Bernoulli(1 − ε/2) terminal. Lean:
`FinalDFLB.df_outsider_false` (`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_outsider_false
    {ε : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε < 1) :
      (∀ (b : Bool), GenKL.IsLaw01 (FinalDFLB.cexP ε b)) ∧
        1 < (Finset.sup' {false} (Finset.singleton_nonempty false) fun y => GenKL.mean (FinalDFLB.cexP ε y)) + ε ∧
          ∑ z ∈ {false}ᶜ,
                (GenKL.KinfUp (FinalDFLB.cexP ε z)
                    (min 1
                      ((Finset.sup' {false} (Finset.singleton_nonempty false) fun y => GenKL.mean (FinalDFLB.cexP ε y)) +
                        ε)))⁻¹ =
              ∞ ∧
            FinalDFLB.TDF (FinalDFLB.cexP ε) {false} ε < ∞ ∧
              ¬∑ z ∈ {false}ᶜ,
                    (GenKL.KinfUp (FinalDFLB.cexP ε z)
                        (min 1
                          ((Finset.sup' {false} (Finset.singleton_nonempty false) fun y => GenKL.mean (FinalDFLB.cexP ε y)) +
                            ε)))⁻¹ ≤
                  FinalDFLB.TDF (FinalDFLB.cexP ε) {false} ε :=
  @FinalDFLB.df_outsider_false ε hε0 hε1

/-- Companion to Proposition E.6 `prop:df-lower-bound`: clause (b), the Bernoulli ordering: the
nonparametric objective dominates the Bernoulli objective after the inner infimum over t. Lean:
`FinalDFLB.df_bern_ordering` (`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_bern_ordering
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (S : Finset ι)
    (ε : ℝ) :
      FinalDFLB.TDF P S ε ≤ FinalDFLB.TDFBern (fun x => GenKL.mean (P x)) S ε :=
  @FinalDFLB.df_bern_ordering ι _ _ P hP S ε

/-- Companion to Proposition E.6 `prop:df-lower-bound`: clause (b): the characteristic time of an
instance is at most that of the Bernoulli instance with the same means. Lean:
`FinalDFLB.df_bernoulli_hardest` (`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_bernoulli_hardest
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {P : ι → MeasureTheory.Measure ℝ}
    (hP : ∀ (x : ι), GenKL.IsLaw01 (P x))
    (S : Finset ι)
    (ε : ℝ) :
      FinalDFLB.TDF P S ε ≤ FinalDFLB.TDF (fun x => GenKL.bern01 (GenKL.mean (P x))) S ε :=
  @FinalDFLB.df_bernoulli_hardest ι _ _ P hP S ε

/-- Companion to Proposition E.6 `prop:df-lower-bound`: counterexample to the printed proof step: for
P = Bernoulli(3/4) and ν = 1/2, KL_inf⁺(P, ν) = 0 < kl(3/4, 1/2). Lean:
`FinalDFLB.kinf_two_sided_false` (`JointRootCert/FinalDFLB.lean`). -/
theorem prop_df_lower_bound_kinf_false :
      GenKL.IsLaw01 (GenKL.bern01 (3 / 4)) ∧
        GenKL.KinfUp (GenKL.bern01 (3 / 4)) (1 / 2) = 0 ∧
          ¬GenKL.bklE (GenKL.mean (GenKL.bern01 (3 / 4))) (1 / 2) ≤ GenKL.KinfUp (GenKL.bern01 (3 / 4)) (1 / 2) :=
  @FinalDFLB.kinf_two_sided_false

end JointRootCert.Manuscript
