/-
Joint Root Certification: reviewer-facing index of the manuscript's numbered results, part 2
(main-text results 2.3-2.8, directed containment, adaptive contrast acquisition, and the
MIN-MAX scope boundary).
-/
import JointRootCert

/-!
# Index of the manuscript's numbered results, part 2

`JointRootCert/Manuscript.lean` indexes the 62 results of the earlier manuscript version. The
current `manuscript/joint_cert_manuscript.tex` has 149 numbered results; the 87 added ones are
indexed in `Manuscript2.lean`, `Manuscript3.lean` and `Manuscript4.lean`, with the conventions of
`Manuscript.lean`. This file covers 21 of them, in the order of the LaTeX source:

* the six new main-text results, Proposition 2.3 to Theorem 2.8, each of which restates an
  appendix result;
* Proposition A.5 (directed containment);
* the appendix on adaptive contrast acquisition, Lemma C.1 to Proposition C.14;
* Theorem O.1 (adversarial MIN-MAX continuations).

Numbers (Theorem 2.5, Lemma C.1, ...) are those the LaTeX source produces: one counter per
section, shared by all theorem-like environments (remarks included).

Each section contains

* a main theorem named after the LaTeX label (`thm:main-gap-exact` becomes
  `thm_main_gap_exact`), whose doc comment gives the manuscript statement in words (notation
  paraphrased), the Lean theorem it restates, the modelling notes, and, where the printed
  statement is false or needs a hypothesis it does not state, what was corrected or added;
* companion theorems (suffixed names) for the other clauses of the statement, for corrected or
  alternative forms, for the forms on the sequential experiment, and for instances.

Every theorem here restates, in full, the statement of the Lean theorem cited in its doc comment
and is proved by applying that theorem to the hypotheses. Lean therefore checks that each
statement printed in this file is the cited theorem's statement (up to definitional unfolding);
nothing new is proved here. The statements were produced by printing the elaborated types of the
cited theorems and checking that they elaborate back to the same propositions; a few are printed
with the measurable-space argument of `Measurable`/`MeasurableSet` written explicitly
(`Measurable[ℱ t]`), with a type ascription on a set literal or a binder, or with named arguments,
where the default printing does not elaborate.

Definitions used in the statements live in the cited files. The audit of these results against the
manuscript, with the list of manuscript issues, is `lean/AUDIT_ROUND3.md`.
-/

universe u u_1 u_2 u_3 u_4 u_5 u_6

-- The statements are printed from elaborated types, which keep the names of bound variables
-- that the statement does not use.
set_option linter.unusedVariables false

namespace JointRootCert.Manuscript

-- Notation for conditional probability `P[E | R]` and conditional expectation `μ[f | m]`, and
-- Minkowski sums of sets. Where a statement uses classical decidability instances (a `Finset`
-- filter or an `if` on a proposition with no decision procedure), the theorem is preceded by
-- `open Classical in`.
open scoped ProbabilityTheory MeasureTheory Pointwise

/-! ### `prop:main-mixture-separation`: Proposition 2.3 (Mixture versus singleton acquisition) -/

/-- **Proposition 2.3** `prop:main-mixture-separation`: Mixture versus singleton acquisition.

Manuscript: There exists a two-dimensional bounded-feature, unit-noise Gaussian family with a
measurement proxy, tolerance ε_R = 1/(2R) and a common alternating forced-exploration schedule of
period q. The specified fixed-candidate mixture and singleton acquisition policies use the same
exact unrestricted ellipsoidal stop and are uniformly δ-correct on the unit parameter ball. At θ =
0, as H = min{R, q} → ∞, E₀ τ_mix = O_δ(1) and E₀ τ_sing = Θ_δ(H log(eH)).

Lean: `CloseF4.main_mixture_separation_exact` (`JointRootCert/CloseF4.lean`). This restates
Theorem C.12 `thm:unbounded-mixture-separation` and is proved for the same objects (see that entry
for the model): noise is two i.i.d. standard Gaussian tapes (`NewF4.μ` on `NewF4.Ω`), `a = 1/R`,
the two policies are the dictionary policies with the contrast rules `hmixR a` and `hsingR`, and
`τd` is the first time the exact regret of a root action over the confidence ellipsoid is at most
`a/2`. For every `0 < δ < 1` there are constants `Cδ < ∞`, `C' > 0`, `c > 0`, `Hδ` depending only
on `δ` such that for all `R, q ≥ 2`: both stopping times are measurable and both policies are
δ-correct at every `θ` of the unit ball; `E₀ τ_mix ≤ Cδ`; `E₀ τ_sing ≤ C' H log(eH)`; and `E₀
τ_sing ≥ c H log(eH)` when `H = min R q ≥ Hδ`. Expectations are lower integrals of the `ℕ∞`-valued
stopping times. "δ-correct" is the bound on the probability that some root action is ever
certified while its true regret exceeds the tolerance, which covers every tie rule. -/
theorem prop_main_mixture_separation
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1) :
      ∃ Cδ C' c Hδ,
        Cδ < ⊤ ∧
          0 < C' ∧
            0 < c ∧
              ∀ (R q : ℕ),
                2 ≤ R →
                  2 ≤ q →
                    (∀ (θ0 θ1 : ℝ),
                        θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
                          ∀ hrR ∈ ({CloseF4.hmixR (1 / (↑R : ℝ)), CloseF4.hsingR} : Set (ℝ → ℝ → ℝ → ℝ → ℝ)),
                            Measurable (CloseF4.τd (1 / (↑R : ℝ)) δ q hrR θ0 θ1) ∧
                              (NewF4.μ : Set NewF4.Ω → ENNReal)
                                  {ω |
                                    ∃ t,
                                      CloseF4.dcertA (1 / (↑R : ℝ)) δ q hrR θ0 θ1 t ω ∧
                                          1 / (↑R : ℝ) / 2 < CloseF4.regretA (1 / (↑R : ℝ)) (θ0, θ1) ∨
                                        CloseF4.dcertB (1 / (↑R : ℝ)) δ q hrR θ0 θ1 t ω ∧
                                          1 / (↑R : ℝ) / 2 < CloseF4.regretB (1 / (↑R : ℝ)) (θ0, θ1)} ≤
                                ENNReal.ofReal δ) ∧
                      ∫⁻ (ω : NewF4.Ω),
                            (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q (CloseF4.hmixR (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                          Cδ ∧
                        ∫⁻ (ω : NewF4.Ω), (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                            ENNReal.ofReal (C' * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ∧
                          (Hδ ≤ min R q →
                            ENNReal.ofReal (c * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ≤
                              ∫⁻ (ω : NewF4.Ω), (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR 0 0 ω) : ENNReal) ∂NewF4.μ) :=
  @CloseF4.main_mixture_separation_exact δ h0 h1

/-! ### `prop:main-summed-tails`: Proposition 2.4 (Localized posterior certification) -/

/-- **Proposition 2.4** `prop:main-summed-tails`: Localized posterior certification.

Manuscript: Under a correctly specified Gaussian posterior, choose a history-measurable p_z ∈
Δ(S(a)) for each outsider. A violation requires that the outsider exceed this mixture by more than
ε. Hence q_t(a) ≤ Q_t(a) := Σ_{z ∉ S(a)} Φ̄(H_t(z, p_z)), where Φ̄ = 1 − Φ and deterministic
contrasts use their exact indicator, consistent with the infinite-margin convention. Returning
only when Q_t(a) ≤ δ bounds posterior error by δ conditional on return, including at adaptive
stopping times.

Lean: `NewST.summed_tail_posterior` (`JointRootCert/NewST.lean`). This restates part (a) of
`thm:summed-tail-qp`. The main theorem is the posterior bound for one action: `ν` is the posterior
of the vector of terminal values, `O` the set of outsiders, `NewST.exceedSet O S ε` the violation
event (the best outsider exceeds the best retained terminal by more than ε) and `NewST.Qsum` the
summed tail `Q_t(a)` with the indicator convention for zero-variance contrasts; the bound is
`min(1, Q_t(a))`. Only the Gaussian law of each witness contrast is used (hypothesis `hG`), which
holds when `ν = N(m, Σ)`; no independence across contrasts. Companions: the first sentence (a
violation needs an outsider above every retained mixture); the stopping-time statement P(τ < ∞,
regret of the returned action > ε) ≤ δ · P(τ < ∞) for a posterior kernel `κ`, an adapted returned
action and a stopping time with `{τ = t}` in the time-`t` history; and the step to the conditional
probability given return. -/
theorem prop_main_summed_tails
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
    (hvar : ∀ z ∈ O, 0 ≤ NewST.wit z (p z) ⬝ᵥ Sig.mulVec (NewST.wit z (p z)))
    (hG : ∀ z ∈ O,
  MeasureTheory.Measure.map (fun x => NewST.wit z (p z) ⬝ᵥ x) ν =
    ProbabilityTheory.gaussianReal (NewST.wit z (p z) ⬝ᵥ m)
      (NewST.wit z (p z) ⬝ᵥ Sig.mulVec (NewST.wit z (p z))).toNNReal) :
      (ν : Set (Z → ℝ) → ENNReal) (NewST.exceedSet O S ε) ≤ min 1 (ENNReal.ofReal (NewST.Qsum O ε m Sig p)) :=
  @NewST.summed_tail_posterior Z _ _ ν _ O S ε m Sig p hp0 hpS hp1 hvar hG

/-- Companion to Proposition 2.4 `prop:main-summed-tails`: if the regret of a support exceeds ε, some
excluded terminal exceeds every retained mixture by more than ε. Lean:
`NewMain.violation_exceeds_mixture` (`JointRootCert/NewMain.lean`). -/
theorem prop_main_summed_tails_violation
    {Z : Type u_1}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {S : Finset Z}
    (hS : S.Nonempty)
    (f : Z → ℝ)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ε < regret S hS f) :
      ∃ z ∉ S, ∀ p ∈ simplex ↥S, ε < f z - ∑ y, p y * f (↑y : Z) :=
  @NewMain.violation_exceeds_mixture Z _ _ _ S hS f ε hε h

/-- Companion to Proposition 2.4 `prop:main-summed-tails`: returning only when Q_τ ≤ δ, at an adaptive
stopping time, gives P(τ < ∞ and the returned action violates) ≤ δ · P(τ < ∞), with no union bound
over times. Lean: `NewST.summed_tail_stopping` (`JointRootCert/NewST.lean`). -/
theorem prop_main_summed_tails_stopping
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
    (hτ : ∀ (t : ℕ), MeasurableSet[ℱ t] {ω | τ ω = (↑t : ℕ∞)})
    (ahat : ℕ → Ω → A)
    (hahat : ∀ (t : ℕ) (a : A), MeasurableSet[ℱ t] {ω | ahat t ω = a})
    (κ : ℕ → Ω → MeasureTheory.Measure (Z → ℝ))
    [∀ (t : ℕ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (κ t ω)]
    (hκ : ∀ (t : ℕ) (B : Set Ω),
  MeasurableSet[ℱ t] B →
    ∀ (D : Set (Z → ℝ)),
      MeasurableSet D → (P : Set Ω → ENNReal) (B ∩ μ ⁻¹' D) = ∫⁻ (ω : Ω) in B, (κ t ω : Set (Z → ℝ) → ENNReal) D ∂P)
    (mean : ℕ → Ω → Z → ℝ)
    (Sig : ℕ → Ω → Matrix Z Z ℝ)
    (hSig : ∀ (t : ℕ) (ω : Ω) (g : Z → ℝ), 0 ≤ g ⬝ᵥ (Sig t ω).mulVec g)
    (hGauss : ∀ (t : ℕ) (ω : Ω) (g : Z → ℝ),
  MeasureTheory.Measure.map (fun x => g ⬝ᵥ x) (κ t ω) =
    ProbabilityTheory.gaussianReal (g ⬝ᵥ mean t ω) (g ⬝ᵥ (Sig t ω).mulVec g).toNNReal)
    (p : ℕ → Ω → A → Z → Z → ℝ)
    (hp0 : ∀ (t : ℕ) (ω : Ω) (a : A), ∀ z ∈ O a, ∀ (y : Z), 0 ≤ p t ω a z y)
    (hpS : ∀ (t : ℕ) (ω : Ω) (a : A), ∀ z ∈ O a, ∀ y ∉ S a, p t ω a z y = 0)
    (hp1 : ∀ (t : ℕ) (ω : Ω) (a : A), ∀ z ∈ O a, ∑ y, p t ω a z y = 1)
    (hstop : ∀ (t : ℕ) (ω : Ω), τ ω = (↑t : ℕ∞) → NewST.Qsum (O (ahat t ω)) ε (mean t ω) (Sig t ω) (p t ω (ahat t ω)) ≤ δ) :
      (P : Set Ω → ENNReal) {ω | ∃ (t : ℕ), τ ω = (↑t : ℕ∞) ∧ μ ω ∈ NewST.exceedSet (O (ahat t ω)) (S (ahat t ω)) ε} ≤
        ENNReal.ofReal δ * (P : Set Ω → ENNReal) {ω | τ ω ≠ ⊤} :=
  @NewST.summed_tail_stopping Z _ _ Ω m0 P ℱ hℱ A _ O S ε δ μ τ hτ ahat hahat κ _ hκ mean Sig hSig hGauss p hp0 hpS hp1 hstop

/-- Companion to Proposition 2.4 `prop:main-summed-tails`: the same bound as a conditional probability
given return, P(E | R) ≤ δ. Lean: `NewST.summed_tail_stopping_cond` (`JointRootCert/NewST.lean`). -/
theorem prop_main_summed_tails_stopping_cond
    {Ω : Type u_2}
    {m0 : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure P]
    {δ : ℝ}
    {E : Set Ω}
    {R : Set Ω}
    (hR : MeasurableSet R)
    (hER : E ⊆ R)
    (h : (P : Set Ω → ENNReal) E ≤ ENNReal.ofReal δ * (P : Set Ω → ENNReal) R) :
      P[E | R] ≤ ENNReal.ofReal δ :=
  @NewST.summed_tail_stopping_cond Ω m0 P _ δ E R hR hER h

/-! ### `thm:main-df-lcv`: Theorem 2.5 (Model-independent sequential validation) -/

open Classical in
/-- **Theorem 2.5** `thm:main-df-lcv`: Model-independent sequential validation.

Manuscript: At each epoch j, condition on the entire planning history. Suppose the single
candidate, survivor set, mixtures, counts and test families are chosen before the fresh
conditionally independent bounded observations with fixed means. If each selected test has
conditional false rejection probability at most α_j under its null and Σ_j α_j ≤ δ, then the
survivor-elimination procedure satisfies Pr_μ(τ < ∞, r_μ(â) > ε) ≤ δ. No additional error-budget
split over outsiders is required.

Lean: `NewDF.df_lcv_se_safety` (`JointRootCert/NewDF.lean`). This restates `thm:df-lcv-se-safety`.
`𝒢 j` is the planning history before epoch `j`; the candidate `act j` and the survivor set `surv
j` are `𝒢 j`-measurable; `rej j z` is the rejection event of the test of outsider `z` and `null j
z` its null event, which contains every outcome at which `z` beats all retained terminals of the
current candidate by more than ε. As in the main text, the level of each test is a hypothesis
(`hvalid`: for every `𝒢 j`-measurable event `B`, P(B ∩ null ∩ reject) ≤ α_j P(B)); mixtures,
counts and the fresh observations enter only through it. Survivors start as the complement of the
candidate's support, lose the rejected outsiders while the candidate is kept, and are reset when
it changes; the candidate is certified when no survivor remains. The conclusion bounds by δ the
probability that an ε-incorrect candidate is ever certified. The companion discharges `hvalid` for
the three tests of `thm:df-lcv-bounds` (Hoeffding, empirical Bernstein, linear KL) chosen
predictably per outsider, on observation blocks satisfying the contract `NewDF.Contract`
(observations in [0,1] with fixed conditional means). -/
theorem thm_main_df_lcv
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
  MeasurableSet[𝒢 j] B → (μ : Set Ω → ENNReal) (B ∩ (null j z ∩ rej j z)) ≤ ENNReal.ofReal (α j) * (μ : Set Ω → ENNReal) B)
    (h0 : ∀ (ω : Ω), surv 0 ω = (supp (act 0 ω))ᶜ)
    (hstep : ∀ (j : ℕ) (ω : Ω),
  surv (j + 1) ω = if act (j + 1) ω = act j ω then {z ∈ surv j ω | ω ∉ rej j z} else (supp (act (j + 1) ω))ᶜ)
    {δ : ℝ}
    (hsum : ∑' (j : ℕ), ENNReal.ofReal (α j) ≤ ENNReal.ofReal δ) :
      (μ : Set Ω → ENNReal) (⋃ J, {ω | NewDF.Incorrect θ ε (supp (act J ω)) ∧ {z ∈ surv J ω | ω ∉ rej J z} = ∅}) ≤
        ENNReal.ofReal δ :=
  @NewDF.df_lcv_se_safety Ω m0 μ ι _ _ _ A _ supp θ ε hε 𝒢 h𝒢 act hact surv hsurv rej null hnull α hvalid h0 hstep δ hsum

open Classical in
/-- Companion to Theorem 2.5 `thm:main-df-lcv`: the same conclusion with the level of each test
proved, for a predictable choice among the Hoeffding, empirical-Bernstein and linear-KL tests of
`thm:df-lcv-bounds` on fresh blocks of bounded observations. Lean:
`CloseDF.df_lcv_se_safety_concrete` (`JointRootCert/CloseDF.lean`). -/
theorem thm_main_df_lcv_concrete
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
    (hact : ∀ (j : ℕ) (a : A), MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (surv : ℕ → Ω → Finset ι)
    (hsurv : ∀ (j : ℕ) (z : ι), MeasurableSet[ℱ j 0] {ω | z ∈ surv j ω})
    (p : ℕ → Ω → ι → ι → ℝ)
    (hp : ∀ (j : ℕ) (z y : ι), Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ (j : ℕ) (ω : Ω), ∀ z ∈ surv j ω, NewDF.IsMix (supp (act j ω)) (p j ω z))
    (hpos : ∀ (j : ℕ) (ω : Ω), ∀ z ∈ surv j ω, ∀ (i : ι), NewDF.contrast (p j ω z) z i ≠ 0 → 0 < NewDF.cnt (I j ω) (N j ω) i)
    (sel : ℕ → ι → Ω → CloseDF.TestKind)
    (hsel : ∀ (j : ℕ) (z : ι) (k : CloseDF.TestKind), MeasurableSet[ℱ j 0] {ω | sel j z ω = k})
    (α : ℕ → ℝ)
    (hα : ∀ (j : ℕ), 0 < α j)
    (muh : ℕ → ι → ℕ → Ω → ℝ)
    (hmuhm : ∀ (j : ℕ) (z : ι) (t : ℕ), Measurable[ℱ j t] (muh j z t))
    (hmuh : ∀ (j : ℕ) (z : ι) (t : ℕ) (ω : Ω), muh j z t ω ∈ Set.Icc 0 1)
    {κE : Type u_4}
    [Fintype κE]
    [Nonempty κE]
    (πE : ℕ → ι → κE → Ω → ℝ)
    (ηE : ℕ → ι → κE → Ω → ℝ)
    (hπEm : ∀ (j : ℕ) (z : ι) (k : κE), Measurable[ℱ j 0] (πE j z k))
    (hηEm : ∀ (j : ℕ) (z : ι) (k : κE), Measurable[ℱ j 0] (ηE j z k))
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
    (hπKm : ∀ (j : ℕ) (z : ι) (k : κK), Measurable[ℱ j 0] (πK j z k))
    (hηKm : ∀ (j : ℕ) (z : ι) (k : κK), Measurable[ℱ j 0] (ηK j z k))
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
      (μ : Set Ω → ENNReal)
          (⋃ J,
            {ω |
              NewDF.Incorrect θ ε (supp (act J ω)) ∧
                {z ∈ surv J ω | ¬CloseDF.seRej sel p I N Y α ε muh πE ηE πK ηK ΨK J z ω} = ∅}) ≤
        ENNReal.ofReal δ :=
  @CloseDF.df_lcv_se_safety_concrete Ω m0 μ ι _ _ _ A _ supp θ hθ ε hε ℱ Y I N hC act hact surv hsurv p hp hmix hpos sel hsel α hα muh hmuhm hmuh κE _ _ πE ηE hπEm hηEm hπE0 hπE1 hηE0 hb hlam κK _ πK ηK ΨK hπKm hηKm hπK0 hπK1 hΨ h0 hstep δ hsum

/-! ### `thm:main-gap-exact`: Theorem 2.6 (Variance-sensitive exact certification) -/

/-- **Theorem 2.6** `thm:main-gap-exact`: Variance-sensitive exact certification.

Manuscript: For 0 ≤ ε ≤ 1/4, 0 < δ < 1/2, observations in [0,1] with fixed conditional means and
deterministic conditional variance bounds s_i ≤ 1/4, the restarted precision policy of the
appendix is δ-safe. If G_sep > 0, it returns almost surely with expected observations E τ ≤ N_init
+ O[Σ_{i=1}^{M} (s_i/d_i² + 1/d_i)(1 + log(d_i/G_sep)) log(M/(δ G_sep))]. The policy does not
require knowledge of the gaps or variance bounds. For Γ₀ > 0 the bound is uniform down to ε = 0.
(Here Δ_i = μ_* − μ_i, Γ₀ is the largest exterior separation of a pool support, G_sep = max{ε, Γ₀}
and d_i = max{G_sep, Δ_i}.)

Lean: `FinalGap.main_gap_exact` (`JointRootCert/FinalGap.lean`). `K` is the number of terminals (M
in the text) and the theorem assumes `K ≥ 2`. `F` is the known support family with its pool and
fallback; `NewC12.Gsep`, `NewC12.gI`, `NewC12.Gam0`, `NewC12.gapD` are G_sep, d_i, Γ₀, Δ_i. The
main theorem is stated on tables of potential observations indexed by epoch, coordinate, precision
round and call (`Yev`, `Ycal`) satisfying the contracts `CloseC12.EpochContract` and
`CloseC12.EpochCostContract` (values in [0,1], conditional means `θ i`, conditional variances at
most `s i`), with admissible budgets `T`. Its four clauses: (1) the probability that an
ε-incorrect action passes the action test at a reached round of an entered epoch is at most δ/15 <
δ; (2) at ε = 0 the same bound for actions retaining no global maximiser; (3) if G_sep > 0, the
event that every epoch is entered is null and the expected number of observations (initial cost
plus every observation of every entered call) is at most `Ninit + C Σ_i (…)` with the explicit
constant `C = 3·36480·32768` in place of O, and log(K/δ) + log(1/G_sep) = log(K/(δ G_sep)); (4) if
Γ₀ > 0, for every ε ≤ Γ₀ the same bound with G_sep replaced by Γ₀, an expression free of ε. The
policy's inputs are ε, δ, K and the family only. Companions: the Bernoulli instance with no
hypothesis on the observations; and the forms for the sequential experiment, in which the policy
is run one observation at a time and the cost is the number of sequential observations
(`SeqSched.SeqGapResult`), with no schedule hypothesis: for a potential-outcome environment under
a martingale contract, for any sequential experiment driven by the policy, for independent streams
read in order, and with the action actually returned by the run as the object of the safety
statement. The initial cost `Ninit` is a constant in all forms (a random integrable initial cost
is not treated). `SeqSched11.lean` has not had an independent review. -/
theorem thm_main_gap_exact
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
    (hε : 0 ≤ ε)
    (hε4 : ε ≤ 1 / 4)
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : CloseC12.EpochContract μ θ Yev Ycal ℱ)
    (hKc : CloseC12.EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      ((μ : Set Ω → ENNReal)
              {ω |
                ∃ h,
                  NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                    ∃ m ≤ h,
                      NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                        ∃ a,
                          NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                            ¬NewC12.Correct F ε θ a} ≤
            ENNReal.ofReal (δ / 15) ∧
          δ / 15 < δ) ∧
        (ε = 0 →
            (μ : Set Ω → ENNReal)
                {ω |
                  ∃ h,
                    NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                      ∃ m ≤ h,
                        NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                          ∃ a,
                            NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                              ¬∃ y ∈ F.S a, θ y = NewC12.thetaStar θ} ≤
              ENNReal.ofReal (δ / 15)) ∧
          (0 < NewC12.Gsep F ε θ →
              (μ : Set Ω → ENNReal) (⋂ h, NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h) = 0 ∧
                ∫⁻ (ω : Ω),
                    ENNReal.ofReal Ninit +
                      ∑' (h : ℕ), ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂μ ≤
                  ENNReal.ofReal
                    (Ninit +
                      3 * 36480 * 32768 *
                        ∑ i,
                          (s i / NewC12.gI F ε θ i ^ 2 + 1 / NewC12.gI F ε θ i) *
                              (1 + Real.log (NewC12.gI F ε θ i / NewC12.Gsep F ε θ)) *
                            (Real.log ((↑K : ℝ) / δ) + Real.log (1 / NewC12.Gsep F ε θ)))) ∧
            (0 < NewC12.Gam0 F θ →
              ε ≤ NewC12.Gam0 F θ →
                ∫⁻ (ω : Ω),
                    ENNReal.ofReal Ninit +
                      ∑' (h : ℕ), ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂μ ≤
                  ENNReal.ofReal
                    (Ninit +
                      3 * 36480 * 32768 *
                        ∑ i,
                          (s i / max (NewC12.Gam0 F θ) (NewC12.gapD θ i) ^ 2 + 1 / max (NewC12.Gam0 F θ) (NewC12.gapD θ i)) *
                              (1 + Real.log (max (NewC12.Gam0 F θ) (NewC12.gapD θ i) / NewC12.Gam0 F θ)) *
                            (Real.log ((↑K : ℝ) / δ) + Real.log (1 / NewC12.Gam0 F θ)))) :=
  @FinalGap.main_gap_exact Ω m0 K _ α μ θ s Yev Ycal ℱ 𝒞 _ F hK2 ε δ hε hε4 hδ hδ2 hθ hs hC hKc T hT Ninit hNi

/-- Companion to Theorem 2.6 `thm:main-gap-exact`: the four clauses on the product space of
independent Bernoulli observations with the canonical budgets, the only hypotheses being the
parameter ranges. Lean: `FinalGap.main_gap_exact_bernoulli` (`JointRootCert/FinalGap.lean`). -/
theorem thm_main_gap_exact_bernoulli
    {K : ℕ}
    [NeZero K]
    {α : Type u_1}
    (F : NewC12.Family K α)
    (hK2 : 2 ≤ K)
    {θ : Fin K → ℝ}
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hε4 : ε ≤ 1 / 4)
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      have Yev := CloseC12.evOf CloseC12.bernObs;
      have Ycal := CloseC12.calOf CloseC12.bernObs;
      have T := fun h => CloseC12.Tstd (NewC12.etaE K δ h);
      have s := fun i => θ i * (1 - θ i);
      ((CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ENNReal)
              {ω |
                ∃ h,
                  NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                    ∃ m ≤ h,
                      NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                        ∃ a,
                          NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                            ¬NewC12.Correct F ε θ a} ≤
            ENNReal.ofReal (δ / 15) ∧
          δ / 15 < δ) ∧
        (ε = 0 →
            (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ENNReal)
                {ω |
                  ∃ h,
                    NewC12.Entered F ε (CloseC12.loE Yev Ycal T ω) (CloseC12.hiE Yev Ycal T ω) h ∧
                      ∃ m ≤ h,
                        NewC12.NoRet F ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m ∧
                          ∃ a,
                            NewC12.Passes F ε (NewC12.dec ε (CloseC12.loE Yev Ycal T ω h) (CloseC12.hiE Yev Ycal T ω h) m) a ∧
                              ¬∃ y ∈ F.S a, θ y = NewC12.thetaStar θ} ≤
              ENNReal.ofReal (δ / 15)) ∧
          (0 < NewC12.Gsep F ε θ →
              (CloseC12.bernSpace θ : Set (CloseC12.Slot K → ℝ) → ENNReal)
                    (⋂ h, NewC12.EntSet F ε (CloseC12.loE Yev Ycal T) (CloseC12.hiE Yev Ycal T) h) =
                  0 ∧
                ∫⁻ (ω : CloseC12.Slot K → ℝ),
                    ENNReal.ofReal Ninit +
                      ∑' (h : ℕ),
                        ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂CloseC12.bernSpace θ ≤
                  ENNReal.ofReal
                    (Ninit +
                      3 * 36480 * 32768 *
                        ∑ i,
                          (s i / NewC12.gI F ε θ i ^ 2 + 1 / NewC12.gI F ε θ i) *
                              (1 + Real.log (NewC12.gI F ε θ i / NewC12.Gsep F ε θ)) *
                            (Real.log ((↑K : ℝ) / δ) + Real.log (1 / NewC12.Gsep F ε θ)))) ∧
            (0 < NewC12.Gam0 F θ →
              ε ≤ NewC12.Gam0 F θ →
                ∫⁻ (ω : CloseC12.Slot K → ℝ),
                    ENNReal.ofReal Ninit +
                      ∑' (h : ℕ),
                        ∑ i, ∑ m ∈ Finset.range (h + 1), CloseC12.NcallE F ε Yev Ycal T h i m ω ∂CloseC12.bernSpace θ ≤
                  ENNReal.ofReal
                    (Ninit +
                      3 * 36480 * 32768 *
                        ∑ i,
                          (s i / max (NewC12.Gam0 F θ) (NewC12.gapD θ i) ^ 2 + 1 / max (NewC12.Gam0 F θ) (NewC12.gapD θ i)) *
                              (1 + Real.log (max (NewC12.Gam0 F θ) (NewC12.gapD θ i) / NewC12.Gam0 F θ)) *
                            (Real.log ((↑K : ℝ) / δ) + Real.log (1 / NewC12.Gam0 F θ)))) :=
  @FinalGap.main_gap_exact_bernoulli K _ α F hK2 θ hθ ε δ hε hε4 hδ hδ2 Ninit hNi

/-- Companion to Theorem 2.6 `thm:main-gap-exact`: the sequentially executed policy on a
potential-outcome environment (responses in [0,1], conditional mean θ_i and conditional variance
at most s_i given the history, no independence): the executed queries and responses form a
sequential experiment and all clauses hold with the cost counted in sequential observations. Lean:
`SeqSched.main_gap_exact_sequential` (`JointRootCert/SeqSched.lean`). -/
theorem thm_main_gap_exact_sequential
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
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ (n : ℕ) (i : Fin K), Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ (n : ℕ) (i : Fin K) (ω : Ω), R n i ω ∈ Set.Icc 0 1)
    (hRmean : ∀ (n : ℕ) (i : Fin K), μ[R n i | (↑𝒢 : ℕ → MeasurableSpace Ω) n] =ᵐ[μ] fun x => θ i)
    (hRvar : ∀ (n : ℕ) (i : Fin K), μ[fun ω => (R n i ω - θ i) ^ 2 | (↑𝒢 : ℕ → MeasurableSpace Ω) n] ≤ᵐ[μ] fun x => s i)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      FinalGap.SeqExp μ θ 𝒢 (SeqSched.polI (SeqSched.need13 F ε T) θ R) (SeqSched.polY (SeqSched.need13 F ε T) θ R) ∧
        FinalGap.SeqVar μ θ s 𝒢 (SeqSched.polI (SeqSched.need13 F ε T) θ R) (SeqSched.polY (SeqSched.need13 F ε T) θ R) ∧
          SeqSched.SeqGapResult μ F ε δ θ s 𝒢 T Ninit (SeqSched.polI (SeqSched.need13 F ε T) θ R)
            (SeqSched.polY (SeqSched.need13 F ε T) θ R) :=
  @SeqSched.main_gap_exact_sequential Ω m0 K _ α μ θ s 𝒢 _ F hK2 ε δ hε hε4 hδ hδ2 hθ hs R hRm hRr hRmean hRvar T hT Ninit hNi

/-- Companion to Theorem 2.6 `thm:main-gap-exact`: the same clauses for any sequential experiment in
which the coordinate queried at each step is the one the policy asks for. Lean:
`SeqSched.main_gap_exact_driven` (`JointRootCert/SeqSched.lean`). -/
theorem thm_main_gap_exact_driven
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
      SeqSched.SeqGapResult μ F ε δ θ s 𝒢 T Ninit I Y :=
  @SeqSched.main_gap_exact_driven Ω m0 K _ α μ θ s 𝒢 _ F hK2 ε δ hε hε4 hδ hδ2 hθ hs I Y hE hV T hT Ninit hNi hdrv

/-- Companion to Theorem 2.6 `thm:main-gap-exact`: the same clauses when each terminal is an
independent stream of observations read in order. Lean:
`SeqSchedb.main_gap_exact_streams_sequential` (`JointRootCert/SeqSchedb.lean`). -/
theorem thm_main_gap_exact_streams_sequential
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
    (hK2 : 2 ≤ K)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hε4 : ε ≤ 1 / 4)
    (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2)
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hZ : ∀ (i : Fin K) (k : ℕ), Measurable (Z i k))
    (hZr : ∀ (i : Fin K) (k : ℕ) (ω : Ω), Z i k ω ∈ Set.Icc 0 1)
    (hInd : ProbabilityTheory.iIndepFun (fun q : Fin K × ℕ => Z q.1 q.2) μ)
    (hmean : ∀ (i : Fin K) (k : ℕ), ∫ (ω : Ω), Z i k ω ∂μ = θ i)
    (hvar : ∀ (i : Fin K) (k : ℕ), ∫ (ω : Ω), (Z i k ω - θ i) ^ 2 ∂μ ≤ s i)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) :
      SeqSched.SeqGapResult μ F ε δ θ s
        (SeqSchedb.natF (SeqSched.need13 F ε T) θ Z
          (SeqSchedb.measurable_strY (SeqSched.need13_req F ε (SeqSched.stops_of_tok hδ hT)) hZ))
        T Ninit (SeqSchedb.strI (SeqSched.need13 F ε T) θ Z) (SeqSchedb.strY (SeqSched.need13 F ε T) θ Z) :=
  @SeqSchedb.main_gap_exact_streams_sequential Ω m0 K _ α μ θ s Z _ F hK2 ε δ hε hε4 hδ hδ2 hθ hs hZ hZr hInd hmean hvar T hT Ninit hNi

/-- Companion to Theorem 2.6 `thm:main-gap-exact`: safety stated for the action actually returned by
the sequential run: it is ε-incorrect with probability at most δ/15, the ε = 0 clause, the run
outputs an action exactly when it halts, and the returned action passed the test at a reached
round. Lean: `SeqSched11.main_gap_exact_returned` (`JointRootCert/SeqSched11.lean`). -/
theorem thm_main_gap_exact_returned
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
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {I : ℕ → Ω → Fin K}
    {Y : ℕ → Ω → ℝ}
    (hE : FinalGap.SeqExp μ θ 𝒢 I Y)
    (hV : FinalGap.SeqVar μ θ s 𝒢 I Y)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h))
    (hdrv : ∀ (n : ℕ) (ω : Ω), I n ω = SeqSched.arm (SeqSched.need13 F ε T) (SeqSched.pad θ) (fun k => Y k ω) n) :
      ((μ : Set Ω → ENNReal) {ω | ∃ a, SeqSched11.polOut13 F ε T θ Y ω = some a ∧ ¬NewC12.Correct F ε θ a} ≤
            ENNReal.ofReal (δ / 15) ∧
          δ / 15 < δ) ∧
        (ε = 0 →
            (μ : Set Ω → ENNReal)
                {ω | ∃ a, SeqSched11.polOut13 F ε T θ Y ω = some a ∧ ¬∃ y ∈ F.S a, θ y = NewC12.thetaStar θ} ≤
              ENNReal.ofReal (δ / 15)) ∧
          (∀ (ω : Ω), (∃ a, SeqSched11.polOut13 F ε T θ Y ω = some a) ↔ SeqSched.polSteps (SeqSched.need13 F ε T) θ Y ω ≠ ⊤) ∧
            ∀ (ω : Ω) (a : α),
              SeqSched11.polOut13 F ε T θ Y ω = some a →
                ∃ h,
                  NewC12.Entered F ε
                      (CloseC12.loE (CloseC12.evOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y)))
                        (CloseC12.calOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y))) T ω)
                      (CloseC12.hiE (CloseC12.evOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y)))
                        (CloseC12.calOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y))) T ω)
                      h ∧
                    ∃ m ≤ h,
                      NewC12.NoRet F ε
                          (CloseC12.loE (CloseC12.evOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y)))
                            (CloseC12.calOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y))) T ω h)
                          (CloseC12.hiE (CloseC12.evOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y)))
                            (CloseC12.calOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y))) T ω h)
                          m ∧
                        NewC12.Passes F ε
                          (NewC12.dec ε
                            (CloseC12.loE (CloseC12.evOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y)))
                              (CloseC12.calOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y))) T ω h)
                            (CloseC12.hiE (CloseC12.evOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y)))
                              (CloseC12.calOf (FinalGap.seqTab θ Y (SeqSched.polTau (SeqSched.need13 F ε T) θ Y))) T ω h)
                            m)
                          a :=
  @SeqSched11.main_gap_exact_returned Ω m0 K _ α μ θ s 𝒢 _ F hK2 ε δ hε hε4 hδ hδ2 hθ hs I Y hE hV T hT hdrv

/-- Companion to Theorem 2.6 `thm:main-gap-exact`: safety of the returned action on the
potential-outcome environment. Lean: `SeqSched11.main_gap_exact_returned_sequential`
(`JointRootCert/SeqSched11.lean`). -/
theorem thm_main_gap_exact_returned_sequential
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
    (hθ : ∀ (i : Fin K), 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ (i : Fin K), 0 ≤ s i ∧ s i ≤ 1 / 4)
    {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ (n : ℕ) (i : Fin K), Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ (n : ℕ) (i : Fin K) (ω : Ω), R n i ω ∈ Set.Icc 0 1)
    (hRmean : ∀ (n : ℕ) (i : Fin K), μ[R n i | (↑𝒢 : ℕ → MeasurableSpace Ω) n] =ᵐ[μ] fun x => θ i)
    (hRvar : ∀ (n : ℕ) (i : Fin K), μ[fun ω => (R n i ω - θ i) ^ 2 | (↑𝒢 : ℕ → MeasurableSpace Ω) n] ≤ᵐ[μ] fun x => s i)
    {T : ℕ → ℕ → ℝ}
    (hT : ∀ (h : ℕ), CloseC12.TOK (NewC12.etaE K δ h) (T h)) :
      ((μ : Set Ω → ENNReal)
              {ω |
                ∃ a,
                  SeqSched11.polOut13 F ε T θ (SeqSched.polY (SeqSched.need13 F ε T) θ R) ω = some a ∧
                    ¬NewC12.Correct F ε θ a} ≤
            ENNReal.ofReal (δ / 15) ∧
          δ / 15 < δ) ∧
        (ε = 0 →
            (μ : Set Ω → ENNReal)
                {ω |
                  ∃ a,
                    SeqSched11.polOut13 F ε T θ (SeqSched.polY (SeqSched.need13 F ε T) θ R) ω = some a ∧
                      ¬∃ y ∈ F.S a, θ y = NewC12.thetaStar θ} ≤
              ENNReal.ofReal (δ / 15)) ∧
          ∀ (ω : Ω),
            (∃ a, SeqSched11.polOut13 F ε T θ (SeqSched.polY (SeqSched.need13 F ε T) θ R) ω = some a) ↔
              SeqSched.polSteps (SeqSched.need13 F ε T) θ (SeqSched.polY (SeqSched.need13 F ε T) θ R) ω ≠ ⊤ :=
  @SeqSched11.main_gap_exact_returned_sequential Ω m0 K _ α μ θ s 𝒢 _ F hK2 ε δ hε hε4 hδ hδ2 hθ hs R hRm hRr hRmean hRvar T hT

/-! ### `prop:main-frontier-soundness`: Proposition 2.7 (Sound frontier certification) -/

/-- **Proposition 2.7** `prop:main-frontier-soundness`: Sound frontier certification.

Manuscript: Under complete local expansion, canonical reachability, sound envelopes and coverage
of the true parameter, r_{μ*}(a) ≤ R_t^grow(a). For fixed statistical uncertainty, canonical
expansions with nested upper envelopes and preserved retained witnesses cannot increase this
bound. (Here R_t^grow(a) = [sup_{θ ∈ Θ_t} {max_{v ∈ O_t(a)} U_v(θ) − max_{y ∈ T_t(a)} L_y(θ)}]_+;
an empty outside boundary gives zero, otherwise an empty retained witness set gives +∞.)

Lean: `CloseGrow.main_frontier_sound` (`JointRootCert/CloseGrow.lean`). This restates
`thm:growing-cancellation` with the main-text convention for the certificate:
`CloseGrow.growRegretMain` takes values in `EReal`, is 0 when the outside boundary is empty and +∞
when it is nonempty and the action has no discovered terminal. `P : NewGrow.Prefix G` is a
revealed prefix of the implicit DAG `G` produced by complete local expansions; `Φ v`, `ξ v` are
the feature envelope and residual bound of a sink `v`; `hsound` is soundness of the envelopes;
`hθ` coverage; the true means are `ev θs (φ z) + δs z`. The soundness statement uses the
hypothesis `hroot` that every terminal is reachable from some root action, which the text does not
state. The companions are the monotonicity clause (one canonical expansion with nested envelopes;
retained witnesses are preserved by the expansion) and the exact relation to the appendix
convention, which gives +∞ instead of 0 in the corner with no discovered terminal and an empty
outside boundary. -/
theorem prop_main_frontier_soundness
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {E : Type u_3}
    {Θp : Type u_4}
    (P : NewGrow.Prefix G)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (ev : Θp → E → ℝ)
    (Θ : Set Θp)
    (φ : V → E)
    (Φ : V → Set E)
    (ξ : V → ℝ)
    (θs : Θp)
    (hθ : θs ∈ Θ)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = ev θs (φ z) + δs z)
    (hsound : ∀ (v : V), P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    (a : A)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty) :
      (↑(NewGrow.trueRegret G μ a hZ hS) : EReal) ≤ CloseGrow.growRegretMain P ev Θ φ Φ ξ a :=
  @CloseGrow.main_frontier_sound V A _ G E Θp P hroot ev Θ φ Φ ξ θs hθ δs μ hμ hsound a hZ hS

/-- Companion to Proposition 2.7 `prop:main-frontier-soundness`: a canonical expansion with nested
upper envelopes does not increase the main-text certificate. Lean: `CloseGrow.main_frontier_mono`
(`JointRootCert/CloseGrow.lean`). -/
theorem prop_main_frontier_soundness_mono
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {E : Type u_3}
    {Θp : Type u_4}
    (P : NewGrow.Prefix G)
    (ev : Θp → E → ℝ)
    (Θ : Set Θp)
    (φ : V → E)
    (Φ : V → Set E)
    (ξ : V → ℝ)
    {v : V}
    (hv : P.sink v)
    (hnt : v ∉ G.term)
    (hnest : ∀ (u : V), G.edge v u → u ∉ P.Vt → Φ u ⊆ Φ v ∧ ξ u ≤ ξ v)
    (a : A) :
      CloseGrow.growRegretMain (P.expand v hv hnt) ev Θ φ Φ ξ a ≤ CloseGrow.growRegretMain P ev Θ φ Φ ξ a :=
  @CloseGrow.main_frontier_mono V A _ G E Θp P ev Θ φ Φ ξ v hv hnt hnest a

/-- Companion to Proposition 2.7 `prop:main-frontier-soundness`: the main-text and appendix
certificates coincide except exactly when the action has no discovered terminal and the outside
boundary is empty. Lean: `CloseGrow.growRegretMain_eq_iff` (`JointRootCert/CloseGrow.lean`). -/
theorem prop_main_frontier_soundness_convention
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {E : Type u_3}
    {Θp : Type u_4}
    (P : NewGrow.Prefix G)
    (ev : Θp → E → ℝ)
    (Θ : Set Θp)
    (φ : V → E)
    (Φ : V → Set E)
    (ξ : V → ℝ)
    (a : A) :
      CloseGrow.growRegretMain P ev Θ φ Φ ξ a = NewGrow.growRegret P ev Θ φ Φ ξ a ↔ ¬(P.O a = ∅ ∧ P.Ta a = ∅) :=
  @CloseGrow.growRegretMain_eq_iff V A _ G E Θp P ev Θ φ Φ ξ a

/-! ### `thm:main-growing`: Theorem 2.8 (Exponential decision-outcome discovery separation) -/

open Classical in
/-- **Theorem 2.8** `thm:main-growing`: Exponential decision-outcome discovery separation.

Manuscript: For D ≥ 3, 0 < ε < .075 and 0 < δ < 1/4, there is a family of two-action implicit DAGs
sharing 2^D hidden leaves, with identical coarse envelopes and a possible planted superior leaf.
Under local expansion and Gaussian terminal measurement access, every uniformly (ε,δ)-correct
best-outcome policy needs Ω(2^D) expected expansions on the base instance. A root-certification
policy needs O(1) expansions and O(1 + σ² log(1/δ)) measurements at fixed private-terminal reward
gaps and noise variance σ².

Lean: `FinalGrow.main_growing_tree` (`JointRootCert/FinalGrow.lean`). This restates
`thm:discovery-lower-bound` (a) and (b) on one family: the graph `FinalGrow.treeGraph D` (two root
actions above a shared complete binary tree with `2^D` leaves, private terminals `zin`, `zout`),
the base instance `NewGrow.mu0` and the planted instances `NewGrow.muJ j`. Access is the oracle
`NewGrow.plantedOracle`: a hidden leaf can be measured only after its tree parent has been
expanded, and a measurement returns the mean plus i.i.d. N(0, v) noise, `v = σ²`. Hypotheses are
wider than in the text: `D > 0`, `0 ≤ ε < 0.075`, `0 < δ ≤ 4`. The conclusion is a conjunction:
each leaf has a unique parent; (a) for every policy `alg` that with probability at least 1 − δ
outputs a terminal within ε of the best mean on the base and on every planted instance (with the
output and expansion events measurable), on the base instance the expected number of leaves whose
parent has been expanded is at least `2^D (1 − δ) − δ`, and the expected number of distinct
expanded tree nodes is at least half of that; (b) the policy `CloseGrow.certAlg` only issues the
two root expansions, measurements of the two private terminals and a stop, stops at round `2n +
2`, `n = FinalGrow.plN σ² δ`, with `2n ≤ 4 + (6400/49) σ² log(4/δ)`; on every instance with
private means 0.80 and 0.10 it certifies the first action and that action is ε-optimal on the full
DAG, except with probability δ; and for arbitrary means the probability that it certifies an
action of regret above ε is at most δ. -/
theorem thm_main_growing
    {Ω : Type u_1}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    {D : ℕ}
    (hD : 0 < D)
    {R : Type u_2}
    (base : Ω →
  List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D))) →
    NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D)) → R)
    (meas : Ω → List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D))) → NewGrow.PTerm (2 ^ D) → ℝ → R)
    (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ)
    {v : NNReal}
    (hv : v ≠ 0)
    (hind : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ (i : ℕ), ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 v) P)
    (hval : ∀ (ω : Ω) (past : List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D)))) (z : NewGrow.PTerm (2 ^ D)) (m : ℝ),
  val (meas ω past z m) = m + ξ past.length ω)
    {ε : ℝ}
    {δ : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ε < 75e-3)
    (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) :
      (∀ (j : Fin (2 ^ D)),
          (FinalGrow.treeGraph D).edge (FinalGrow.treeParent hD j) (FinalGrow.tTerm (NewGrow.PTerm.leaf j)) ∧
            ∀ (u : FinalGrow.TreeV D),
              (FinalGrow.treeGraph D).edge u (FinalGrow.tTerm (NewGrow.PTerm.leaf j)) → u = FinalGrow.treeParent hD j) ∧
        (∀ (alg : Ω → List R → NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D))),
            (P : Set Ω → ENNReal)
                  {ω |
                    ¬∃ z,
                        ω ∈ NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0 (NewGrow.Query.stop z) ∧
                          (FinalGrow.treeGraph D).Zall.sup' (FinalGrow.tree_Zall D) (FinalGrow.treeMu NewGrow.mu0) - ε ≤
                            FinalGrow.treeMu NewGrow.mu0 (FinalGrow.tTerm z)} ≤
                ENNReal.ofReal δ →
              (∀ (j : Fin (2 ^ D)),
                  (P : Set Ω → ENNReal)
                      {ω |
                        ¬∃ z,
                            ω ∈ NewGrow.outEv (FinalGrow.treeParent hD) alg base meas (NewGrow.muJ j) (NewGrow.Query.stop z) ∧
                              (FinalGrow.treeGraph D).Zall.sup' (FinalGrow.tree_Zall D) (FinalGrow.treeMu (NewGrow.muJ j)) -
                                  ε ≤
                                FinalGrow.treeMu (NewGrow.muJ j) (FinalGrow.tTerm z)} ≤
                    ENNReal.ofReal δ) →
                (∀ (j : Fin (2 ^ D)),
                    MeasurableSet
                      (NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                        (NewGrow.Query.stop (NewGrow.PTerm.leaf j)))) →
                  (∀ (j : Fin (2 ^ D)),
                      MeasurableSet
                        (NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                          (NewGrow.Query.expand (FinalGrow.treeParent hD j)))) →
                    ((2 ^ D : ℕ) : ℝ) * (1 - δ) - δ ≤
                        ∑ j,
                          ((P : Set Ω → ENNReal)
                              (NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                                (NewGrow.Query.expand (FinalGrow.treeParent hD j)))).toReal ∧
                      ENNReal.ofReal (((2 ^ D : ℕ) : ℝ) * (1 - δ) - δ) ≤
                        2 *
                          ∫⁻ (ω : Ω),
                            (↑(Finset.image (FinalGrow.treeParent hD)
                                    {j |
                                      ω ∈
                                        NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                                          (NewGrow.Query.expand (FinalGrow.treeParent hD j))}).card :
                              ENNReal) ∂P) ∧
          (∀ (μ : NewGrow.PTerm (2 ^ D) → ℝ),
              μ NewGrow.PTerm.zin = 0.80 →
                μ NewGrow.PTerm.zout = 0.10 →
                  P.real
                      {ω |
                        ¬(NewGrow.Issued NewGrow.Query.isStop
                              (NewGrow.plantedOracle (FinalGrow.treeParent hD) (base ω) (meas ω) μ)
                              (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40) ε)
                              (NewGrow.Query.stop NewGrow.PTerm.zin) ∧
                            NewGrow.trueRegret (FinalGrow.treeGraph D) (FinalGrow.treeMu μ) true (FinalGrow.tree_Zall D)
                                (FinalGrow.tree_Sstar D) ≤
                              ε)} ≤
                    δ) ∧
            (∀ (μ : NewGrow.PTerm (2 ^ D) → ℝ),
                P.real
                    {ω |
                      NewGrow.Issued NewGrow.Query.isStop
                          (NewGrow.plantedOracle (FinalGrow.treeParent hD) (base ω) (meas ω) μ)
                          (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40) ε)
                          (NewGrow.Query.stop NewGrow.PTerm.zin) ∧
                        ε <
                          NewGrow.trueRegret (FinalGrow.treeGraph D) (FinalGrow.treeMu μ) true (FinalGrow.tree_Zall D)
                            (FinalGrow.tree_Sstar D)} ≤
                  δ) ∧
              (∀
                  (O :
                    List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D))) →
                      NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D)) → R)
                  (k : ℕ),
                  NewGrow.queryAt O
                      (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40) ε) k ∈
                    ({NewGrow.Query.expand (Sum.inl true), NewGrow.Query.expand (Sum.inl false),
                      NewGrow.Query.measure NewGrow.PTerm.zin, NewGrow.Query.measure NewGrow.PTerm.zout,
                      NewGrow.Query.stop NewGrow.PTerm.zin, NewGrow.Query.stop NewGrow.PTerm.zout} :
                      Set (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D))))) ∧
                (∀
                    (O :
                      List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D))) →
                        NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm (2 ^ D)) → R),
                    (NewGrow.queryAt O
                        (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40) ε)
                        (2 + 2 * FinalGrow.plN (↑v : ℝ) δ)).isStop) ∧
                  2 * (↑(FinalGrow.plN (↑v : ℝ) δ) : ℝ) ≤ 4 + 6400 / 49 * (↑v : ℝ) * Real.log (4 / δ) :=
  @FinalGrow.main_growing_tree Ω _ P _ D hD R base meas val ξ v hv hind hlaw hval ε δ hε0 hε hδ hδ4

/-! ### `prop:directed-containment`: Proposition A.5 (Directed containment) -/

/-- **Proposition A.5** `prop:directed-containment`: Directed containment.

Manuscript: Let P_a ⊆ P be nonempty compact convex attainable feature sets and C a nonempty
compact convex uncertainty set; h_A(u) = sup_{v ∈ A} vᵀu, C₀ = conv(C ∪ {0}), K_ε(C) = {u :
h_{C₀}(u) ≤ ε}. For ε ≥ 0, R_C(a) = max_{q ∈ P} min_{p ∈ P_a} h_{C₀}(q − p), and R_C(a) ≤ ε ⟺ P ⊆
P_a + K_ε(C). The sublevel set is closed and convex (a cone when ε = 0); the Minkowski sum is
closed. For polytopes only extreme global features need be checked.

Lean: `NewMain.directed_containment` (`JointRootCert/NewMain.lean`). `E` is a finite-dimensional
real inner product space; `NewMain.RC P Pa C` is the worst-case regret sup_{θ ∈ C} [h_P(θ) −
h_{P_a}(θ)], `NewMain.hsupp` the support function, `NewMain.hull0 C` is C₀ and `NewMain.Keps` is
K_ε. The statement is one conjunction: the value identity with the outer maximum attained
(`IsGreatest`) and the inner minima attained; the containment criterion; closedness, convexity and
the cone property of K_ε; closedness of the sum; and the reduction to the extreme points of `P`,
or to any set `F` with `P = conv F`. It holds for every real ε. The minimax exchange is proved by
Hahn-Banach separation rather than Sion's theorem. The companions are the separate clauses. -/
theorem prop_directed_containment
    {E : Type u_1}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {P : Set E}
    {Pa : Set E}
    {C : Set E}
    (hP : IsCompact P)
    (hPc : Convex ℝ P)
    (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa)
    (hPane : Pa.Nonempty)
    (hsub : Pa ⊆ P)
    (hC : IsCompact C)
    (hCc : Convex ℝ C)
    (hCne : C.Nonempty)
    (ε : ℝ) :
      IsGreatest ((fun q => sInf ((fun p => NewMain.hsupp (NewMain.hull0 C) (q - p)) '' Pa)) '' P) (NewMain.RC P Pa C) ∧
        (∀ (q : E),
            ∃ p ∈ Pa,
              IsLeast ((fun p => NewMain.hsupp (NewMain.hull0 C) (q - p)) '' Pa) (NewMain.hsupp (NewMain.hull0 C) (q - p))) ∧
          (NewMain.RC P Pa C ≤ ε ↔ P ⊆ Pa + NewMain.Keps C ε) ∧
            IsClosed (NewMain.Keps C ε) ∧
              Convex ℝ (NewMain.Keps C ε) ∧
                (ε = 0 → ∀ u ∈ NewMain.Keps C ε, ∀ (t : ℝ), 0 ≤ t → t • u ∈ NewMain.Keps C ε) ∧
                  IsClosed (Pa + NewMain.Keps C ε) ∧
                    (NewMain.RC P Pa C ≤ ε ↔ Set.extremePoints ℝ P ⊆ Pa + NewMain.Keps C ε) ∧
                      ∀ (F : Set E),
                        P = (convexHull ℝ : Set E → Set E) F → (NewMain.RC P Pa C ≤ ε ↔ F ⊆ Pa + NewMain.Keps C ε) :=
  @NewMain.directed_containment E _ _ _ P Pa C hP hPc hPa hPac hPane hsub hC hCc hCne ε

/-- Companion to Proposition A.5 `prop:directed-containment`: the value identity R_C(a) = max_{q ∈ P}
min_{p ∈ P_a} h_{C₀}(q − p), outer maximum attained. Lean: `NewMain.directed_containment_value`
(`JointRootCert/NewMain.lean`). -/
theorem prop_directed_containment_value
    {E : Type u_1}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {P : Set E}
    {Pa : Set E}
    {C : Set E}
    (hP : IsCompact P)
    (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa)
    (hPane : Pa.Nonempty)
    (hsub : Pa ⊆ P)
    (hC : IsCompact C)
    (hCc : Convex ℝ C)
    (hCne : C.Nonempty) :
      IsGreatest ((fun q => sInf ((fun p => NewMain.hsupp (NewMain.hull0 C) (q - p)) '' Pa)) '' P) (NewMain.RC P Pa C) :=
  @NewMain.directed_containment_value E _ _ _ P Pa C hP hPa hPac hPane hsub hC hCc hCne

/-- Companion to Proposition A.5 `prop:directed-containment`: the certificate form R_C(a) ≤ ε ⟺ P ⊆
P_a + K_ε(C). Lean: `NewMain.directed_containment_iff` (`JointRootCert/NewMain.lean`). -/
theorem prop_directed_containment_iff
    {E : Type u_1}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {P : Set E}
    {Pa : Set E}
    {C : Set E}
    (hP : IsCompact P)
    (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa)
    (hPane : Pa.Nonempty)
    (hsub : Pa ⊆ P)
    (hC : IsCompact C)
    (hCc : Convex ℝ C)
    (hCne : C.Nonempty)
    (ε : ℝ) :
      NewMain.RC P Pa C ≤ ε ↔ P ⊆ Pa + NewMain.Keps C ε :=
  @NewMain.directed_containment_iff E _ _ _ P Pa C hP hPa hPac hPane hsub hC hCc hCne ε

/-- Companion to Proposition A.5 `prop:directed-containment`: K_ε(C) is closed and convex, and a cone
when ε = 0. Lean: `NewMain.Keps_closed_convex` (`JointRootCert/NewMain.lean`). -/
theorem prop_directed_containment_sublevel
    {E : Type u_1}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {C : Set E}
    (hC : IsCompact C)
    (hCc : Convex ℝ C)
    (hCne : C.Nonempty)
    (ε : ℝ) :
      IsClosed (NewMain.Keps C ε) ∧
        Convex ℝ (NewMain.Keps C ε) ∧ (ε = 0 → ∀ u ∈ NewMain.Keps C ε, ∀ (t : ℝ), 0 ≤ t → t • u ∈ NewMain.Keps C ε) :=
  @NewMain.Keps_closed_convex E _ _ _ C hC hCc hCne ε

/-- Companion to Proposition A.5 `prop:directed-containment`: the Minkowski sum P_a + K_ε(C) is closed
and convex. Lean: `NewMain.sum_closed_convex` (`JointRootCert/NewMain.lean`). -/
theorem prop_directed_containment_sum
    {E : Type u_1}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Pa : Set E}
    {C : Set E}
    (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa)
    (hC : IsCompact C)
    (hCc : Convex ℝ C)
    (hCne : C.Nonempty)
    (ε : ℝ) :
      IsClosed (Pa + NewMain.Keps C ε) ∧ Convex ℝ (Pa + NewMain.Keps C ε) :=
  @NewMain.sum_closed_convex E _ _ _ Pa C hPa hPac hC hCc hCne ε

/-- Companion to Proposition A.5 `prop:directed-containment`: P ⊆ P_a + K_ε(C) iff the extreme points
of P lie in it, and iff F does when P = conv F. Lean: `NewMain.containment_extreme`
(`JointRootCert/NewMain.lean`). -/
theorem prop_directed_containment_extreme
    {E : Type u_1}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {P : Set E}
    {Pa : Set E}
    {C : Set E}
    (hP : IsCompact P)
    (hPc : Convex ℝ P)
    (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa)
    (hC : IsCompact C)
    (hCc : Convex ℝ C)
    (hCne : C.Nonempty)
    (ε : ℝ) :
      (P ⊆ Pa + NewMain.Keps C ε ↔ Set.extremePoints ℝ P ⊆ Pa + NewMain.Keps C ε) ∧
        ∀ (F : Set E), P = (convexHull ℝ : Set E → Set E) F → (P ⊆ Pa + NewMain.Keps C ε ↔ F ⊆ Pa + NewMain.Keps C ε) :=
  @NewMain.containment_extreme E _ _ _ P Pa C hP hPc hPa hPac hC hCc hCne ε

/-! ### `lem:ma-equivalence`: Lemma C.1 (Exact equivalence of ellipsoidal and standardized-margin certification) -/

/-- **Lemma C.1** `lem:ma-equivalence`: Exact equivalence of ellipsoidal and standardized-margin certification.

Manuscript: For every proper root support S(a) ⊊ Z, covariance Σ_t = L_t L_tᵀ ⪰ 0, radius β_t > 0,
and tolerance ε ≥ 0, the exact ellipsoidal regret bound satisfies R_t(a) ≤ ε ⟺ H_t(a) ≥ β_t, where
H_t(z, p) = (ε − g_{z,p}ᵀ m_t) / √(g_{z,p}ᵀ Σ_t g_{z,p}) (with the ±∞ convention for deterministic
contrasts) and H_t(a) = min_{z ∉ S(a)} max_{p ∈ Δ(S(a))} H_t(z, p).

Lean: `CloseMA.ma_equivalence_regret_singular` (`JointRootCert/CloseMA.lean`). Features are
vectors `ψ z : n → ℝ`, `L` is any real matrix (so Σ = L Lᵀ may be singular) and the left side says
that the regret of the support is at most ε at every point `m + L u`, `‖u‖₂ ≤ β`, of the
ellipsoid. `NewMA.actionMargin` is H_t(a) with values in `EReal` (`NewMA.stdMargin` is +∞ or −∞
for a zero-variance contrast according to the sign of its numerator). The support is nonempty, and
`β ≥ 0` is allowed. Companions: the dual form (every outside challenger has an inside mixture with
g ᵀm + β √(gᵀΣg) ≤ ε iff H_t(a) ≥ β, for any positive semidefinite Σ and any real β, ε) and the
regret form in the fixed-feature model Σ = V⁻¹. -/
theorem lem_ma_equivalence
    {n : Type u_1}
    {κ : Type u_2}
    [Fintype n]
    [DecidableEq n]
    [Fintype κ]
    [DecidableEq κ]
    {Z : Type u_3}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    (L : Matrix n κ ℝ)
    {S : Finset Z}
    (hS : S.Nonempty)
    {β : ℝ}
    {ε : ℝ}
    (hβ : 0 ≤ β)
    (hε : 0 ≤ ε)
    (ψ : Z → n → ℝ)
    (m : n → ℝ) :
      (∀ (u : κ → ℝ), u ⬝ᵥ u ≤ β ^ 2 → (regret S hS fun z => ψ z ⬝ᵥ (m + L.mulVec u)) ≤ ε) ↔
        (↑β : EReal) ≤ NewMA.actionMargin (L * L.transpose) ψ m ε S :=
  @CloseMA.ma_equivalence_regret_singular n κ _ _ _ _ Z _ _ _ L S hS β ε hβ hε ψ m

/-- Companion to Lemma C.1 `lem:ma-equivalence`: the dual form, for any positive semidefinite Σ: every
outside challenger has an inside mixture with dual objective at most ε iff H_t(a) ≥ β. Lean:
`NewMA.ma_equivalence` (`JointRootCert/NewMA.lean`). -/
theorem lem_ma_equivalence_margin
    {n : Type u_1}
    [Fintype n]
    {Z : Type u_2}
    {Sg : Matrix n n ℝ}
    (hpsd : ∀ (v : n → ℝ), 0 ≤ v ⬝ᵥ Sg.mulVec v)
    (ψ : Z → n → ℝ)
    (m : n → ℝ)
    (ε : ℝ)
    (β : ℝ)
    (S : Finset Z) :
      (∀ z ∉ S, ∃ p ∈ simplex ↥S, cdContrast ψ S z p ⬝ᵥ m + β * √(NewMA.cvar Sg (cdContrast ψ S z p)) ≤ ε) ↔
        (↑β : EReal) ≤ NewMA.actionMargin Sg ψ m ε S :=
  @NewMA.ma_equivalence n _ Z Sg hpsd ψ m ε β S

/-- Companion to Lemma C.1 `lem:ma-equivalence`: the regret form in the fixed-feature model with Σ_t =
V_t⁻¹. Lean: `NewMA.ma_equivalence_regret` (`JointRootCert/NewMA.lean`). -/
theorem lem_ma_equivalence_nonsingular
    {n : Type u_1}
    [Fintype n]
    {Z : Type u_2}
    [DecidableEq n]
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    {S : Finset Z}
    (hS : S.Nonempty)
    {β : ℝ}
    {ε : ℝ}
    (hβ : 0 < β)
    (hε : 0 ≤ ε)
    (ψ : Z → n → ℝ)
    (m : n → ℝ) :
      (∀ (θ : n → ℝ), (θ - m) ⬝ᵥ V.mulVec (θ - m) ≤ β ^ 2 → (regret S hS fun z => ψ z ⬝ᵥ θ) ≤ ε) ↔
        (↑β : EReal) ≤ NewMA.actionMargin V⁻¹ ψ m ε S :=
  @NewMA.ma_equivalence_regret n _ Z _ _ _ _ V lam hV hlam S hS β ε hβ hε ψ m

/-! ### `prop:ma-jensen-drag`: Proposition C.2 (Concave-min_z Jensen drag and witness-vs-challenger asymmetry) -/

/-- **Proposition C.2** `prop:ma-jensen-drag`: Concave-min_z Jensen drag and witness-vs-challenger asymmetry.

Manuscript: Consider the one-step Gaussian fantasy update with Ψ(h) = min(1, h/β_t), β_t > 0. (a)
Suppose two excluded challengers z₁, z₂ share the active minimum margin H_t(z₁, w) = H_t(z₂, w) =
h ∈ (0, β_t) under a fixed witness w, and query x has contrast correlation r = |g₁ᵀv_x|/s₁ ∈ (0,
1) with z₁ while g₂ᵀv_x = 0. Then E_ξ[Ψ(min{H_{t+1}(z₁, w), H_{t+1}(z₂, w)})] − Ψ(h) = −(r/(β_t
√(1 − r²))) (φ(u) − u Φ̄(u)) < 0 with u = h r/(1 + √(1 − r²)) > 0. As r ↓ 0 this expands to
−r/(β_t √(2π)) + h r²/(4β_t) + O(r³). By continuity, the expected gain remains strictly negative
for near-tied challengers with margin gap δ < (r/√(2π))(1 + O(r)). (b) If d_g = ε − gᵀm_t < 0, any
variance reduction q_{g,x} ≠ 0 lowers the deterministic baseline: d_g/√(s_g² − q_{g,x}²) <
d_g/s_g. Conversely, an inside query that perturbs a candidate witness enjoys a convex inner
maximization max_w H_{t+1}(z, w), producing strictly positive option value.

Lean: `NewMA.jensen_drag_tied` (`JointRootCert/NewMA.lean`). The fantasy update is
`NewMA.postMargin d s q ξ = (d − ξ q)/√(s² − q²)` with ξ ~ N(0,1) (`NewMA.stdN`); `NewMA.Psi` is
Ψ, `NewMA.phi` and `NewMA.PhiBar` the standard normal density and upper tail. The main theorem is
the exact identity of (a) and its strict negativity; it needs only `h < β` (not `h > 0`).
Companions for (a): the expansion with an explicit remainder, at most ((1 + h)²/β) r³ for 0 < r ≤
1/2; and the near-tied sentence with the O(r) term explicit, δ < (r/√(2π))(1 − C r), C = √(2π)(h/4
+ (1 + h)² r), a sufficient threshold. Companions for (b): the repulsion inequality; the
nonnegative Jensen gap of the inner maximum. Correction: strict positivity of the option value is
false as written (a single witness, or witnesses with equal slopes, give equality; the printed
proof gives only ≥ 0). It is proved that the option value is strictly positive exactly when two
pool witnesses have distinct slopes, in particular when the query perturbs one witness and leaves
another unperturbed. -/
theorem prop_ma_jensen_drag
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    {d₁ : ℝ}
    {s₁ : ℝ}
    {q₁ : ℝ}
    {d₂ : ℝ}
    {s₂ : ℝ}
    (hβ : 0 < β)
    (hhβ : h < β)
    (hr0 : 0 < r)
    (hr1 : r < 1)
    (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂)
    (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h)
    (hq₁ : |q₁| = r * s₁) :
      ∫ (ξ : ℝ), NewMA.Psi β (min (NewMA.postMargin d₁ s₁ q₁ ξ) (NewMA.postMargin d₂ s₂ 0 ξ)) ∂NewMA.stdN - NewMA.Psi β h =
          -(r / (β * √(1 - r ^ 2))) *
            (NewMA.phi (h * r / (1 + √(1 - r ^ 2))) -
              h * r / (1 + √(1 - r ^ 2)) * NewMA.PhiBar (h * r / (1 + √(1 - r ^ 2)))) ∧
        -(r / (β * √(1 - r ^ 2))) *
            (NewMA.phi (h * r / (1 + √(1 - r ^ 2))) -
              h * r / (1 + √(1 - r ^ 2)) * NewMA.PhiBar (h * r / (1 + √(1 - r ^ 2)))) <
          0 :=
  @NewMA.jensen_drag_tied β h r d₁ s₁ q₁ d₂ s₂ hβ hhβ hr0 hr1 hs₁ hs₂ hd₁ hd₂ hq₁

/-- Companion to Proposition C.2 `prop:ma-jensen-drag`: (a), the small-r expansion −r/(β√(2π)) + h
r²/(4β) with remainder at most ((1 + h)²/β) r³ for 0 < r ≤ 1/2. Lean:
`NewMA.jensen_drag_expansion` (`JointRootCert/NewMA.lean`). -/
theorem prop_ma_jensen_drag_expansion
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    (hβ : 0 < β)
    (hh : 0 ≤ h)
    (hr0 : 0 < r)
    (hr : r ≤ 1 / 2) :
      |-(r / (β * √(1 - r ^ 2))) *
              (NewMA.phi (h * r / (1 + √(1 - r ^ 2))) -
                h * r / (1 + √(1 - r ^ 2)) * NewMA.PhiBar (h * r / (1 + √(1 - r ^ 2)))) -
            (-r * (1 / √(2 * Real.pi)) / β + h * r ^ 2 / (4 * β))| ≤
        (1 + h) ^ 2 / β * r ^ 3 :=
  @NewMA.jensen_drag_expansion β h r hβ hh hr0 hr

/-- Companion to Proposition C.2 `prop:ma-jensen-drag`: (a), near-tied challengers: the expected gain
is still negative for a margin gap δ < (r/√(2π))(1 − C r) with the explicit constant C. Lean:
`CloseMA.jensen_drag_near_tied` (`JointRootCert/CloseMA.lean`). -/
theorem prop_ma_jensen_drag_near_tied
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    {δ : ℝ}
    {d₁ : ℝ}
    {s₁ : ℝ}
    {q₁ : ℝ}
    {d₂ : ℝ}
    {s₂ : ℝ}
    (hβ : 0 < β)
    (hh0 : 0 ≤ h)
    (hhβ : h < β)
    (hr0 : 0 < r)
    (hr : r ≤ 1 / 2)
    (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂)
    (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h + δ)
    (hq₁ : |q₁| = r * s₁)
    (hδ0 : 0 ≤ δ)
    (hδ : δ < r / √(2 * Real.pi) * (1 - √(2 * Real.pi) * (h / 4 + (1 + h) ^ 2 * r) * r)) :
      ∫ (ξ : ℝ), NewMA.Psi β (min (NewMA.postMargin d₁ s₁ q₁ ξ) (NewMA.postMargin d₂ s₂ 0 ξ)) ∂NewMA.stdN -
          NewMA.Psi β (min (d₁ / s₁) (d₂ / s₂)) <
        0 :=
  @CloseMA.jensen_drag_near_tied β h r δ d₁ s₁ q₁ d₂ s₂ hβ hh0 hhβ hr0 hr hs₁ hs₂ hd₁ hd₂ hq₁ hδ0 hδ

/-- Companion to Proposition C.2 `prop:ma-jensen-drag`: (b), negative-margin variance repulsion d/√(s²
− q²) < d/s. Lean: `NewMA.neg_margin_repulsion` (`JointRootCert/NewMA.lean`). -/
theorem prop_ma_jensen_drag_repulsion
    {d : ℝ}
    {s : ℝ}
    {q : ℝ}
    (hd : d < 0)
    (hs : 0 < s)
    (hq : q ≠ 0)
    (hqs : q ^ 2 < s ^ 2) :
      d / √(s ^ 2 - q ^ 2) < d / s :=
  @NewMA.neg_margin_repulsion d s q hd hs hq hqs

/-- Companion to Proposition C.2 `prop:ma-jensen-drag`: (b), the expectation of the inner maximum over
a finite witness pool is at least the maximum of the expectations. Lean:
`NewMA.option_value_nonneg` (`JointRootCert/NewMA.lean`). -/
theorem prop_ma_jensen_drag_option_nonneg
    {W : Type u_1}
    [Fintype W]
    [Nonempty W]
    (d : W → ℝ)
    (s : W → ℝ)
    (q : W → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun w => d w / √(s w ^ 2 - q w ^ 2)) ≤
        ∫ (ξ : ℝ), Finset.univ.sup' Finset.univ_nonempty fun w => NewMA.postMargin (d w) (s w) (q w) ξ ∂NewMA.stdN :=
  @NewMA.option_value_nonneg W _ _ d s q

/-- Companion to Proposition C.2 `prop:ma-jensen-drag`: (b), corrected: the option value is strictly
positive if and only if two pool witnesses have distinct slopes. Lean:
`CloseMA.option_value_pos_iff` (`JointRootCert/CloseMA.lean`). -/
theorem prop_ma_jensen_drag_option_pos_iff
    {W : Type u_1}
    [Fintype W]
    [Nonempty W]
    (d : W → ℝ)
    (s : W → ℝ)
    (q : W → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun w => d w / √(s w ^ 2 - q w ^ 2)) <
          ∫ (ξ : ℝ), Finset.univ.sup' Finset.univ_nonempty fun w => NewMA.postMargin (d w) (s w) (q w) ξ ∂NewMA.stdN ↔
        ∃ w₁ w₂, q w₁ / √(s w₁ ^ 2 - q w₁ ^ 2) ≠ q w₂ / √(s w₂ ^ 2 - q w₂ ^ 2) :=
  @CloseMA.option_value_pos_iff W _ _ d s q

/-- Companion to Proposition C.2 `prop:ma-jensen-drag`: (b), corrected: strict positivity when the
query perturbs one pool witness and leaves another unperturbed. Lean:
`CloseMA.option_value_pos_of_perturbed` (`JointRootCert/CloseMA.lean`). -/
theorem prop_ma_jensen_drag_option_pos
    {W : Type u_1}
    [Fintype W]
    [Nonempty W]
    (d : W → ℝ)
    (s : W → ℝ)
    (q : W → ℝ)
    (w₁ : W)
    (w₂ : W)
    (hq₁ : q w₁ ≠ 0)
    (hqs : q w₁ ^ 2 < s w₁ ^ 2)
    (hq₂ : q w₂ = 0) :
      (Finset.univ.sup' Finset.univ_nonempty fun w => d w / √(s w ^ 2 - q w ^ 2)) <
        ∫ (ξ : ℝ), Finset.univ.sup' Finset.univ_nonempty fun w => NewMA.postMargin (d w) (s w) (q w) ξ ∂NewMA.stdN :=
  @CloseMA.option_value_pos_of_perturbed W _ _ d s q w₁ w₂ hq₁ hqs hq₂

/-! ### `thm:ma-safe-termination`: Theorem C.3 (Finite-sample cost guarantee for MA-CD-Joint-Safe) -/

/-- **Theorem C.3** `thm:ma-safe-termination`: Finite-sample cost guarantee for MA-CD-Joint-Safe.

Manuscript: Under the assumptions of Theorem 2.2 (fixed-feature unit-noise model, positive
nondecreasing anytime-valid radius β_t, query dictionary containing all terminal features, and
costs 0 < c_min ≤ c_x ≤ c_max), let MA-CD-Joint-Safe execute the safeguarded CD-Joint step on
every step t ≡ 0 (mod q) (for any integer q ≥ 2) and any query on the remaining steps. On
simultaneous confidence coverage, MA-CD-Joint-Safe returns an ε-optimal root action and its
cumulative query cost satisfies Σ_{t=1}^{τ} c_{x_t} ≤ (1 + (q − 1) c_max/c_min) · 16 c_max (1 +
L_φ²/λ) β_{τ−1}²/ε² · log(det V_τ/λ^d). In particular, under unit costs and q = 2, the bound is at
most twice that of safeguarded CD-Joint.

Lean: `NewMA.ma_safe_termination` (`JointRootCert/NewMA.lean`). As for Theorem 2.2, a run is an
infinite sequence of queries, estimates and radii with the first certified time `cdStop`;
`NewMA.MASafeRun q …` says that every uncertified step `t ≡ 0 (mod q)` is a safeguarded CD-Joint
step and the other queries are arbitrary. The statement is pathwise: the stopping test passes at
`cdStop`, the cost bound holds, and every action passing the test at `cdStop` is ε-optimal for
every parameter in the confidence ellipsoid at that time. The liminf condition on the radius is
taken in `EReal`. It holds for every `q ≥ 1`. -/
theorem thm_ma_safe_termination
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    [DecidableEq X]
    {Z : Type u_3}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {A : Type u_4}
    [Nonempty n]
    {lam : ℝ}
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {cmin : ℝ}
    {Lsq : ℝ}
    {ε : ℝ}
    (hcost : ∀ (x : X), 0 < cost x ∧ cost x ≤ cmax)
    (hcmin : 0 < cmin)
    (hcminle : ∀ (x : X), cmin ≤ cost x)
    (hφ : ∀ (x : X), φ x ⬝ᵥ φ x ≤ Lsq)
    (hε : 0 < ε)
    (ι : Z → X)
    (supp : A → Finset Z)
    (hne : ∀ (a : A), (supp a).Nonempty)
    (x : ℕ → X)
    (m : ℕ → n → ℝ)
    (β : ℕ → ℝ)
    (hβpos : ∀ (t : ℕ), 0 < β t)
    (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t => (↑(β t ^ 2 * Real.log (↑t : ℝ) / (↑t : ℝ)) : EReal)) Filter.atTop = 0)
    (q : ℕ)
    (hq : 1 ≤ q)
    (hrun : NewMA.MASafeRun q lam φ cost ι supp ε x m β) :
      LiteralABC2.CDCertified lam φ ι supp ε x m β (LiteralABC2.cdStop lam φ ι supp ε x m β) ∧
        ∑ t ∈ Finset.range (LiteralABC2.cdStop lam φ ι supp ε x m β), cost (x t) ≤
            (1 + ((↑q : ℝ) - 1) * cmax / cmin) *
              (16 * cmax * (1 + Lsq / lam) * β (LiteralABC2.cdStop lam φ ι supp ε x m β - 1) ^ 2 / ε ^ 2 *
                Real.log ((design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).det / lam ^ Fintype.card n)) ∧
          ∀ (r : A) (θs : n → ℝ),
            cdDualCert (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
                (m (LiteralABC2.cdStop lam φ ι supp ε x m β)) (β (LiteralABC2.cdStop lam φ ι supp ε x m β)) ε (supp r) →
              (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ⬝ᵥ
                    (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).mulVec
                      (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ≤
                  β (LiteralABC2.cdStop lam φ ι supp ε x m β) ^ 2 →
                (regret (supp r) (hne r) fun z => φ (ι z) ⬝ᵥ θs) ≤ ε :=
  @NewMA.ma_safe_termination n _ _ X _ _ Z _ _ _ A _ lam hlam φ cost cmax cmin Lsq ε hcost hcmin hcminle hφ hε ι supp hne x m β hβpos hβmono hliminf q hq hrun

/-- Companion to Theorem C.3 `thm:ma-safe-termination`: with unit costs and q = 2 the number of
queries is at most twice the bound of Theorem 2.2. Lean: `NewMA.ma_safe_unit_cost`
(`JointRootCert/NewMA.lean`). -/
theorem thm_ma_safe_termination_unit_cost
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    [DecidableEq X]
    {Z : Type u_3}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {A : Type u_4}
    [Nonempty n]
    {lam : ℝ}
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    {Lsq : ℝ}
    {ε : ℝ}
    (hφ : ∀ (x : X), φ x ⬝ᵥ φ x ≤ Lsq)
    (hε : 0 < ε)
    (ι : Z → X)
    (supp : A → Finset Z)
    (hne : ∀ (a : A), (supp a).Nonempty)
    (x : ℕ → X)
    (m : ℕ → n → ℝ)
    (β : ℕ → ℝ)
    (hβpos : ∀ (t : ℕ), 0 < β t)
    (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t => (↑(β t ^ 2 * Real.log (↑t : ℝ) / (↑t : ℝ)) : EReal)) Filter.atTop = 0)
    (hrun : NewMA.MASafeRun 2 lam φ (fun x => 1) ι supp ε x m β) :
      (↑(LiteralABC2.cdStop lam φ ι supp ε x m β) : ℝ) ≤
        2 *
          (16 * 1 * (1 + Lsq / lam) * β (LiteralABC2.cdStop lam φ ι supp ε x m β - 1) ^ 2 / ε ^ 2 *
            Real.log ((design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).det / lam ^ Fintype.card n)) :=
  @NewMA.ma_safe_unit_cost n _ _ X _ _ Z _ _ _ A _ lam hlam φ Lsq ε hφ hε ι supp hne x m β hβpos hβmono hliminf hrun

/-! ### `thm:lma-properties`: Theorem C.4 (Zero concave drag, exact CD-Joint reduction, and non-stalling progress of LMA-CD-Joint) -/

/-- **Theorem C.4** `thm:lma-properties`: Zero concave drag, exact CD-Joint reduction, and non-stalling progress of LMA-CD-Joint.

Manuscript: Consider the one-step Gaussian fantasy update with non-degenerate contrasts s_{z,w} >
0 on the pool and β_t > 0. (a) On a single challenger with H_t(z₁, w) = h ∈ (0, β_t) and
correlation r ∈ (0, 1), E_ξ[Ψ(H_{t+1}(z₁, w))] − Ψ(h) = (h/β_t)(1/√(1 − r²) − 1) − (r/(β_t√(1 −
r²)))(φ(ũ) − ũ Φ̄(ũ)), ũ = (β_t√(1 − r²) − h)/r, whose second term approaches −r/(β_t√(2π)) as h ↑
β_t, driving the capped score strictly negative near the stopping boundary. On the tied-challenger
setting of Proposition C.2(a), α^LMA(x) = (h/(2c_x))(1/√(1 − r²) − 1) = h r²/(4c_x) + O(r⁴) > 0.
(b) With pool maximizers w_z^*, h_z = H_t(z, w_z^*) and correlations r_{z,x}, α^LMA(x) = (1/c_x)
Σ_z λ_t(z) h_z (1/√(1 − r_{z,x}²) − 1) + (1/c_x) Σ_z λ_t(z) E_ξ[max_w H_{t+1}(z, w) − H_{t+1}(z,
w_z^*)], the second sum being nonnegative; if h_z ≥ 0 on the active challengers every summand is
nonnegative, and α^LMA(x) > 0 whenever r_{z,x} > 0 for some active challenger with h_z > 0. (c)
With a single uncertified challenger, pool {p_t^*}, h_t > 0 and uniform costs, α^LMA(x) =
(h_t/c)((1 − r_x²)^{−1/2} − 1) with r_x² = (c/(g_tᵀΣ_t g_t)) α^CD(x), so the maximizers of α^LMA
and α^CD coincide (and α^LMA(x) = (h_t/(2 g_tᵀΣ_t g_t)) α^CD(x) + O(r_x⁴/c_x) under general
costs). With a_x = φ_xᵀΣ_tφ_x/(σ_x² + φ_xᵀΣ_tφ_x) and H̄_t = max |H_t(z, w)|, every query
satisfies α^LMA(x) ≤ (1/c_x)(H̄_t(1/√(1 − a_x) − 1) + √(2/π) √a_x/√(1 − a_x)). Hence whenever h_z
> 0 for all uncertified challengers and x^CD is a candidate, max_x α^LMA(x) ≥ α^LMA(x^CD) ≥
λ_t(z_t) h_{z_t} r²_{z_t,x^CD}/(2 c_max) > 0, forcing log(det V_{t+1}/det V_t) = −log(1 −
a_{x_{t+1}}) > 0.

Lean: `NewMA.lma_tied` (`JointRootCert/NewMA.lean`). `NewMA.lmaAcq c β d s q` is α^LMA for a query
of cost `c`, with numerators `d z w`, standard deviations `s z w` and projections `q z w` over
challengers `z` and pool witnesses `w`; `NewMA.lmaWeight` are the weights λ_t. The main theorem is
the tied-challenger identity of (a) with its positivity and the two-sided bound h r²/(4c) ≤ α^LMA
≤ h r²/(4c) + (h/c) r⁴ for r² ≤ 3/4. Companions cover the other clauses; the O(·) terms are
explicit. Two corrections. (i) The remark in (a) that the second term of the cap-drag identity
approaches −r/(β√(2π)) as h ↑ β is true only to leading order in r; what is proved is the
conclusion, that the expected change is negative for every h in an explicit interval ending at β.
(ii) The final chain of (c) is false without a further hypothesis: its "> 0" needs a nonzero
projection of the pool maximiser's contrast of the active challenger on x^CD, whereas the CD
maximiser guarantees one only on the safeguarded contrast, and the two can differ. The chain is
proved with that hypothesis (`hproj`), and with the hypothesis derived in the case the printed
argument covers (one uncertified challenger, pool {p_t^*}, no safeguard override). The model for
the last clause is the fixed-feature unit-noise model, Σ_t = V_t⁻¹. -/
theorem thm_lma_properties
    {c : ℝ}
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    (hc : 0 < c)
    (hh0 : 0 < h)
    (hhβ : h < β)
    (hr0 : 0 < r)
    (hr1 : r < 1)
    (d : Fin 2 → Unit → ℝ)
    (s : Fin 2 → Unit → ℝ)
    (q : Fin 2 → Unit → ℝ)
    (hs : ∀ (z : Fin 2) (w : Unit), 0 < s z w)
    (hd : ∀ (z : Fin 2), d z () / s z () = h)
    (hq0 : |q 0 ()| = r * s 0 ())
    (hq1 : q 1 () = 0) :
      NewMA.lmaAcq c β d s q = h / (2 * c) * (1 / √(1 - r ^ 2) - 1) ∧
        0 < h / (2 * c) * (1 / √(1 - r ^ 2) - 1) ∧
          h * r ^ 2 / (4 * c) ≤ h / (2 * c) * (1 / √(1 - r ^ 2) - 1) ∧
            (r ^ 2 ≤ 3 / 4 → h / (2 * c) * (1 / √(1 - r ^ 2) - 1) ≤ h * r ^ 2 / (4 * c) + h / c * r ^ 4) :=
  @NewMA.lma_tied c β h r hc hh0 hhβ hr0 hr1 d s q hs hd hq0 hq1

/-- Companion to Theorem C.4 `thm:lma-properties`: (a), the exact cap-drag identity for Ψ on a single
challenger. Lean: `NewMA.cap_drag_single` (`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_cap_drag
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    {d : ℝ}
    {s : ℝ}
    {q : ℝ}
    (hβ : 0 < β)
    (hhβ : h ≤ β)
    (hr0 : 0 < r)
    (hr1 : r < 1)
    (hs : 0 < s)
    (hd : d / s = h)
    (hq : |q| = r * s) :
      ∫ (ξ : ℝ), NewMA.Psi β (NewMA.postMargin d s q ξ) ∂NewMA.stdN - NewMA.Psi β h =
        h / β * (1 / √(1 - r ^ 2) - 1) -
          r / (β * √(1 - r ^ 2)) *
            (NewMA.phi ((β * √(1 - r ^ 2) - h) / r) - (β * √(1 - r ^ 2) - h) / r * NewMA.PhiBar ((β * √(1 - r ^ 2) - h) / r)) :=
  @NewMA.cap_drag_single β h r d s q hβ hhβ hr0 hr1 hs hd hq

/-- Companion to Theorem C.4 `thm:lma-properties`: (a), corrected remark: the expected change of the
capped utility is negative for every margin h with β − r(φ(v) − vΦ̄(v)) < h ≤ β, v = β r/(1 + √(1
− r²)). Lean: `NewMA.cap_drag_negative` (`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_cap_drag_negative
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    {d : ℝ}
    {s : ℝ}
    {q : ℝ}
    (hβ : 0 < β)
    (hhβ : h ≤ β)
    (hr0 : 0 < r)
    (hr1 : r < 1)
    (hs : 0 < s)
    (hd : d / s = h)
    (hq : |q| = r * s)
    (hnear : β -
    r *
      (NewMA.phi (β * r / (1 + √(1 - r ^ 2))) -
        β * r / (1 + √(1 - r ^ 2)) * NewMA.PhiBar (β * r / (1 + √(1 - r ^ 2)))) <
  h) :
      ∫ (ξ : ℝ), NewMA.Psi β (NewMA.postMargin d s q ξ) ∂NewMA.stdN - NewMA.Psi β h < 0 :=
  @NewMA.cap_drag_negative β h r d s q hβ hhβ hr0 hr1 hs hd hq hnear

/-- Companion to Theorem C.4 `thm:lma-properties`: (b), the variance-reduction plus witness-discovery
decomposition, each option-value term being nonnegative. Lean: `NewMA.lma_decomposition`
(`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_decomposition
    {B : Type u_1}
    {W : Type u_2}
    [Fintype B]
    [Fintype W]
    [Nonempty W]
    (c : ℝ)
    (β : ℝ)
    (d : B → W → ℝ)
    (s : B → W → ℝ)
    (q : B → W → ℝ)
    (hs : ∀ (z : B) (w : W), 0 < s z w)
    (wstar : B → W)
    (hstar : ∀ (z : B) (w : W), d z w / s z w ≤ d z (wstar z) / s z (wstar z)) :
      NewMA.lmaAcq c β d s q =
          1 / c *
              ∑ z,
                NewMA.lmaWeight β (NewMA.poolMargin d s) z *
                  (d z (wstar z) / s z (wstar z) * (1 / √(1 - (|q z (wstar z)| / s z (wstar z)) ^ 2) - 1)) +
            1 / c *
              ∑ z,
                NewMA.lmaWeight β (NewMA.poolMargin d s) z *
                  ∫ (ξ : ℝ),
                    (Finset.univ.sup' Finset.univ_nonempty fun w => NewMA.postMargin (d z w) (s z w) (q z w) ξ) -
                      NewMA.postMargin (d z (wstar z)) (s z (wstar z)) (q z (wstar z)) ξ ∂NewMA.stdN ∧
        ∀ (z : B),
          0 ≤
            ∫ (ξ : ℝ),
              (Finset.univ.sup' Finset.univ_nonempty fun w => NewMA.postMargin (d z w) (s z w) (q z w) ξ) -
                NewMA.postMargin (d z (wstar z)) (s z (wstar z)) (q z (wstar z)) ξ ∂NewMA.stdN :=
  @NewMA.lma_decomposition B W _ _ _ c β d s q hs wstar hstar

/-- Companion to Theorem C.4 `thm:lma-properties`: (b), α^LMA(x) > 0 when h_z ≥ 0 on the active
challengers and one of them has h_z > 0 and r_{z,x} > 0. Lean: `NewMA.lma_pos`
(`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_pos
    {B : Type u_1}
    {W : Type u_2}
    [Fintype B]
    [Fintype W]
    [Nonempty W]
    {c : ℝ}
    {β : ℝ}
    (hc : 0 < c)
    (d : B → W → ℝ)
    (s : B → W → ℝ)
    (q : B → W → ℝ)
    (hs : ∀ (z : B) (w : W), 0 < s z w)
    (wstar : B → W)
    (hstar : ∀ (z : B) (w : W), d z w / s z w ≤ d z (wstar z) / s z (wstar z))
    (hq : ∀ (z : B), q z (wstar z) ^ 2 < s z (wstar z) ^ 2)
    (hact : ∀ (z : B), 0 < NewMA.lmaWeight β (NewMA.poolMargin d s) z → 0 ≤ d z (wstar z) / s z (wstar z))
    (z₀ : B)
    (hw : 0 < NewMA.lmaWeight β (NewMA.poolMargin d s) z₀)
    (hh : 0 < d z₀ (wstar z₀) / s z₀ (wstar z₀))
    (hr : q z₀ (wstar z₀) ≠ 0) :
      0 < NewMA.lmaAcq c β d s q :=
  @NewMA.lma_pos B W _ _ _ c β hc d s q hs wstar hstar hq hact z₀ hw hh hr

/-- Companion to Theorem C.4 `thm:lma-properties`: (c), single challenger and pool {p_t^*}: the
formula for α^LMA in terms of α^CD, equality of the orderings under equal costs, and the two-sided
comparison under general costs. Lean: `NewMA.lma_cd_reduction` (`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_cd_reduction
    {X : Type u_1}
    {β : ℝ}
    {d : ℝ}
    {s : ℝ}
    (hs : 0 < s)
    (hh0 : 0 < d / s)
    (hhβ : d / s < β)
    (c : X → ℝ)
    (G : X → ℝ)
    (D : X → ℝ)
    (hc : ∀ (x : X), 0 < c x)
    (hD : ∀ (x : X), 0 < D x)
    (hq : ∀ (x : X), (G x / √(D x)) ^ 2 < s ^ 2) :
      (∀ (x : X), (|G x / √(D x)| / s) ^ 2 = c x / s ^ 2 * (G x ^ 2 / (c x * D x))) ∧
        (∀ (x : X),
            (NewMA.lmaAcq (c x) β (fun (x x_1 : Unit) => d) (fun x x_1 => s) fun x_1 x_2 => G x / √(D x)) =
              d / s / c x * (1 / √(1 - c x / s ^ 2 * (G x ^ 2 / (c x * D x))) - 1)) ∧
          (∀ (x x' : X),
              c x = c x' →
                (((NewMA.lmaAcq (c x) β (fun (x x_1 : Unit) => d) (fun x x_1 => s) fun x_1 x_2 => G x / √(D x)) ≤
                    NewMA.lmaAcq (c x') β (fun (x x_1 : Unit) => d) (fun x x_1 => s) fun x x_1 => G x' / √(D x')) ↔
                  G x ^ 2 / (c x * D x) ≤ G x' ^ 2 / (c x' * D x'))) ∧
            ∀ (x : X),
              (d / s / (2 * s ^ 2) * (G x ^ 2 / (c x * D x)) ≤
                  NewMA.lmaAcq (c x) β (fun (x x_1 : Unit) => d) (fun x x_1 => s) fun x_1 x_2 => G x / √(D x)) ∧
                (c x / s ^ 2 * (G x ^ 2 / (c x * D x)) ≤ 3 / 4 →
                  (NewMA.lmaAcq (c x) β (fun (x x_1 : Unit) => d) (fun x x_1 => s) fun x_1 x_2 => G x / √(D x)) ≤
                    d / s / (2 * s ^ 2) * (G x ^ 2 / (c x * D x)) +
                      2 * (d / s / c x) * (c x / s ^ 2 * (G x ^ 2 / (c x * D x))) ^ 2) :=
  @NewMA.lma_cd_reduction X β d s hs hh0 hhβ c G D hc hD hq

/-- Companion to Theorem C.4 `thm:lma-properties`: (c), the non-stalling upper bound on α^LMA(x) in
terms of a_x and H̄_t. Lean: `NewMA.lma_nonstall` (`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_nonstall
    {B : Type u_1}
    {W : Type u_2}
    [Fintype B]
    [Fintype W]
    [Nonempty W]
    {c : ℝ}
    {β : ℝ}
    {a : ℝ}
    {Hbar : ℝ}
    (hc : 0 < c)
    (ha0 : 0 ≤ a)
    (ha1 : a < 1)
    (hHbar : 0 ≤ Hbar)
    (d : B → W → ℝ)
    (s : B → W → ℝ)
    (q : B → W → ℝ)
    (hs : ∀ (z : B) (w : W), 0 < s z w)
    (hq : ∀ (z : B) (w : W), q z w ^ 2 ≤ a * s z w ^ 2)
    (hH : ∀ (z : B) (w : W), |d z w / s z w| ≤ Hbar) :
      NewMA.lmaAcq c β d s q ≤ 1 / c * (Hbar * (1 / √(1 - a) - 1) + √(2 / Real.pi) * (√a / √(1 - a))) :=
  @NewMA.lma_nonstall B W _ _ _ c β a Hbar hc ha0 ha1 hHbar d s q hs hq hH

/-- Companion to Theorem C.4 `thm:lma-properties`: (c), log(det V_{t+1}/det V_t) = −log(1 − a_x),
positive when a_x > 0. Lean: `NewMA.logdet_gain` (`JointRootCert/NewMA.lean`). -/
theorem thm_lma_properties_logdet_gain
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (φ : n → ℝ) :
      Real.log ((V + Matrix.vecMulVec φ φ).det / V.det) = -Real.log (1 - qinv V φ / (1 + qinv V φ)) ∧
        (0 < qinv V φ / (1 + qinv V φ) → 0 < Real.log ((V + Matrix.vecMulVec φ φ).det / V.det)) :=
  @NewMA.logdet_gain n _ _ V lam hV hlam φ

/-- Companion to Theorem C.4 `thm:lma-properties`: (c), corrected final chain: with the
nonzero-projection hypothesis, α^LMA(xsel) ≥ α^LMA(x^CD) ≥ λ(z₀) h_{z₀} r²/(2 c_max) > 0 and the
selected query has positive information gain. Lean: `CloseMA.lma_final_chain`
(`JointRootCert/CloseMA.lean`). -/
theorem thm_lma_properties_final_chain
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    {B : Type u_3}
    {W : Type u_4}
    [Fintype B]
    [Fintype W]
    [Nonempty W]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {β : ℝ}
    (hcost : ∀ (x : X), 0 < cost x ∧ cost x ≤ cmax)
    (g : B → W → n → ℝ)
    (d : B → W → ℝ)
    (hg : ∀ (z : B) (w : W), 0 < qinv V (g z w))
    (wstar : B → W)
    (hstar : ∀ (z : B) (w : W), d z w / CloseMA.poolSd V g z w ≤ d z (wstar z) / CloseMA.poolSd V g z (wstar z))
    (hact : ∀ (z : B),
  0 < NewMA.lmaWeight β (NewMA.poolMargin d (CloseMA.poolSd V g)) z → 0 ≤ d z (wstar z) / CloseMA.poolSd V g z (wstar z))
    (C : Finset X)
    (xcd : X)
    (xsel : X)
    (hxcd : xcd ∈ C)
    (hmax : ∀ x ∈ C,
  NewMA.lmaAcq (cost x) β d (CloseMA.poolSd V g) (CloseMA.poolProj V g (φ x)) ≤
    NewMA.lmaAcq (cost xsel) β d (CloseMA.poolSd V g) (CloseMA.poolProj V g (φ xsel)))
    (z₀ : B)
    (hw : 0 < NewMA.lmaWeight β (NewMA.poolMargin d (CloseMA.poolSd V g)) z₀)
    (hh : 0 < d z₀ (wstar z₀) / CloseMA.poolSd V g z₀ (wstar z₀))
    (hproj : g z₀ (wstar z₀) ⬝ᵥ V⁻¹.mulVec (φ xcd) ≠ 0) :
      NewMA.lmaAcq (cost xcd) β d (CloseMA.poolSd V g) (CloseMA.poolProj V g (φ xcd)) ≤
          NewMA.lmaAcq (cost xsel) β d (CloseMA.poolSd V g) (CloseMA.poolProj V g (φ xsel)) ∧
        NewMA.lmaWeight β (NewMA.poolMargin d (CloseMA.poolSd V g)) z₀ *
                  (d z₀ (wstar z₀) / CloseMA.poolSd V g z₀ (wstar z₀)) /
                (2 * cmax) *
              (|CloseMA.poolProj V g (φ xcd) z₀ (wstar z₀)| / CloseMA.poolSd V g z₀ (wstar z₀)) ^ 2 ≤
            NewMA.lmaAcq (cost xcd) β d (CloseMA.poolSd V g) (CloseMA.poolProj V g (φ xcd)) ∧
          0 <
              NewMA.lmaWeight β (NewMA.poolMargin d (CloseMA.poolSd V g)) z₀ *
                    (d z₀ (wstar z₀) / CloseMA.poolSd V g z₀ (wstar z₀)) /
                  (2 * cmax) *
                (|CloseMA.poolProj V g (φ xcd) z₀ (wstar z₀)| / CloseMA.poolSd V g z₀ (wstar z₀)) ^ 2 ∧
            Real.log ((V + Matrix.vecMulVec (φ xsel) (φ xsel)).det / V.det) =
                -Real.log (1 - qinv V (φ xsel) / (1 + qinv V (φ xsel))) ∧
              0 < Real.log ((V + Matrix.vecMulVec (φ xsel) (φ xsel)).det / V.det) :=
  @CloseMA.lma_final_chain n _ _ X B W _ _ _ V lam hV hlam φ cost cmax β hcost g d hg wstar hstar hact C xcd xsel hxcd hmax z₀ hw hh hproj

/-- Companion to Theorem C.4 `thm:lma-properties`: (c), the final chain with the projection hypothesis
derived, for one uncertified challenger with pool {p_t^*} and no safeguard override. Lean:
`CloseMA.lma_final_chain_single` (`JointRootCert/CloseMA.lean`). -/
theorem thm_lma_properties_final_chain_single
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {β : ℝ}
    (hcost : ∀ (x : X), 0 < cost x ∧ cost x ≤ cmax)
    (g : n → ℝ)
    (a : X → ℝ)
    (hga : g = ∑ x : X, a x • φ x)
    (hQ : 0 < qinv V g)
    (d : ℝ)
    (hh0 : 0 < d / √(qinv V g))
    (hhβ : d / √(qinv V g) < β)
    (C : Finset X)
    (xcd : X)
    (xsel : X)
    (hxcd : xcd ∈ C)
    (hcd : ∀ (x : X), cdScore V φ cost g x ≤ cdScore V φ cost g xcd)
    (hmax : ∀ x ∈ C,
  NewMA.lmaAcq (cost x) β (fun (x x_1 : Unit) => d) (CloseMA.poolSd V fun x x_1 => g)
      (CloseMA.poolProj V (fun x x_1 => g) (φ x)) ≤
    NewMA.lmaAcq (cost xsel) β (fun (x x_1 : Unit) => d) (CloseMA.poolSd V fun x x_1 => g)
      (CloseMA.poolProj V (fun x x_1 => g) (φ xsel))) :
      0 <
          NewMA.lmaAcq (cost xcd) β (fun (x x_1 : Unit) => d) (CloseMA.poolSd V fun x x_1 => g)
            (CloseMA.poolProj V (fun x x_1 => g) (φ xcd)) ∧
        NewMA.lmaAcq (cost xcd) β (fun (x x_1 : Unit) => d) (CloseMA.poolSd V fun x x_1 => g)
              (CloseMA.poolProj V (fun x x_1 => g) (φ xcd)) ≤
            NewMA.lmaAcq (cost xsel) β (fun (x x_1 : Unit) => d) (CloseMA.poolSd V fun x x_1 => g)
              (CloseMA.poolProj V (fun x x_1 => g) (φ xsel)) ∧
          Real.log ((V + Matrix.vecMulVec (φ xsel) (φ xsel)).det / V.det) =
              -Real.log (1 - qinv V (φ xsel) / (1 + qinv V (φ xsel))) ∧
            0 < Real.log ((V + Matrix.vecMulVec (φ xsel) (φ xsel)).det / V.det) :=
  @CloseMA.lma_final_chain_single n _ _ X _ V lam hV hlam φ cost cmax β hcost g a hga hQ d hh0 hhβ C xcd xsel hxcd hcd hmax

/-- Companion to Theorem C.4 `thm:lma-properties`: the CD maximiser of a contrast in the dictionary
span with positive width has a nonzero projection on that contrast. Lean:
`CloseMA.cd_maximiser_proj_ne_zero` (`JointRootCert/CloseMA.lean`). -/
theorem thm_lma_properties_proj_ne_zero
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    (hcost : ∀ (x : X), 0 < cost x)
    (g : n → ℝ)
    (a : X → ℝ)
    (hga : g = ∑ x, a x • φ x)
    (hQ : 0 < qinv V g)
    (xcd : X)
    (hcd : ∀ (x : X), cdScore V φ cost g x ≤ cdScore V φ cost g xcd) :
      g ⬝ᵥ V⁻¹.mulVec (φ xcd) ≠ 0 :=
  @CloseMA.cd_maximiser_proj_ne_zero n _ _ X _ V lam hV hlam φ cost hcost g a hga hQ xcd hcd

/-! ### `thm:adaptive-smooth-cd`: Theorem C.5 (Smooth log-sum-exp curvature and exact 1/γ progress-gate termination) -/

/-- **Theorem C.5** `thm:adaptive-smooth-cd`: Smooth log-sum-exp curvature and exact 1/γ progress-gate termination.

Manuscript: (a) For every κ > 0, min_z h_z ≤ H_t^{(κ)}(a) ≤ min_z h_z + κ log|B_a|, and H_t^{(κ)}
is C^∞ in h with softmax gradient π^{(κ)}(z) = e^{−h_z/κ}/Σ_{z'} e^{−h_{z'}/κ}. On the
tied-challenger configuration of Proposition C.2(a) the first-order −O(r) kink vanishes and
E_ξ[H_{t+1}^{(κ)}(x, ξ) − H_t^{(κ)}] = (1/4)(h − 1/(2κ)) r² + O(r⁴), which is strictly positive as
r ↓ 0 whenever κ > 1/(2h) (recovering LMA-CD-Joint's +(1/4) h r² as κ → ∞). (b) Under the
assumptions of Theorem 2.2, let any safeguarded policy select x_{t+1} either from the hard gate
𝒳_t^γ or via the accumulated-progress credit gate B_{t+1} = min(B_max, B_t +
c_{x_{t+1}}(ρ_t(x_{t+1}) − γ)) for any γ ∈ (0, 1]. On simultaneous confidence coverage, the
returned action is ε-optimal and Σ_{t=0}^{τ−1} c_{x_{t+1}} ≤ B₀/γ + 16 c_max (1 + L_φ²/λ)
β_{τ−1}²/(γ ε²) · log(det V_τ/λ^d). In particular, with B₀ = 0 (or under the hard gate) the bound
is at most 1/γ times that of safeguarded CD-Joint.

Lean: `NewMA.credit_gate_termination` (`JointRootCert/NewMA.lean`). The main theorem is (b) for
the credit gate. As for Theorem 2.2, a run is an infinite sequence with first certified time
`cdStop`; `NewMA.CreditGateRun γ Bmax Bc …` says that at every uncertified time the query is
admissible for the gate relative to the safeguarded contrast (B_t + c_x(ρ_t(x) − γ) ≥ 0) and the
credit `Bc` follows the recursion, with `Bc 0 = B₀ ≥ 0` and `Bmax ≥ 0`; the conclusion is pathwise
(the test passes at `cdStop`, the cost bound, ε-optimality of every action passing the test for
every parameter of the confidence ellipsoid). It holds for every `γ > 0`. Companions for (b): the
hard gate, and the form with the retention inequality as the hypothesis. Companions for (a):
`NewMA.lseMargin κ h = −κ log((1/|B|) Σ_z e^{−h_z/κ})` is the smooth margin; the bracket; the
derivative in every direction (softmax weights `NewMA.softmaxWeight`); smoothness of every order;
the expansion with an explicit remainder, at most (h + (h² + 2)/(8κ) + (h⁴ + 7)/(8κ³)) r⁴ for 0 <
r ≤ 1/2 and h ≥ 0; positivity for small r when κ > 1/(2h); and the κ → ∞ limit, which for each
fixed r is (h/2)(1/√(1 − r²) − 1), the LMA-CD-Joint value. -/
theorem thm_adaptive_smooth_cd
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    [DecidableEq X]
    {Z : Type u_3}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {A : Type u_4}
    [Nonempty n]
    {lam : ℝ}
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {Lsq : ℝ}
    {ε : ℝ}
    {γ : ℝ}
    {Bmax : ℝ}
    (hcost : ∀ (x : X), 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ (x : X), φ x ⬝ᵥ φ x ≤ Lsq)
    (hε : 0 < ε)
    (hγ : 0 < γ)
    (hBmax : 0 ≤ Bmax)
    (ι : Z → X)
    (supp : A → Finset Z)
    (hne : ∀ (a : A), (supp a).Nonempty)
    (x : ℕ → X)
    (m : ℕ → n → ℝ)
    (β : ℕ → ℝ)
    (hβpos : ∀ (t : ℕ), 0 < β t)
    (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t => (↑(β t ^ 2 * Real.log (↑t : ℝ) / (↑t : ℝ)) : EReal)) Filter.atTop = 0)
    (Bc : ℕ → ℝ)
    (hB0 : 0 ≤ Bc 0)
    (hrun : NewMA.CreditGateRun γ Bmax Bc lam φ cost ι supp ε x m β) :
      LiteralABC2.CDCertified lam φ ι supp ε x m β (LiteralABC2.cdStop lam φ ι supp ε x m β) ∧
        ∑ t ∈ Finset.range (LiteralABC2.cdStop lam φ ι supp ε x m β), cost (x t) ≤
            Bc 0 / γ +
              16 * cmax * (1 + Lsq / lam) * β (LiteralABC2.cdStop lam φ ι supp ε x m β - 1) ^ 2 / (γ * ε ^ 2) *
                Real.log ((design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).det / lam ^ Fintype.card n) ∧
          ∀ (r : A) (θs : n → ℝ),
            cdDualCert (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
                (m (LiteralABC2.cdStop lam φ ι supp ε x m β)) (β (LiteralABC2.cdStop lam φ ι supp ε x m β)) ε (supp r) →
              (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ⬝ᵥ
                    (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).mulVec
                      (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ≤
                  β (LiteralABC2.cdStop lam φ ι supp ε x m β) ^ 2 →
                (regret (supp r) (hne r) fun z => φ (ι z) ⬝ᵥ θs) ≤ ε :=
  @NewMA.credit_gate_termination n _ _ X _ _ Z _ _ _ A _ lam hlam φ cost cmax Lsq ε γ Bmax hcost hφ hε hγ hBmax ι supp hne x m β hβpos hβmono hliminf Bc hB0 hrun

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (b) for the hard gate: the run returns with
cost at most 1/γ times the bound of Theorem 2.2 and the returned action is ε-optimal on coverage.
Lean: `NewMA.hard_gate_termination` (`JointRootCert/NewMA.lean`). -/
theorem thm_adaptive_smooth_cd_hard_gate
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    [DecidableEq X]
    {Z : Type u_3}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {A : Type u_4}
    [Nonempty n]
    {lam : ℝ}
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {Lsq : ℝ}
    {ε : ℝ}
    {γ : ℝ}
    (hcost : ∀ (x : X), 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ (x : X), φ x ⬝ᵥ φ x ≤ Lsq)
    (hε : 0 < ε)
    (hγ : 0 < γ)
    (ι : Z → X)
    (supp : A → Finset Z)
    (hne : ∀ (a : A), (supp a).Nonempty)
    (x : ℕ → X)
    (m : ℕ → n → ℝ)
    (β : ℕ → ℝ)
    (hβpos : ∀ (t : ℕ), 0 < β t)
    (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t => (↑(β t ^ 2 * Real.log (↑t : ℝ) / (↑t : ℝ)) : EReal)) Filter.atTop = 0)
    (hrun : NewMA.HardGateRun γ lam φ cost ι supp ε x m β) :
      LiteralABC2.CDCertified lam φ ι supp ε x m β (LiteralABC2.cdStop lam φ ι supp ε x m β) ∧
        ∑ t ∈ Finset.range (LiteralABC2.cdStop lam φ ι supp ε x m β), cost (x t) ≤
            16 * cmax * (1 + Lsq / lam) * β (LiteralABC2.cdStop lam φ ι supp ε x m β - 1) ^ 2 / (γ * ε ^ 2) *
              Real.log ((design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).det / lam ^ Fintype.card n) ∧
          ∀ (r : A) (θs : n → ℝ),
            cdDualCert (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
                (m (LiteralABC2.cdStop lam φ ι supp ε x m β)) (β (LiteralABC2.cdStop lam φ ι supp ε x m β)) ε (supp r) →
              (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ⬝ᵥ
                    (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).mulVec
                      (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ≤
                  β (LiteralABC2.cdStop lam φ ι supp ε x m β) ^ 2 →
                (regret (supp r) (hne r) fun z => φ (ι z) ⬝ᵥ θs) ≤ ε :=
  @NewMA.hard_gate_termination n _ _ X _ _ Z _ _ _ A _ lam hlam φ cost cmax Lsq ε γ hcost hφ hε hγ ι supp hne x m β hβpos hβmono hliminf hrun

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (b) from the retention inequality alone: a
safeguarded policy retaining a fraction γ of the cumulative cost-weighted contrast progress on
every uncertified prefix. Lean: `NewMA.retained_progress_termination`
(`JointRootCert/NewMA.lean`). -/
theorem thm_adaptive_smooth_cd_retained
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    [DecidableEq X]
    {Z : Type u_3}
    [Fintype Z]
    [DecidableEq Z]
    [Nonempty Z]
    {A : Type u_4}
    [Nonempty n]
    {lam : ℝ}
    (hlam : 0 < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {Lsq : ℝ}
    {ε : ℝ}
    {γ : ℝ}
    (hcost : ∀ (x : X), 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ (x : X), φ x ⬝ᵥ φ x ≤ Lsq)
    (hε : 0 < ε)
    (hγ : 0 < γ)
    (ι : Z → X)
    (supp : A → Finset Z)
    (hne : ∀ (a : A), (supp a).Nonempty)
    (x : ℕ → X)
    (m : ℕ → n → ℝ)
    (β : ℕ → ℝ)
    (hβpos : ∀ (t : ℕ), 0 < β t)
    (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t => (↑(β t ^ 2 * Real.log (↑t : ℝ) / (↑t : ℝ)) : EReal)) Filter.atTop = 0)
    (g : ℕ → n → ℝ)
    (hg : ∀ (t : ℕ), ¬LiteralABC2.CDCertified lam φ ι supp ε x m β t → NewMA.CDRef (design lam φ x t) (m t) (β t) ε φ ι supp (g t))
    (hret : ∀ (T : ℕ),
  (∀ t < T, ¬LiteralABC2.CDCertified lam φ ι supp ε x m β t) →
    γ * ∑ t ∈ Finset.range T, cost (x t) ≤
      ∑ t ∈ Finset.range T, cost (x t) * NewMA.cdRho (design lam φ x t) φ cost (g t) (x t)) :
      LiteralABC2.CDCertified lam φ ι supp ε x m β (LiteralABC2.cdStop lam φ ι supp ε x m β) ∧
        ∑ t ∈ Finset.range (LiteralABC2.cdStop lam φ ι supp ε x m β), cost (x t) ≤
            1 / γ *
              (16 * cmax * (1 + Lsq / lam) * β (LiteralABC2.cdStop lam φ ι supp ε x m β - 1) ^ 2 / ε ^ 2 *
                Real.log ((design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).det / lam ^ Fintype.card n)) ∧
          ∀ (r : A) (θs : n → ℝ),
            cdDualCert (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
                (m (LiteralABC2.cdStop lam φ ι supp ε x m β)) (β (LiteralABC2.cdStop lam φ ι supp ε x m β)) ε (supp r) →
              (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ⬝ᵥ
                    (design lam φ x (LiteralABC2.cdStop lam φ ι supp ε x m β)).mulVec
                      (θs - m (LiteralABC2.cdStop lam φ ι supp ε x m β)) ≤
                  β (LiteralABC2.cdStop lam φ ι supp ε x m β) ^ 2 →
                (regret (supp r) (hne r) fun z => φ (ι z) ⬝ᵥ θs) ≤ ε :=
  @NewMA.retained_progress_termination n _ _ X _ _ Z _ _ _ A _ lam hlam φ cost cmax Lsq ε γ hcost hφ hε hγ ι supp hne x m β hβpos hβmono hliminf g hg hret

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), the bracket min_z h_z ≤ H^{(κ)} ≤ min_z
h_z + κ log|B_a|. Lean: `NewMA.lse_bracket` (`JointRootCert/NewMA.lean`). -/
theorem thm_adaptive_smooth_cd_bracket
    {B : Type u_1}
    [Fintype B]
    [Nonempty B]
    {κ : ℝ}
    (hκ : 0 < κ)
    (h : B → ℝ) :
      Finset.univ.inf' Finset.univ_nonempty h ≤ NewMA.lseMargin κ h ∧
        NewMA.lseMargin κ h ≤ Finset.univ.inf' Finset.univ_nonempty h + κ * Real.log (↑(Fintype.card B) : ℝ) :=
  @NewMA.lse_bracket B _ _ κ hκ h

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), the derivative of H^{(κ)} in a direction v
is Σ_z π^{(κ)}(z) v_z. Lean: `NewMA.lse_hasDerivAt` (`JointRootCert/NewMA.lean`). -/
theorem thm_adaptive_smooth_cd_gradient
    {B : Type u_1}
    [Fintype B]
    [Nonempty B]
    {κ : ℝ}
    (hκ : κ ≠ 0)
    (h : B → ℝ)
    (v : B → ℝ) :
      HasDerivAt (fun t => NewMA.lseMargin κ fun z => h z + t * v z) (∑ z, NewMA.softmaxWeight κ h z * v z) 0 :=
  @NewMA.lse_hasDerivAt B _ _ κ hκ h v

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), H^{(κ)} is continuously differentiable to
every order. Lean: `NewMA.lse_contDiff` (`JointRootCert/NewMA.lean`). -/
theorem thm_adaptive_smooth_cd_smooth
    {B : Type u_1}
    [Fintype B]
    [Nonempty B]
    (κ : ℝ)
    (n : WithTop ℕ∞) :
      ContDiff.{0, u_1, 0} ℝ (E := B → ℝ) n (NewMA.lseMargin κ) :=
  @NewMA.lse_contDiff B _ _ κ n

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), the expansion (1/4)(h − 1/(2κ)) r² on the
tied configuration with an explicit r⁴ remainder. Lean: `CloseMA.smooth_lse_taylor`
(`JointRootCert/CloseMA.lean`). -/
theorem thm_adaptive_smooth_cd_taylor
    {κ : ℝ}
    {h : ℝ}
    {r : ℝ}
    {d₁ : ℝ}
    {s₁ : ℝ}
    {q₁ : ℝ}
    {d₂ : ℝ}
    {s₂ : ℝ}
    (hκ : 0 < κ)
    (hh : 0 ≤ h)
    (hr0 : 0 < r)
    (hr : r ≤ 1 / 2)
    (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂)
    (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h)
    (hq₁ : |q₁| = r * s₁) :
      |∫ (ξ : ℝ),
              NewMA.lseMargin κ ![NewMA.postMargin d₁ s₁ q₁ ξ, NewMA.postMargin d₂ s₂ 0 ξ] -
                NewMA.lseMargin κ ![d₁ / s₁, d₂ / s₂] ∂NewMA.stdN -
            1 / 4 * (h - 1 / (2 * κ)) * r ^ 2| ≤
        (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) * r ^ 4 :=
  @CloseMA.smooth_lse_taylor κ h r d₁ s₁ q₁ d₂ s₂ hκ hh hr0 hr hs₁ hs₂ hd₁ hd₂ hq₁

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), positivity of the expected change under an
explicit smallness condition on r. Lean: `CloseMA.smooth_lse_pos` (`JointRootCert/CloseMA.lean`). -/
theorem thm_adaptive_smooth_cd_pos
    {κ : ℝ}
    {h : ℝ}
    {r : ℝ}
    {d₁ : ℝ}
    {s₁ : ℝ}
    {q₁ : ℝ}
    {d₂ : ℝ}
    {s₂ : ℝ}
    (hκ : 0 < κ)
    (hh : 0 ≤ h)
    (hr0 : 0 < r)
    (hr : r ≤ 1 / 2)
    (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂)
    (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h)
    (hq₁ : |q₁| = r * s₁)
    (hsmall : (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) * r ^ 2 < 1 / 4 * (h - 1 / (2 * κ))) :
      0 <
        ∫ (ξ : ℝ),
          NewMA.lseMargin κ ![NewMA.postMargin d₁ s₁ q₁ ξ, NewMA.postMargin d₂ s₂ 0 ξ] -
            NewMA.lseMargin κ ![d₁ / s₁, d₂ / s₂] ∂NewMA.stdN :=
  @CloseMA.smooth_lse_pos κ h r d₁ s₁ q₁ d₂ s₂ hκ hh hr0 hr hs₁ hs₂ hd₁ hd₂ hq₁ hsmall

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), if κ > 1/(2h) the expected change is
strictly positive for all sufficiently small r > 0. Lean: `CloseMA.smooth_lse_pos_eventually`
(`JointRootCert/CloseMA.lean`). -/
theorem thm_adaptive_smooth_cd_pos_eventually
    {κ : ℝ}
    {h : ℝ}
    (hκ : 0 < κ)
    (hh0 : 0 < h)
    (hκh : 1 / (2 * h) < κ) :
      ∃ r₀,
        0 < r₀ ∧
          ∀ (r : ℝ),
            0 < r →
              r < r₀ →
                ∀ (d₁ s₁ q₁ d₂ s₂ : ℝ),
                  0 < s₁ →
                    0 < s₂ →
                      d₁ / s₁ = h →
                        d₂ / s₂ = h →
                          |q₁| = r * s₁ →
                            0 <
                              ∫ (ξ : ℝ),
                                NewMA.lseMargin κ ![NewMA.postMargin d₁ s₁ q₁ ξ, NewMA.postMargin d₂ s₂ 0 ξ] -
                                  NewMA.lseMargin κ ![d₁ / s₁, d₂ / s₂] ∂NewMA.stdN :=
  @CloseMA.smooth_lse_pos_eventually κ h hκ hh0 hκh

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), as κ → ∞ the expected change on the tied
configuration tends to (h/2)(1/√(1 − r²) − 1). Lean: `FinalDF.smooth_lse_tendsto`
(`JointRootCert/FinalDF.lean`). -/
theorem thm_adaptive_smooth_cd_tendsto
    {h : ℝ}
    {r : ℝ}
    {d₁ : ℝ}
    {s₁ : ℝ}
    {q₁ : ℝ}
    {d₂ : ℝ}
    {s₂ : ℝ}
    (hr0 : 0 < r)
    (hr1 : r < 1)
    (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂)
    (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h)
    (hq₁ : |q₁| = r * s₁) :
      Filter.Tendsto
        (fun κ =>
          ∫ (ξ : ℝ),
            NewMA.lseMargin κ ![NewMA.postMargin d₁ s₁ q₁ ξ, NewMA.postMargin d₂ s₂ 0 ξ] -
              NewMA.lseMargin κ ![d₁ / s₁, d₂ / s₂] ∂NewMA.stdN)
        Filter.atTop (nhds (h / 2 * (1 / √(1 - r ^ 2) - 1))) :=
  @FinalDF.smooth_lse_tendsto h r d₁ s₁ q₁ d₂ s₂ hr0 hr1 hs₁ hs₂ hd₁ hd₂ hq₁

/-- Companion to Theorem C.5 `thm:adaptive-smooth-cd`: (a), as κ → ∞ the cost-normalised expected
change tends to the LMA-CD-Joint acquisition value. Lean: `FinalDF.smooth_lse_recovers_lma`
(`JointRootCert/FinalDF.lean`). -/
theorem thm_adaptive_smooth_cd_recovers_lma
    {c : ℝ}
    {β : ℝ}
    {h : ℝ}
    {r : ℝ}
    (hc : 0 < c)
    (hh0 : 0 < h)
    (hhβ : h < β)
    (hr0 : 0 < r)
    (hr1 : r < 1)
    (d : Fin 2 → Unit → ℝ)
    (s : Fin 2 → Unit → ℝ)
    (q : Fin 2 → Unit → ℝ)
    (hs : ∀ (z : Fin 2) (w : Unit), 0 < s z w)
    (hd : ∀ (z : Fin 2), d z () / s z () = h)
    (hq0 : |q 0 ()| = r * s 0 ())
    (hq1 : q 1 () = 0) :
      Filter.Tendsto
        (fun κ =>
          1 / c *
            ∫ (ξ : ℝ),
              NewMA.lseMargin κ
                  ![NewMA.postMargin (d 0 ()) (s 0 ()) (q 0 ()) ξ, NewMA.postMargin (d 1 ()) (s 1 ()) (q 1 ()) ξ] -
                NewMA.lseMargin κ ![d 0 () / s 0 (), d 1 () / s 1 ()] ∂NewMA.stdN)
        Filter.atTop (nhds (NewMA.lmaAcq c β d s q)) :=
  @FinalDF.smooth_lse_recovers_lma c β h r hc hh0 hhβ hr0 hr1 d s q hs hd hq0 hq1

/-! ### `thm:mixture-sparsity`: Theorem C.6 (Minimax-optimal O(k^{-1/2}) / O(k^{-1}) witness-sparsification bound) -/

/-- **Theorem C.6** `thm:mixture-sparsity`: Minimax-optimal O(k^{-1/2}) / O(k^{-1}) witness-sparsification bound.

Manuscript: Let p* ∈ Δ(S) attain the unrestricted dual D_t(z, S), with s_* = ‖L_tᵀ g_{z,p*}‖₂ and
witness variance σ_wit²(p*) = E_{Y~p*} ‖L_tᵀ(φ_Y − φ_{p*})‖₂². Let D_t^{(k)}(z, S) be the minimum
of the dual objective over mixtures with at most k nonzero entries. (a) For every integer k ≥ 1, 0
≤ D_t^{(k)}(z, S) − D_t(z, S) ≤ β_t min(σ_wit(p*)/√k, σ_wit(p*)²/(2 k s_*)), the second argument
being +∞ if s_* = 0. (b) For every d ≥ 2 and σ > 0 there is an instance with d orthogonal retained
witnesses φ_{y_i} = e_i (Σ_t = σ² I_d, m_{y_i} ≡ μ) and a barycenter challenger φ_z = (1/d) Σ_i
e_i (m_z = μ − Δ) for which D_t(z, S) = −Δ and, for every 1 ≤ k ≤ d, D_t^{(k)}(z, S) − D_t(z, S) =
β_t σ √(1/k − 1/d).

Lean: `NewMA.mixture_sparsity_upper` (`JointRootCert/NewMA.lean`). `NewMA.mixObj Σ ψz ψ m β p` is
the dual objective g_{z,p}ᵀm + β √(g_{z,p}ᵀ Σ g_{z,p}) and `NewMA.sparseSimplex ι k` the mixtures
with at most `k` nonzero entries; D^{(k)} is the infimum over that set. The main theorem is (a),
with Σ = L Lᵀ and `p*` a minimiser over the simplex; the second bound is stated under `s* > 0`.
Correction for (b): the printed instance is inconsistent, since φ_z = (1/d) Σ e_i and m_{y_i} = μ
force m_z = μ by linearity, so D = 0 and not −Δ. The instance formalised adds one coordinate with
zero variance that carries the offset: features in `Option (Fin d) → ℝ`, witnesses `tightPsi i`,
challenger `tightPsiZ d`, mean vector `tightM d μ Δ`, and Σ = σ² I on the first `d` coordinates
and 0 on the extra one. For this instance the witness means are μ, the challenger mean is μ − Δ, D
= −Δ and D^{(k)} = −Δ + β σ √(1/k − 1/d), both attained, for every `d ≥ 1`. The sentence that the
bound is minimax rate-optimal in k is a reading of (a) and (b) and is not a separate statement. -/
theorem thm_mixture_sparsity
    {ι : Type u_1}
    [Fintype ι]
    [DecidableEq ι]
    {n : Type u_2}
    {κ : Type u_3}
    [Fintype n]
    [Fintype κ]
    (L : Matrix n κ ℝ)
    (ψz : n → ℝ)
    (ψ : ι → n → ℝ)
    (m : n → ℝ)
    {β : ℝ}
    (hβ : 0 ≤ β)
    {pstar : ι → ℝ}
    (hp : pstar ∈ simplex ι)
    (hmin : ∀ p ∈ simplex ι, NewMA.mixObj (L * L.transpose) ψz ψ m β pstar ≤ NewMA.mixObj (L * L.transpose) ψz ψ m β p)
    {k : ℕ}
    (hk : 1 ≤ k) :
      0 ≤
          sInf (NewMA.mixObj (L * L.transpose) ψz ψ m β '' NewMA.sparseSimplex ι k) -
            NewMA.mixObj (L * L.transpose) ψz ψ m β pstar ∧
        sInf (NewMA.mixObj (L * L.transpose) ψz ψ m β '' NewMA.sparseSimplex ι k) -
              NewMA.mixObj (L * L.transpose) ψz ψ m β pstar ≤
            β * (√(∑ y, pstar y * NewMA.cvar (L * L.transpose) (ψ y - ∑ y', pstar y' • ψ y')) / √(↑k : ℝ)) ∧
          (0 < √(NewMA.cvar (L * L.transpose) (ψz - ∑ y, pstar y • ψ y)) →
            sInf (NewMA.mixObj (L * L.transpose) ψz ψ m β '' NewMA.sparseSimplex ι k) -
                NewMA.mixObj (L * L.transpose) ψz ψ m β pstar ≤
              β *
                ((∑ y, pstar y * NewMA.cvar (L * L.transpose) (ψ y - ∑ y', pstar y' • ψ y')) /
                  (2 * (↑k : ℝ) * √(NewMA.cvar (L * L.transpose) (ψz - ∑ y, pstar y • ψ y))))) :=
  @NewMA.mixture_sparsity_upper ι _ _ n κ _ _ L ψz ψ m β hβ pstar hp hmin k hk

/-- Companion to Theorem C.6 `thm:mixture-sparsity`: (b) for the corrected instance: D = −Δ, D^{(k)} =
−Δ + β σ √(1/k − 1/d), and their difference. Lean: `NewMA.mixture_sparsity_tight`
(`JointRootCert/NewMA.lean`). -/
theorem thm_mixture_sparsity_tight
    {d : ℕ}
    (hd : 1 ≤ d)
    {σ : ℝ}
    {β : ℝ}
    (hσ : 0 < σ)
    (hβ : 0 ≤ β)
    (μ : ℝ)
    (Δ : ℝ)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hkd : k ≤ d) :
      IsLeast
          (NewMA.mixObj (NewMA.tightL d σ * (NewMA.tightL d σ).transpose) (NewMA.tightPsiZ d) NewMA.tightPsi
              (NewMA.tightM d μ Δ) β ''
            simplex (Fin d))
          (-Δ) ∧
        IsLeast
            (NewMA.mixObj (NewMA.tightL d σ * (NewMA.tightL d σ).transpose) (NewMA.tightPsiZ d) NewMA.tightPsi
                (NewMA.tightM d μ Δ) β ''
              NewMA.sparseSimplex (Fin d) k)
            (-Δ + β * σ * √(1 / (↑k : ℝ) - 1 / (↑d : ℝ))) ∧
          sInf
                (NewMA.mixObj (NewMA.tightL d σ * (NewMA.tightL d σ).transpose) (NewMA.tightPsiZ d) NewMA.tightPsi
                    (NewMA.tightM d μ Δ) β ''
                  NewMA.sparseSimplex (Fin d) k) -
              sInf
                (NewMA.mixObj (NewMA.tightL d σ * (NewMA.tightL d σ).transpose) (NewMA.tightPsiZ d) NewMA.tightPsi
                    (NewMA.tightM d μ Δ) β ''
                  simplex (Fin d)) =
            β * σ * √(1 / (↑k : ℝ) - 1 / (↑d : ℝ)) :=
  @NewMA.mixture_sparsity_tight d hd σ β hσ hβ μ Δ k hk hkd

/-- Companion to Theorem C.6 `thm:mixture-sparsity`: (b), the corrected instance has witness means μ
and challenger mean μ − Δ. Lean: `NewMA.tight_means` (`JointRootCert/NewMA.lean`). -/
theorem thm_mixture_sparsity_tight_means
    {d : ℕ}
    (hd : 1 ≤ d)
    (μ : ℝ)
    (Δ : ℝ) :
      (∀ (i : Fin d), NewMA.tightPsi i ⬝ᵥ NewMA.tightM d μ Δ = μ) ∧ NewMA.tightPsiZ d ⬝ᵥ NewMA.tightM d μ Δ = μ - Δ :=
  @NewMA.tight_means d hd μ Δ

/-! ### `prop:f4-valid`: Proposition C.8 (Common forced exploration and uniformly correct returns) -/

/-- **Proposition C.8** `prop:f4-valid`: Common forced exploration and uniformly correct returns.

Manuscript: For either policy, every R, q ≥ 2 and every θ ∈ Θ, the probability of ever returning
an action with true regret exceeding ε_R is at most δ. For each fixed R, q, δ, the stopping time
has finite expectation uniformly over Θ.

Lean: `NewF4.f4_valid_correct` (`JointRootCert/NewF4.lean`). Model of the appendix (used in the
entries up to Proposition C.14): parameter θ = (θ0, θ1) in the unit ball, `a = 1/R`, tolerance
`a/2`, noise two i.i.d. standard Gaussian tapes (`NewF4.μ`, the infinite product measure on
`NewF4.Ω`), radius `NewF4.β δ t`. `NewF4.cnt` is the count recursion of a policy with contrast
rule `hr` and the forced exploration of period `q`; `certA`, `certB` say that the manuscript's
formulas for the regret of the root actions over the confidence ellipsoid are at most `a/2`, and
`NewF4.τ` is the first such time (with values in `ℕ∞`). The first claim is proved for every
contrast rule, in particular the mixture rule `hmix a` and the singleton rule `hsing`: the
probability that at some time an action is certified whose true regret (`max 0 (aθ0 − |θ1|)` for
A, `max 0 (|θ1| − aθ0)` for B) exceeds `a/2` is at most δ; this covers every tie rule. That the
formulas are the exact regrets and that the policies are the dictionary policies is in the entry
for Theorem C.12. -/
theorem prop_f4_valid
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {R : ℕ}
    (hR : 2 ≤ R)
    (q : ℕ)
    (hr : ℝ → ℕ → ℕ → ℝ → ℝ)
    {θ0 : ℝ}
    {θ1 : ℝ}
    (hθ : θ0 ^ 2 + θ1 ^ 2 ≤ 1) :
      (NewF4.μ : Set NewF4.Ω → ENNReal)
          {ω |
            ∃ t,
              NewF4.certA (1 / (↑R : ℝ)) δ q hr θ0 θ1 t ω ∧ 1 / (↑R : ℝ) / 2 < max 0 (1 / (↑R : ℝ) * θ0 - |θ1|) ∨
                NewF4.certB (1 / (↑R : ℝ)) δ q hr θ0 θ1 t ω ∧ 1 / (↑R : ℝ) / 2 < max 0 (|θ1| - 1 / (↑R : ℝ) * θ0)} ≤
        ENNReal.ofReal δ :=
  @NewF4.f4_valid_correct δ h0 h1 R hR q hr θ0 θ1 hθ

/-- Companion to Proposition C.8 `prop:f4-valid`: for fixed R, q ≥ 2 and δ the expected stopping time
is bounded uniformly over the parameter ball and over contrast rules. Lean:
`NewF4.f4_valid_finite_mean` (`JointRootCert/NewF4.lean`). -/
theorem prop_f4_valid_finite_mean
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {R : ℕ}
    {q : ℕ}
    (hR : 2 ≤ R)
    (hq : 2 ≤ q) :
      ∃ C < ⊤,
        ∀ (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ),
          θ0 ^ 2 + θ1 ^ 2 ≤ 1 → ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q hr θ0 θ1 ω) : ENNReal) ∂NewF4.μ ≤ C :=
  @NewF4.f4_valid_finite_mean δ h0 h1 R q hR hq

/-! ### `lem:f4-single-counts`: Lemma C.9 (A pathwise allocation sandwich) -/

/-- **Lemma C.9** `lem:f4-single-counts`: A pathwise allocation sandwich.

Manuscript: For the indefinitely continued singleton policy and every t ≥ 0, n₀ ≤ (n₁ + 2)/R +
F₀(t), n₁ ≤ R(n₀ + 2) + F₁(t), and t/(2H) − 2 ≤ n₀(t) ≤ 2t/H + 2. Moreover n₀(t) = 0 for every
integer 0 ≤ t < H.

Lean: `NewF4.f4_single_counts` (`JointRootCert/NewF4.lean`). `NewF4.cnt a δ q NewF4.hsing θ1 ω t`
is the pair of counts (n₀, n₁) of the singleton policy after `t` queries on the noise path `ω`;
`F0`, `F1` are the numbers of forced queries of each coordinate and `H = min R q`. The statement
holds for every θ, every path and every δ. -/
theorem lem_f4_single_counts
    {a : ℝ}
    {δ : ℝ}
    {q : ℕ}
    {θ1 : ℝ}
    {ω : NewF4.Ω}
    {R : ℕ}
    (hR : 2 ≤ R)
    (hq : 2 ≤ q)
    (ha : a = 1 / (↑R : ℝ))
    (t : ℕ) :
      (↑(NewF4.cnt a δ q NewF4.hsing θ1 ω t).1 : ℝ) ≤
          ((↑(NewF4.cnt a δ q NewF4.hsing θ1 ω t).2 : ℝ) + 2) / (↑R : ℝ) + (↑(NewF4.F0 q t) : ℝ) ∧
        (↑(NewF4.cnt a δ q NewF4.hsing θ1 ω t).2 : ℝ) ≤
            (↑R : ℝ) * ((↑(NewF4.cnt a δ q NewF4.hsing θ1 ω t).1 : ℝ) + 2) + (↑(NewF4.F1 q t) : ℝ) ∧
          (↑t : ℝ) / (2 * (↑(min R q) : ℝ)) - 2 ≤ (↑(NewF4.cnt a δ q NewF4.hsing θ1 ω t).1 : ℝ) ∧
            (↑(NewF4.cnt a δ q NewF4.hsing θ1 ω t).1 : ℝ) ≤ 2 * (↑t : ℝ) / (↑(min R q) : ℝ) + 2 :=
  @NewF4.f4_single_counts a δ q θ1 ω R hR hq ha t

/-- Companion to Lemma C.9 `lem:f4-single-counts`: n₀(t) = 0 for every t < H. Lean:
`NewF4.f4_single_counts_zero` (`JointRootCert/NewF4.lean`). -/
theorem lem_f4_single_counts_zero
    {a : ℝ}
    {δ : ℝ}
    {q : ℕ}
    {θ1 : ℝ}
    {ω : NewF4.Ω}
    {R : ℕ}
    (hR : 2 ≤ R)
    (ha : a = 1 / (↑R : ℝ))
    {t : ℕ}
    (ht : t < min R q) :
      (NewF4.cnt a δ q NewF4.hsing θ1 ω t).1 = 0 :=
  @NewF4.f4_single_counts_zero a δ q θ1 ω R hR ha t ht

/-! ### `lem:f4-mixture-counts`: Lemma C.10 (A summable number of harmful greedy nuisance queries) -/

/-- **Lemma C.10** `lem:f4-mixture-counts`: A summable number of harmful greedy nuisance queries.

Manuscript: For the mixture policy at θ = 0, define B = Σ_{j ≥ 1} 1{|S_{1,j}|/√(j + 1) > β_j/√2}.
It satisfies E B < 2/A_δ, and pathwise, for every t, n₁(t) − n₀(t) ≤ B + 1 and n₀(t) ≥ (t − B −
1)/2.

Lean: `NewF4.f4_mixture_counts_pathwise` (`JointRootCert/NewF4.lean`). `NewF4.Bm δ ω` is B as an
extended nonnegative real (it may be infinite on a null set) and `A_δ = 8/δ`. The main theorem is
the pathwise part, written without subtraction as `n₁ ≤ n₀ + B + 1` and `t ≤ 2 n₀ + B + 1`; the
companion is the bound on the expectation. -/
theorem lem_f4_mixture_counts
    {a : ℝ}
    {δ : ℝ}
    {q : ℕ}
    {ω : NewF4.Ω}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    (t : ℕ) :
      (↑(NewF4.cnt a δ q (NewF4.hmix a) 0 ω t).2 : ENNReal) ≤
          (↑(NewF4.cnt a δ q (NewF4.hmix a) 0 ω t).1 : ENNReal) + NewF4.Bm δ ω + 1 ∧
        (↑t : ENNReal) ≤ 2 * (↑(NewF4.cnt a δ q (NewF4.hmix a) 0 ω t).1 : ENNReal) + NewF4.Bm δ ω + 1 :=
  @NewF4.f4_mixture_counts_pathwise a δ q ω h0 h1 t

/-- Companion to Lemma C.10 `lem:f4-mixture-counts`: E B < 2/A_δ. Lean: `NewF4.f4_mixture_B_mean`
(`JointRootCert/NewF4.lean`). -/
theorem lem_f4_mixture_counts_mean
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1) :
      ∫⁻ (ω : NewF4.Ω), NewF4.Bm δ ω ∂NewF4.μ < ENNReal.ofReal (2 / NewF4.Aδ δ) :=
  @NewF4.f4_mixture_B_mean δ h0 h1

/-! ### `prop:f4-mixture-mean`: Proposition C.11 (Uniform constant expected mixture cost at zero) -/

/-- **Proposition C.11** `prop:f4-mixture-mean`: Uniform constant expected mixture cost at zero.

Manuscript: There is a finite constant C_δ, independent of R, q ≥ 2, such that E₀ τ_mix ≤ C_δ.

Lean: `NewF4.f4_mixture_mean` (`JointRootCert/NewF4.lean`). The constant is the explicit
`NewF4.Cmix δ`, an extended nonnegative real that does not depend on `R` or `q`; the companion
states that it is finite. -/
theorem prop_f4_mixture_mean
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {R : ℕ}
    (hR : 2 ≤ R)
    (q : ℕ) :
      ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ≤ NewF4.Cmix δ :=
  @NewF4.f4_mixture_mean δ h0 h1 R hR q

/-- Companion to Proposition C.11 `prop:f4-mixture-mean`: the constant `Cmix δ` is finite. Lean:
`NewF4.Cmix_lt_top` (`JointRootCert/NewF4.lean`). -/
theorem prop_f4_mixture_mean_finite
    (δ : ℝ) :
      NewF4.Cmix δ < ⊤ :=
  @NewF4.Cmix_lt_top δ

/-! ### `thm:unbounded-mixture-separation`: Theorem C.12 (Bounded-feature mixture versus singleton acquisition under identical stopping) -/

/-- **Theorem C.12** `thm:unbounded-mixture-separation`: Bounded-feature mixture versus singleton acquisition under identical stopping.

Manuscript: Fix 0 < δ < 1. The two policies defined above are uniformly δ-correct and have finite
mean stopping times throughout Θ. At θ = 0, there are positive constants c_δ, C'_δ and an integer
H_δ, depending only on δ, such that, for all integers R, q ≥ 2 and H = min{R, q}, E₀ τ_mix ≤ C_δ
and E₀ τ_sing ≤ C'_δ H log(eH), and whenever H ≥ H_δ, P₀{τ_sing > ⌊H log H⌋} ≥ 1 − δ and E₀ τ_sing
≥ c_δ H log(eH). Thus the singleton mean is Θ_δ(H log(eH)) as H → ∞, uniformly over all pairs with
that minimum.

Lean: `CloseF4.unbounded_mixture_separation_exact` (`JointRootCert/CloseF4.lean`). The main
theorem is for the experiment as the manuscript describes it. The policies are the dictionary
policies `CloseF4.dst`: at each non-forced step they maximise the score Q_t(x; g) over the four
queries {e₁, −e₁, a e₀, e₀} with the stated tie rules, with the mixture contrast `hmixR a` or the
singleton contrast `hsingR`. Both stop by the exact rule: `dcertA`, `dcertB` say that the supremum
of the regret of the root action over the confidence ellipsoid is at most `a/2`, and `τd` is the
first such time. The conclusion, for every `R, q ≥ 2`: both stopping times are measurable, both
policies are δ-correct at every θ of the unit ball and have finite mean stopping time bounded over
the ball, and the four displayed bounds hold at θ = 0 with constants depending only on δ.
Expectations are lower integrals of `ℕ∞`-valued stopping times. Companions: the same theorem for
the coordinate-count model with the stop rule given by the manuscript's formulas (from which the
main theorem is derived); the two singleton bounds separately, with the explicit lower constant (1
− δ)/4; the identities showing that the formulas for the two root actions are the exact maxima of
the regret over the ellipsoid; the identification of the dictionary policy with the coordinate
policy; and measurability of the stopping time. -/
theorem thm_unbounded_mixture_separation
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1) :
      (∀ (R q : ℕ),
          2 ≤ R →
            ∀ (θ0 θ1 : ℝ),
              Measurable (CloseF4.τd (1 / (↑R : ℝ)) δ q (CloseF4.hmixR (1 / (↑R : ℝ))) θ0 θ1) ∧
                Measurable (CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR θ0 θ1)) ∧
        (∀ (R q : ℕ),
            2 ≤ R →
              2 ≤ q →
                ∀ (θ0 θ1 : ℝ),
                  θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
                    ∀ hrR ∈ ({CloseF4.hmixR (1 / (↑R : ℝ)), CloseF4.hsingR} : Set (ℝ → ℝ → ℝ → ℝ → ℝ)),
                      (NewF4.μ : Set NewF4.Ω → ENNReal)
                          {ω |
                            ∃ t,
                              CloseF4.dcertA (1 / (↑R : ℝ)) δ q hrR θ0 θ1 t ω ∧
                                  1 / (↑R : ℝ) / 2 < CloseF4.regretA (1 / (↑R : ℝ)) (θ0, θ1) ∨
                                CloseF4.dcertB (1 / (↑R : ℝ)) δ q hrR θ0 θ1 t ω ∧
                                  1 / (↑R : ℝ) / 2 < CloseF4.regretB (1 / (↑R : ℝ)) (θ0, θ1)} ≤
                        ENNReal.ofReal δ) ∧
          (∀ (R q : ℕ),
              2 ≤ R →
                2 ≤ q →
                  ∃ C < ⊤,
                    ∀ (θ0 θ1 : ℝ),
                      θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
                        ∫⁻ (ω : NewF4.Ω),
                              (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q (CloseF4.hmixR (1 / (↑R : ℝ))) θ0 θ1 ω) : ENNReal) ∂NewF4.μ ≤
                            C ∧
                          ∫⁻ (ω : NewF4.Ω), (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR θ0 θ1 ω) : ENNReal) ∂NewF4.μ ≤
                            C) ∧
            ∃ Cδ C' c Hδ,
              Cδ < ⊤ ∧
                0 < C' ∧
                  0 < c ∧
                    ∀ (R q : ℕ),
                      2 ≤ R →
                        2 ≤ q →
                          ∫⁻ (ω : NewF4.Ω),
                                (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q (CloseF4.hmixR (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                              Cδ ∧
                            ∫⁻ (ω : NewF4.Ω), (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                                ENNReal.ofReal (C' * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ∧
                              (Hδ ≤ min R q →
                                ENNReal.ofReal (1 - δ) ≤
                                    (NewF4.μ : Set NewF4.Ω → ENNReal)
                                      {ω |
                                        (↑⌊(↑(min R q) : ℝ) * Real.log (↑(min R q) : ℝ)⌋₊ : ℕ∞) <
                                          CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR 0 0 ω} ∧
                                  ENNReal.ofReal (c * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ≤
                                    ∫⁻ (ω : NewF4.Ω),
                                      (↑(CloseF4.τd (1 / (↑R : ℝ)) δ q CloseF4.hsingR 0 0 ω) : ENNReal) ∂NewF4.μ) :=
  @CloseF4.unbounded_mixture_separation_exact δ h0 h1

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the theorem for the coordinate-count
policies with the stop rule defined by the manuscript's formulas for the two regrets. Lean:
`NewF4.unbounded_mixture_separation` (`JointRootCert/NewF4.lean`). -/
theorem thm_unbounded_mixture_separation_formula
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1) :
      (∀ (R q : ℕ),
          2 ≤ R →
            2 ≤ q →
              ∀ (θ0 θ1 : ℝ),
                θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
                  ∀ hr ∈ ({NewF4.hmix (1 / (↑R : ℝ)), NewF4.hsing} : Set (ℝ → ℕ → ℕ → ℝ → ℝ)),
                    (NewF4.μ : Set NewF4.Ω → ENNReal)
                        {ω |
                          ∃ t,
                            NewF4.certA (1 / (↑R : ℝ)) δ q hr θ0 θ1 t ω ∧
                                1 / (↑R : ℝ) / 2 < max 0 (1 / (↑R : ℝ) * θ0 - |θ1|) ∨
                              NewF4.certB (1 / (↑R : ℝ)) δ q hr θ0 θ1 t ω ∧
                                1 / (↑R : ℝ) / 2 < max 0 (|θ1| - 1 / (↑R : ℝ) * θ0)} ≤
                      ENNReal.ofReal δ) ∧
        (∀ (R q : ℕ),
            2 ≤ R →
              2 ≤ q →
                ∃ C < ⊤,
                  ∀ (θ0 θ1 : ℝ),
                    θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
                      ∫⁻ (ω : NewF4.Ω),
                            (↑(NewF4.τ (1 / (↑R : ℝ)) δ q (NewF4.hmix (1 / (↑R : ℝ))) θ0 θ1 ω) : ENNReal) ∂NewF4.μ ≤
                          C ∧
                        ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing θ0 θ1 ω) : ENNReal) ∂NewF4.μ ≤ C) ∧
          ∃ Cδ C' c Hδ,
            Cδ < ⊤ ∧
              0 < C' ∧
                0 < c ∧
                  ∀ (R q : ℕ),
                    2 ≤ R →
                      2 ≤ q →
                        ∫⁻ (ω : NewF4.Ω),
                              (↑(NewF4.τ (1 / (↑R : ℝ)) δ q (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                            Cδ ∧
                          ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                              ENNReal.ofReal (C' * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ∧
                            (Hδ ≤ min R q →
                              ENNReal.ofReal (1 - δ) ≤
                                  (NewF4.μ : Set NewF4.Ω → ENNReal)
                                    {ω |
                                      (↑⌊(↑(min R q) : ℝ) * Real.log (↑(min R q) : ℝ)⌋₊ : ℕ∞) <
                                        NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω} ∧
                                ENNReal.ofReal (c * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ≤
                                  ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ) :=
  @NewF4.unbounded_mixture_separation δ h0 h1

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the singleton upper bound E₀ τ_sing
≤ C'_δ H log(eH) with the explicit constant `Csing δ`. Lean: `NewF4.f4_sing_upper`
(`JointRootCert/NewF4.lean`). -/
theorem thm_unbounded_mixture_separation_sing_upper
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {R : ℕ}
    {q : ℕ}
    (hR : 2 ≤ R)
    (hq : 2 ≤ q) :
      ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ ≤
        ENNReal.ofReal (NewF4.Csing δ * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) :=
  @NewF4.f4_sing_upper δ h0 h1 R q hR hq

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the singleton lower bounds for H ≥
H_δ, with constant (1 − δ)/4. Lean: `NewF4.f4_sing_lower` (`JointRootCert/NewF4.lean`). -/
theorem thm_unbounded_mixture_separation_sing_lower
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {R : ℕ}
    {q : ℕ}
    (hR : 2 ≤ R)
    (hq : 2 ≤ q)
    (hH : NewF4.Hthr δ ≤ min R q) :
      ENNReal.ofReal (1 - δ) ≤
          (NewF4.μ : Set NewF4.Ω → ENNReal)
            {ω | (↑⌊(↑(min R q) : ℝ) * Real.log (↑(min R q) : ℝ)⌋₊ : ℕ∞) < NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω} ∧
        ENNReal.ofReal ((1 - δ) / 4 * ((↑(min R q) : ℝ) * Real.log (Real.exp 1 * (↑(min R q) : ℝ)))) ≤
          ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ :=
  @NewF4.f4_sing_lower δ h0 h1 R q hR hq hH

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the formula max{0, D_t} is the
maximum of the regret of action A over the confidence ellipsoid. Lean: `CloseF4.regA_isGreatest`
(`JointRootCert/CloseF4.lean`). -/
theorem thm_unbounded_mixture_separation_regA
    {a : ℝ}
    {b : ℝ}
    (ha0 : 0 < a)
    (hb : 0 ≤ b)
    (n0 : ℕ)
    (n1 : ℕ)
    (m0 : ℝ)
    (m1 : ℝ) :
      IsGreatest (CloseF4.regretA a '' CloseF4.ell ((↑n0 : ℝ) + 1, (↑n1 : ℝ) + 1) (m0, m1) b) (NewF4.regA a b n0 n1 m0 m1) :=
  @CloseF4.regA_isGreatest a b ha0 hb n0 n1 m0 m1

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the formula for action B is the
maximum of its regret over the confidence ellipsoid. Lean: `CloseF4.regB_isGreatest`
(`JointRootCert/CloseF4.lean`). -/
theorem thm_unbounded_mixture_separation_regB
    {a : ℝ}
    {b : ℝ}
    (hb : 0 ≤ b)
    (n0 : ℕ)
    (n1 : ℕ)
    (m0 : ℝ)
    (m1 : ℝ) :
      IsGreatest (CloseF4.regretB a '' CloseF4.ell ((↑n0 : ℝ) + 1, (↑n1 : ℝ) + 1) (m0, m1) b) (NewF4.regB a b n0 n1 m0 m1) :=
  @CloseF4.regB_isGreatest a b hb n0 n1 m0 m1

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the state of the policy maximising
the score over the four-element dictionary is, at every time, the coordinate-count state. Lean:
`CloseF4.dst_eq` (`JointRootCert/CloseF4.lean`). -/
theorem thm_unbounded_mixture_separation_dictionary
    {a : ℝ}
    (ha0 : 0 < a)
    (ha1 : a < 1)
    (δ : ℝ)
    (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ)
    (θ0 : ℝ)
    (θ1 : ℝ)
    (ω : NewF4.Ω)
    (t : ℕ) :
      CloseF4.dst a δ q hrR θ0 θ1 ω t = CloseF4.dstOf θ0 θ1 ω (NewF4.cnt a δ q (CloseF4.toN hrR) θ1 ω t) :=
  @CloseF4.dst_eq a ha0 ha1 δ q hrR θ0 θ1 ω t

/-- Companion to Theorem C.12 `thm:unbounded-mixture-separation`: the stopping time is a measurable
map into `ℕ∞` for a contrast rule measurable in the mean. Lean: `CloseF4.measurable_tau`
(`JointRootCert/CloseF4.lean`). -/
theorem thm_unbounded_mixture_separation_measurable
    {a : ℝ}
    {δ : ℝ}
    {q : ℕ}
    {hr : ℝ → ℕ → ℕ → ℝ → ℝ}
    {θ0 : ℝ}
    {θ1 : ℝ}
    (ha0 : 0 < a)
    (hhr : ∀ (b : ℝ) (n0 n1 : ℕ), Measurable (hr b n0 n1)) :
      Measurable (NewF4.τ a δ q hr θ0 θ1) :=
  @CloseF4.measurable_tau a δ q hr θ0 θ1 ha0 hhr

/-! ### `cor:f4-safeguard-obstruction`: Corollary C.13 (A safeguard obstruction and its exact asymptotic boundary) -/

/-- **Corollary C.13** `cor:f4-safeguard-obstruction`: A safeguard obstruction and its exact asymptotic boundary.

Manuscript: If q is fixed, both expected sample counts at θ = 0 are bounded uniformly as R → ∞;
this family then has no unbounded ratio. If R → ∞ and q = q_R → ∞, the ratio of singleton to
mixture expected sample counts diverges. In particular, for q_R = max{2, ⌈R^α⌉} with fixed α > 0,
the singleton mean is Θ_δ(R^{min{1,α}} log R), while the mixture mean is O_δ(1).

Lean: `NewF4.f4_cor_fixed_q` (`JointRootCert/NewF4.lean`). The corollary has no label in the LaTeX
source (it follows Theorem C.12); `cor:f4-safeguard-obstruction` is the name used in this index.
The statements are for the coordinate-count policies and stopping time `NewF4.τ` of the entry for
Proposition C.8, which Theorem C.12 identifies with the dictionary policies and the exact stop.
The main theorem is the first assertion: for fixed `q ≥ 2` one constant bounds both expected
counts and their ratio for all `R ≥ 2`, and the mixture count is at least 1. In the third
assertion the two-sided bounds hold for all large `R` with constants depending on δ and α, so the
text's Θ_δ should read Θ_{δ,α}. -/
theorem cor_f4_safeguard_obstruction
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {q : ℕ}
    (hq : 2 ≤ q) :
      ∃ C < ⊤,
        ∀ (R : ℕ),
          2 ≤ R →
            ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ≤ C ∧
              1 ≤ ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ∧
                ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ ≤ C ∧
                  (∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ) /
                      ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ q (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                    C :=
  @NewF4.f4_cor_fixed_q δ h0 h1 q hq

/-- Companion to Corollary C.13 `cor:f4-safeguard-obstruction`: if q_R → ∞ the ratio of the singleton
to the mixture expected count at θ = 0 tends to infinity as R → ∞. Lean:
`NewF4.f4_cor_ratio_diverges` (`JointRootCert/NewF4.lean`). -/
theorem cor_f4_safeguard_obstruction_ratio
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    (qf : ℕ → ℕ)
    (hqf : Filter.Tendsto qf Filter.atTop Filter.atTop) :
      Filter.Tendsto (β := ENNReal)
        (fun (R : ℕ) =>
          (∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ (qf R) NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ) /
            ∫⁻ (ω : NewF4.Ω), (↑(NewF4.τ (1 / (↑R : ℝ)) δ (qf R) (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) : ENNReal) ∂NewF4.μ)
        Filter.atTop (nhds ⊤) :=
  @NewF4.f4_cor_ratio_diverges δ h0 h1 qf hqf

/-- Companion to Corollary C.13 `cor:f4-safeguard-obstruction`: for q_R = max{2, ⌈R^α⌉} the singleton
mean is between two constant multiples of R^{min{1,α}} log R for all large R, and the mixture mean
is at most `Cmix δ`. Lean: `NewF4.f4_cor_power` (`JointRootCert/NewF4.lean`). -/
theorem cor_f4_safeguard_obstruction_power
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1)
    {α : ℝ}
    (hα : 0 < α) :
      ∃ c C,
        0 < c ∧
          0 < C ∧
            ∃ R0,
              ∀ (R : ℕ),
                R0 ≤ R →
                  ENNReal.ofReal (c * ((↑R : ℝ) ^ min 1 α * Real.log (↑R : ℝ))) ≤
                      ∫⁻ (ω : NewF4.Ω),
                        (↑(NewF4.τ (1 / (↑R : ℝ)) δ (max 2 ⌈(↑R : ℝ) ^ α⌉₊) NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ ∧
                    ∫⁻ (ω : NewF4.Ω),
                          (↑(NewF4.τ (1 / (↑R : ℝ)) δ (max 2 ⌈(↑R : ℝ) ^ α⌉₊) NewF4.hsing 0 0 ω) : ENNReal) ∂NewF4.μ ≤
                        ENNReal.ofReal (C * ((↑R : ℝ) ^ min 1 α * Real.log (↑R : ℝ))) ∧
                      ∫⁻ (ω : NewF4.Ω),
                          (↑(NewF4.τ (1 / (↑R : ℝ)) δ (max 2 ⌈(↑R : ℝ) ^ α⌉₊) (NewF4.hmix (1 / (↑R : ℝ))) 0 0 ω) :
                            ENNReal) ∂NewF4.μ ≤
                        NewF4.Cmix δ :=
  @NewF4.f4_cor_power δ h0 h1 α hα

/-! ### `prop:f5-production-audit`: Proposition C.14 (Production interface audit: terminal-only Ω(R²) obstruction and mean-margin safeguard discrepancy) -/

/-- **Proposition C.14** `prop:f5-production-audit`: Production interface audit: terminal-only Ω(R²) obstruction and mean-margin safeguard discrepancy.

Manuscript: Consider the bounded-feature instance of Theorem C.12 (a = 1/R, R ≥ 2, ε = a/2, unit
parameter ball, 0 < δ < 1/2). (a) If the query dictionary is restricted to the three terminal
features {e₁, −e₁, a e₀}, then every randomized policy that stops almost surely and is uniformly
(ε, δ)-correct satisfies E₀[τ] ≥ 2R² kl(1/2, δ) = R² log(1/(4δ(1 − δ))) ≥ (1 − 2δ)² R². Moreover,
placing e₀ ∈ S(A) puts a e₀ ∈ conv S(A) (making A optimal for every θ), whereas placing e₀ ∈ S(B)
∖ S(A) retains the bound via the alternatives θ' = a e₀ and θ'' = a e₁. (b) Even when the proxy e₀
is retained in the dictionary, the production mean-margin safeguard (replacing g_dual by a
singleton contrast whenever g_dualᵀm_t > ε/2) alters the query rule with positive probability:
after one e₀ pull at θ* = 0 producing Σ = diag(1/2, 1) and m = (u, 0) with u ∈ [4/5, 6/5]
(probability P(ξ ∈ [8/5, 12/5]) > 0) and β ≥ 2, both actions are uncertified, the optimistic
terminal belongs to A, and the optimal conic witness has s* = 0 with g_dualᵀm = a u > a/4 = ε/2.
Thus the unsafeguarded mixture rule queries e₀, whereas the safeguard replaces g_dual by a e₀ ∓ e₁
and diverts acquisition onto the nuisance arm ±e₁.

Lean: `NewF4.f5_terminal_lower` (`JointRootCert/NewF4.lean`). (a) uses the repository's model of
randomised sequential procedures with unit-variance Gaussian observations (`RGSampler`,
`RGDecision`, with internal randomness `ν`); the three queries have means `tmean a θ0 θ1 = (θ1,
−θ1, a θ0)`. The hypotheses are the consequences of the text's assumptions that the proof uses:
the procedure stops almost surely at θ = 0 (`hstop`), returns A with probability at most δ at θ' =
e₀ (`hcorA`) and returns B with probability at most δ at θ'' = a e₁ (`hcorB`). The conclusion is
the lower bound on the expected number of observations `RandG.rexpTau` at θ = 0 together with the
two elementary relations of the display (`bkl` is the Bernoulli relative entropy). Companions: the
variant with e₀ a terminal of B (four queries); the convex-combination identity behind the e₀ ∈
S(A) remark; and for (b) the deterministic content (after one e₀ pull with m = (u, 0), u ∈ [4/5,
6/5], β ≥ 2, a ≤ 1/2: the dual objective is uniquely minimised at s = 0, the mean contrast exceeds
ε/2, neither root is certified, the optimistic value of A exceeds the outsider's upper bound, the
dual contrast selects e₀ and the safeguarded singleton contrast selects ±e₁) and the positivity of
the probability. Not formalised: the statements that the files `dagcert/acquisition.py` and
`dagcert/adaptive_ma.py` implement this safeguard, which are claims about code. -/
theorem prop_f5_production_audit
    {Sd : Type u_1}
    [MeasurableSpace Sd]
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (Rs : RandG.RGSampler (Fin 3) Sd)
    (D : RandG.RGDecision Bool Sd)
    {R : ℕ}
    (hR : 2 ≤ R)
    {δ : ℝ}
    (h0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hstop : 1 ≤
  (⨆ n, RandG.rprobAns ν Rs D true (NewF4.tmean (1 / (↑R : ℝ)) 0 0) (fun x => 1) n) +
    ⨆ n, RandG.rprobAns ν Rs D false (NewF4.tmean (1 / (↑R : ℝ)) 0 0) (fun x => 1) n)
    (hcorA : ⨆ n, RandG.rprobAns ν Rs D true (NewF4.tmean (1 / (↑R : ℝ)) 1 0) (fun x => 1) n ≤ δ)
    (hcorB : ⨆ n, RandG.rprobAns ν Rs D false (NewF4.tmean (1 / (↑R : ℝ)) 0 (1 / (↑R : ℝ))) (fun x => 1) n ≤ δ) :
      (ENNReal.ofReal ((↑R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ)))) ≤
          RandG.rexpTau ν Rs (NewF4.tmean (1 / (↑R : ℝ)) 0 0) fun x => 1) ∧
        2 * (↑R : ℝ) ^ 2 * bkl (1 / 2) δ = (↑R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ))) ∧
          (1 - 2 * δ) ^ 2 * (↑R : ℝ) ^ 2 ≤ (↑R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ))) :=
  @NewF4.f5_terminal_lower Sd _ ν _ Rs D R hR δ h0 hδ hstop hcorA hcorB

/-- Companion to Proposition C.14 `prop:f5-production-audit`: (a), the variant in which e₀ is added as
a terminal of B: the same lower bound via θ' = a e₀ and θ'' = a e₁. Lean:
`NewF4.f5_terminal_lower_e0B` (`JointRootCert/NewF4.lean`). -/
theorem prop_f5_production_audit_e0B
    {Sd : Type u_1}
    [MeasurableSpace Sd]
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (Rs : RandG.RGSampler (Fin 4) Sd)
    (D : RandG.RGDecision Bool Sd)
    {R : ℕ}
    (hR : 2 ≤ R)
    {δ : ℝ}
    (h0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hstop : 1 ≤
  (⨆ n, RandG.rprobAns ν Rs D true (NewF4.tmean4 (1 / (↑R : ℝ)) 0 0) (fun x => 1) n) +
    ⨆ n, RandG.rprobAns ν Rs D false (NewF4.tmean4 (1 / (↑R : ℝ)) 0 0) (fun x => 1) n)
    (hcorA : ⨆ n, RandG.rprobAns ν Rs D true (NewF4.tmean4 (1 / (↑R : ℝ)) (1 / (↑R : ℝ)) 0) (fun x => 1) n ≤ δ)
    (hcorB : ⨆ n, RandG.rprobAns ν Rs D false (NewF4.tmean4 (1 / (↑R : ℝ)) 0 (1 / (↑R : ℝ))) (fun x => 1) n ≤ δ) :
      ENNReal.ofReal ((↑R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ)))) ≤
        RandG.rexpTau ν Rs (NewF4.tmean4 (1 / (↑R : ℝ)) 0 0) fun x => 1 :=
  @NewF4.f5_terminal_lower_e0B Sd _ ν _ Rs D R hR δ h0 hδ hstop hcorA hcorB

/-- Companion to Proposition C.14 `prop:f5-production-audit`: (a), the relations 2 kl(1/2, δ) =
log(1/(4δ(1 − δ))) ≥ (1 − 2δ)². Lean: `NewF4.f5_kl_identities` (`JointRootCert/NewF4.lean`). -/
theorem prop_f5_production_audit_identities
    {δ : ℝ}
    (h0 : 0 < δ)
    (h1 : δ < 1 / 2) :
      2 * bkl (1 / 2) δ = Real.log (1 / (4 * δ * (1 - δ))) ∧ (1 - 2 * δ) ^ 2 ≤ Real.log (1 / (4 * δ * (1 - δ))) :=
  @NewF4.f5_kl_identities δ h0 h1

/-- Companion to Proposition C.14 `prop:f5-production-audit`: (a), a e₀ is a convex combination of e₀,
e₁, −e₁, and a θ₀ ≤ max(θ₀, |θ₁|). Lean: `NewF4.f5_embedding` (`JointRootCert/NewF4.lean`). -/
theorem prop_f5_production_audit_embedding
    {a : ℝ}
    (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
      0 ≤ a ∧
        0 ≤ (1 - a) / 2 ∧
          a + (1 - a) / 2 + (1 - a) / 2 = 1 ∧
            a * 1 + (1 - a) / 2 * 0 + (1 - a) / 2 * 0 = a ∧
              a * 0 + (1 - a) / 2 * 1 + (1 - a) / 2 * -1 = 0 ∧ ∀ (θ0 θ1 : ℝ), a * θ0 ≤ max θ0 (max θ1 (-θ1)) :=
  @NewF4.f5_embedding a ha0 ha1

/-- Companion to Proposition C.14 `prop:f5-production-audit`: (b), the deterministic content of the
discrepancy after one e₀ pull. Lean: `NewF4.f5_audit_b` (`JointRootCert/NewF4.lean`). -/
theorem prop_f5_production_audit_b
    {a : ℝ}
    {b : ℝ}
    {u : ℝ}
    (ha0 : 0 < a)
    (ha : a ≤ 1 / 2)
    (hb : 2 ≤ b)
    (hu0 : 4 / 5 ≤ u)
    (hu1 : u ≤ 6 / 5) :
      (∀ (s : ℝ), s ≠ 0 → NewF4.obj a b 1 0 u 0 0 < NewF4.obj a b 1 0 u 0 s) ∧
        a / 4 < a * u ∧
          a / 2 < NewF4.regA a b 1 0 u 0 ∧
            a / 2 < NewF4.regB a b 1 0 u 0 ∧
              a * (u + b / √2) < b ∧
                (NewF4.Qc a 1 = a ^ 2 / 6 ∧ NewF4.Qc 0 0 = 0 ∧ NewF4.Qc 0 0 < NewF4.Qc a 1) ∧
                  NewF4.Qc a 1 ≤ 1 / 24 ∧ NewF4.Qc 1 0 = 1 / 2 ∧ NewF4.Qc (-1) 0 = 1 / 2 ∧ NewF4.Qc a 1 < NewF4.Qc 1 0 :=
  @NewF4.f5_audit_b a b u ha0 ha hb hu0 hu1

/-- Companion to Proposition C.14 `prop:f5-production-audit`: (b), the event ξ ∈ [8/5, 12/5] has
positive probability under the standard normal law. Lean: `NewF4.f5_audit_b_pos`
(`JointRootCert/NewF4.lean`). -/
theorem prop_f5_production_audit_b_pos :
      0 < (ProbabilityTheory.gaussianReal 0 1 : Set ℝ → ENNReal) (Set.Icc (8 / 5) (12 / 5)) :=
  @NewF4.f5_audit_b_pos

/-! ### `thm:minmax-complete`: Theorem O.1 (MIN-MAX winning-blocking cancellation, opposing-mixture duality, r+2 sparsity, and exact planar oracle) -/

/-- **Theorem O.1** `thm:minmax-complete`: MIN-MAX winning-blocking cancellation, opposing-mixture duality, r+2 sparsity, and exact planar oracle.

Manuscript: Let C = {m + L u : ‖u‖₂ ≤ β} be a compact ellipsoid with r_eff = rank(L), and R_C(a) =
max_{θ ∈ C} (V_θ(r) − V_θ(a)) on a finite alternating MIN-MAX DAG with winning-set families 𝒲_u
and blocking-set families ℋ_u. (a) For every rival b ≠ a and every θ, V_θ(b) − V_θ(a) = max_{W ∈
𝒲_b} max_{H ∈ ℋ_a} min_{z ∈ W, y ∈ H} (φ_z − φ_y)ᵀθ; whenever W ∩ H ≠ ∅ the inner minimum is at
most 0 for all θ, so intersecting pairs cancel out of R_C(a). (b) For every disjoint pair (W, H),
D_C(W, H) := max_{θ ∈ C} min_{z ∈ W, y ∈ H} (φ_z − φ_y)ᵀθ = min_{p ∈ Δ(W), q ∈ Δ(H)} [g_{p,q}ᵀm +
β ‖Lᵀg_{p,q}‖₂], and R_C(a) = [max_{b ≠ a} max over disjoint pairs of D_C(W, H)]_+; an optimal
opposing witness pair exists with |supp p*| + |supp q*| ≤ rank(L) + 2. (c) When d = 2 and β > 0
(for any rank of L), R_C(a) = max_{‖w‖₂ = β} r_{m+Lw}(a), and a finite candidate list 𝒦 on the
circle (a fallback point, and for every terminal pair the circle-line crossings and the stationary
points) of size at most 1 + 2M(M − 1) satisfies R_C(a) = max_{w ∈ 𝒦} r_{m+Lw}(a), without
winning-blocking enumeration; this is decidable in exact rational surd arithmetic. (d) Because
general higher-d MIN-MAX regret maximization is NP-hard, fixing a pure strategy at defender MAX
nodes under a (leaf set W_def) and at rival MIN nodes under b (leaf set H_riv) provides a sound
polynomial-time upper bound R̃_C(a) := [max_{b ≠ a} max_{z ∈ H_riv, y ∈ W_def, z ≠ y} ((φ_z −
φ_y)ᵀm + β ‖Lᵀ(φ_z − φ_y)‖₂)]_+ ≥ R_C(a).

Lean: `NewMain.minmax_wb` (`JointRootCert/NewMain.lean`). A node is a finite game tree `NewMain.GT
Z` with terminals labelled in `Z` (the unfolding of the DAG; values and the winning and blocking
families depend only on the unfolding), `GT.val f` is the value under terminal payoffs `f`, and
`GT.win`, `GT.block` are the inclusion-minimal families. The main theorem is (a), for an arbitrary
payoff vector `f` and two arbitrary nodes: the difference of values is the greatest of the inner
minima over the pairs (W, H), and an intersecting pair has inner minimum at most 0. Companions:
(b) strong duality with both optima attained and a pair of mixtures with total support at most
rank(L) + 2, for any nonempty W, H and `β ≥ 0`, in finite-dimensional inner product spaces; (b)
the regret value, attained and equal to the greatest element of {0} together with the values of
the disjoint pairs of the rivals; (c) in the plane `EuclideanSpace ℝ (Fin 2)`, with the candidate
list `NewMain.planarK`; (d) soundness of the relaxation for any pure strategies (`GT.strat`),
stated as: every `B ≥ 0` bounding the pairwise terms bounds the regret on the ellipsoid. Minimax
exchanges are proved by Hahn-Banach separation. Not formalised: decidability in exact surd
arithmetic in (c), and in (d) the NP-hardness claim (asserted in the text without proof or
citation) and the polynomial running time; these need a computation model. -/
theorem thm_minmax_complete
    {Z : Type u_1}
    [DecidableEq Z]
    (f : Z → ℝ)
    (b : NewMain.GT Z)
    (a : NewMain.GT Z) :
      IsGreatest {v | ∃ W ∈ b.win, ∃ H ∈ a.block, IsLeast {x | ∃ z ∈ W, ∃ y ∈ H, x = f z - f y} v}
          (NewMain.GT.val f b - NewMain.GT.val f a) ∧
        ∀ (W H : Finset Z), (W ∩ H).Nonempty → ∀ (v : ℝ), IsLeast {x | ∃ z ∈ W, ∃ y ∈ H, x = f z - f y} v → v ≤ 0 :=
  @NewMain.minmax_wb Z _ f b a

/-- Companion to Theorem O.1 `thm:minmax-complete`: (b), opposing-mixture strong duality with both
optima attained, and an optimal pair with total support at most rank(L) + 2. Lean:
`NewMain.minmax_opposing_duality` (`JointRootCert/NewMain.lean`). -/
theorem thm_minmax_complete_duality
    {Z : Type u_1}
    [DecidableEq Z]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {W : Finset Z}
    {H : Finset Z}
    (hW : W.Nonempty)
    (hH : H.Nonempty)
    {β : ℝ}
    (hβ : 0 ≤ β)
    (φ : Z → E)
    (m : E)
    (L : F →ₗ[ℝ] E) :
      ∃ D,
        IsGreatest ((fun θ => NewMain.pairMin (NewMain.lin φ θ) W H hW hH) '' ellipsoid m L β) D ∧
          IsLeast {v | ∃ p ∈ simplex ↥W, ∃ q ∈ simplex ↥H, v = NewMain.oppObjE φ m L β W H p q} D ∧
            ∃ p ∈ simplex ↥W,
              ∃ q ∈ simplex ↥H,
                NewMain.oppObjE φ m L β W H p q = D ∧ Finset.card {z | p z ≠ 0} + Finset.card {y | q y ≠ 0} ≤ Module.finrank ℝ ↥L.range + 2 :=
  @NewMain.minmax_opposing_duality Z _ E _ _ _ F _ _ _ W H hW hH β hβ φ m L

/-- Companion to Theorem O.1 `thm:minmax-complete`: (b), R_C(a) is attained and is the greatest of 0
and the values D_C(W, H) over disjoint winning-blocking pairs of the rivals. Lean:
`NewMain.minmax_regret_value` (`JointRootCert/NewMain.lean`). -/
theorem thm_minmax_complete_regret_value
    {Z : Type u_1}
    [DecidableEq Z]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Type u_4}
    [Fintype A]
    [Nonempty A]
    {β : ℝ}
    (hβ : 0 ≤ β)
    (φ : Z → E)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (act : A → NewMain.GT Z)
    (a : A) :
      ∃ R,
        IsGreatest ((fun θ => NewMain.rootReg act (NewMain.lin φ θ) a) '' ellipsoid m L β) R ∧
          IsGreatest
            (insert 0
              {D |
                ∃ b,
                  b ≠ a ∧
                    ∃ W ∈ (act b).win,
                      ∃ H ∈ (act a).block,
                        ∃ (hW : W.Nonempty) (hH : H.Nonempty),
                          Disjoint W H ∧
                            IsGreatest ((fun θ => NewMain.pairMin (NewMain.lin φ θ) W H hW hH) '' ellipsoid m L β) D})
            R :=
  @NewMain.minmax_regret_value Z _ E _ _ _ F _ _ _ A _ _ β hβ φ m L act a

/-- Companion to Theorem O.1 `thm:minmax-complete`: (c), the planar oracle: the regret is attained,
equals the maximum over the preimage circle and over the finite candidate list, which has at most
1 + 2M(M − 1) points on the circle. Lean: `NewMain.minmax_planar` (`JointRootCert/NewMain.lean`). -/
theorem thm_minmax_complete_planar
    {Z : Type u_1}
    {A : Type u_2}
    [Fintype A]
    [Nonempty A]
    [Fintype Z]
    [LinearOrder Z]
    (φ : Z → NewMain.E2)
    (m : NewMain.E2)
    (L : NewMain.E2 →ₗ[ℝ] NewMain.E2)
    {β : ℝ}
    (hβ : 0 < β)
    (act : A → NewMain.GT Z)
    (a : A) :
      ∃ R,
        IsGreatest ((fun θ => NewMain.rootReg act (NewMain.lin φ θ) a) '' ellipsoid m L β) R ∧
          IsGreatest
              ((fun w => NewMain.rootReg act (NewMain.lin φ (m + (L : NewMain.E2 → NewMain.E2) w)) a) '' Metric.sphere 0 β)
              R ∧
            IsGreatest
                ((fun w => NewMain.rootReg act (NewMain.lin φ (m + (L : NewMain.E2 → NewMain.E2) w)) a) ''
                  (↑(NewMain.planarK φ m L β) : Set NewMain.E2))
                R ∧
              (NewMain.planarK φ m L β).card ≤ 1 + 2 * (Fintype.card Z * (Fintype.card Z - 1)) ∧
                (↑(NewMain.planarK φ m L β) : Set NewMain.E2) ⊆ Metric.sphere 0 β :=
  @NewMain.minmax_planar Z A _ _ _ _ φ m L β hβ act a

/-- Companion to Theorem O.1 `thm:minmax-complete`: (d), the pure-strategy relaxation is a sound upper
bound on the regret throughout the ellipsoid. Lean: `NewMain.minmax_relaxation`
(`JointRootCert/NewMain.lean`). -/
theorem thm_minmax_complete_relaxation
    {Z : Type u_1}
    [DecidableEq Z]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Type u_4}
    [Fintype A]
    [Nonempty A]
    {β : ℝ}
    (φ : Z → E)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (act : A → NewMain.GT Z)
    (a : A)
    (Wdef : Finset Z)
    (hWdef : Wdef ∈ NewMain.GT.strat true (act a))
    (Hriv : A → Finset Z)
    (hHriv : ∀ (b : A), b ≠ a → Hriv b ∈ NewMain.GT.strat false (act b))
    {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ (b : A),
  b ≠ a →
    ∀ z ∈ Hriv b,
      ∀ y ∈ Wdef,
        z ≠ y → inner ℝ (φ z - φ y) m + β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) (φ z - φ y)‖ ≤ B)
    (θ : E) :
      θ ∈ ellipsoid m L β → NewMain.rootReg act (NewMain.lin φ θ) a ≤ B :=
  @NewMain.minmax_relaxation Z _ E _ _ _ F _ _ _ A _ _ β φ m L act a Wdef hWdef Hriv hHriv B hB0 hB θ

end JointRootCert.Manuscript
