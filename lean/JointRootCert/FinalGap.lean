/-
Final pass on the gap-exact chain and the C10/C11 bundles (audit round 3, section 5.2).

1. `main_gap_exact`: the main-text `thm:main-gap-exact` as one assembled theorem (safety including
   `ε = 0`, almost-sure return and `eq:main-gap-cost` when `G_sep > 0`, uniformity down to `ε = 0`
   when `Γ₀ > 0`); `main_gap_exact_bernoulli`: its hypothesis-free instance on `bernSpace`.
2. `c11_single_cost_full`: `thm:c11-single-cost` in full (first threshold integer `h_i`, the
   intermediate display `4 t_i + (8/γ_i) e_i`, the reach-tail clause).
3. `c10_completion_all`, `c10_completion_first`: `thm:c10-completion` without `ε ≤ 1` and with
   the first `j₀` (`exists_first_thr`).
4. The bridge from the sequential adaptive experiment to the table of potential observations:
   `SeqExp`, `SeqVar`, `Sched`, `seqTab`, `seq_epochContract`, `seq_epochCostContract`,
   `main_gap_exact_seq`, `Faithful`, `executed_count`; sequential environments
   (`seqExp_of_potential`, `bern_seqExp`, `toy_seq`); independent arms (`streamTab`,
   `stream_contracts`, `main_gap_exact_streams`).
5. Compiled joint-satisfiability instances of the hypothesis bundles of
   `CloseC10.c10_completion`, `c10_completion_hoeffding`, `c10_safety_policy` (namespace
   `InstC10`) and `CloseC10.c11_safety_policy` (namespace `InstC11`), on independent Bernoulli
   tables.
-/
import JointRootCert.CloseGap

universe u

namespace JointRootCert.FinalGap

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

/-! ## The first threshold integer (`eq:c10-j0`, `eq:c11-single-threshold`) -/

section Threshold

/-- `j0` is **the first** integer `≥ 1` with `2^{j0} ≥ D max {A0 + 3 j0 log 2, L}`
(`eq:c10-j0` with `L = 2 log (4K)`, `eq:c11-single-threshold` with `L = 2 log 3`). -/
def IsFirstThr (D A0 L : ℝ) (j0 : ℕ) : Prop :=
  1 ≤ j0 ∧ D * max (A0 + 3 * j0 * Real.log 2) L ≤ 2 ^ j0 ∧
    ∀ j : ℕ, 1 ≤ j → D * max (A0 + 3 * j * Real.log 2) L ≤ 2 ^ j → j0 ≤ j

/-- Some integer `≥ 1` satisfies the threshold inequality, for every `D > 0`, `A0`, `L`
(exponential growth beats the linear bound). -/
lemma exists_thr {D : ℝ} (hD : 0 < D) (A0 L : ℝ) :
    ∃ j0 : ℕ, 1 ≤ j0 ∧ D * max (A0 + 3 * j0 * Real.log 2) L ≤ 2 ^ j0 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max (D * (|A0| + 6)) (D * |L|)) 1)
    (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ (k + 1) := ⟨_, rfl⟩
  have hxk : (2 : ℝ) ^ k ≤ x := by
    rw [hx]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  have h1 : 1 ≤ x := le_trans (le_max_right _ _) (hk.le.trans hxk)
  have h2 : D * (|A0| + 6) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hk.le.trans hxk)
  have h3 : D * |L| ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hk.le.trans hxk)
  have hkx : ((k + 1 : ℕ) : ℝ) ≤ x := by
    rw [hx]
    exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpow : (2 : ℝ) ^ (2 * (k + 1)) = x * x := by rw [hx, ← pow_add]; congr 1; ring
  refine ⟨2 * (k + 1), by omega, ?_⟩
  rw [hpow]
  have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have habs : 0 ≤ |A0| := abs_nonneg A0
  have ha : A0 + 3 * ((2 * (k + 1) : ℕ) : ℝ) * Real.log 2 ≤ (|A0| + 6) * x := by
    have e : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    have h4 : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ x * 1 := mul_le_mul hkx hl2 hl0 (by linarith)
    have h5 : A0 ≤ |A0| * x := by
      have := le_abs_self A0
      nlinarith
    nlinarith
  have hb : L ≤ |L| := le_abs_self L
  rcases le_total (A0 + 3 * ((2 * (k + 1) : ℕ) : ℝ) * Real.log 2) L with hc | hc
  · rw [max_eq_right hc]
    have : D * L ≤ D * |L| := mul_le_mul_of_nonneg_left hb hD.le
    nlinarith
  · rw [max_eq_left hc]
    have : D * (A0 + 3 * ((2 * (k + 1) : ℕ) : ℝ) * Real.log 2) ≤ D * ((|A0| + 6) * x) :=
      mul_le_mul_of_nonneg_left ha hD.le
    nlinarith

/-- **Existence of the first threshold integer** `j_0` of `eq:c10-j0` (and `h_i` of
`eq:c11-single-threshold`): for every `D > 0` there is a first integer `≥ 1` with
`2^{j_0} ≥ D max {A_0 + 3 j_0 log 2, L}`. -/
theorem exists_first_thr {D : ℝ} (hD : 0 < D) (A0 L : ℝ) : ∃ j0 : ℕ, IsFirstThr D A0 L j0 := by
  classical
  have hex := exists_thr hD A0 L
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj hj' => Nat.find_min' hex ⟨hj, hj'⟩⟩

/-- The first threshold integer is unique. -/
lemma IsFirstThr.unique {D A0 L : ℝ} {j j' : ℕ} (h : IsFirstThr D A0 L j)
    (h' : IsFirstThr D A0 L j') : j = j' :=
  le_antisymm (h.2.2 j' h'.1 h'.2.1) (h'.2.2 j h.1 h.2.1)

end Threshold

/-! ## `thm:c10-completion` without `ε ≤ 1` and with the first `j₀` -/

section C10

open JointRootCert.NewDF JointRootCert.NewC10 JointRootCert.CloseC10

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `ε > 1` the Hoeffding scale is the smaller one: `D_H = 32K/ε² ≤ D_E`. -/
lemma DH_le_DE_of_one_lt {ε s Kc : ℝ} (hε : 1 < ε) (hs : 0 ≤ s) (hK : 0 ≤ Kc) :
    32 * Kc / ε ^ 2 ≤ Kc * (800 * s / ε ^ 2 + 32 / ε) := by
  have hε0 : 0 < ε := by linarith
  have h1 : 32 / ε ^ 2 ≤ 32 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε0]
    nlinarith
  have h2 : 0 ≤ 800 * s / ε ^ 2 := by positivity
  calc 32 * Kc / ε ^ 2 = Kc * (32 / ε ^ 2) := by ring
    _ ≤ Kc * (800 * s / ε ^ 2 + 32 / ε) := mul_le_mul_of_nonneg_left (by linarith) hK

/-- **`thm:c10-completion`, with no hypothesis `ε ≤ 1`.**  Same statement as
`CloseC10.c10_completion` (any `j₀ ≥ 1` satisfying `eq:c10-j0`), for every `ε > 0`: for
`ε ≤ 1` it is `CloseC10.c10_completion`; for `ε > 1` one has `D_H ≤ D_E`
(`DH_le_DE_of_one_lt`), so `D = D_H` and the variance-sensitive branch is never taken
(`CloseC10.c10_completion_hoeffding`). -/
theorem c10_completion_all [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ s : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
    (Pf : ℕ → Filtration ℕ m0) (Yp : ℕ → ℕ → Ω → ℝ) (Ip : ℕ → Ω → ℕ → ι) (Np : ℕ → Ω → ℕ)
    (hCp : ∀ j, Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hvarp : ∀ j t, μ[fun ω => (Yp j t ω - θ (Ip j ω t)) ^ 2 | Pf j t] ≤ᵐ[μ] fun _ => s)
    (hNp : ∀ j ω i, (2 : ℝ) ^ j / (Fintype.card ι : ℝ) ≤ (cnt (Ip j ω) (Np j ω) i : ℝ))
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hvar : ∀ j t, μ[fun ω => (Y j t ω - θ (I j ω t)) ^ 2 | ℱ j t] ≤ᵐ[μ] fun _ => s)
    (hpil : ∀ j i, Measurable[ℱ j 0] fun ω => ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ j ω z, z ∉ supp (act j ω) → ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i
      * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      0 < w j ω i ∧ (2 : ℝ) ^ j * w j ω i ≤ (cnt (I j ω) (N j ω) i : ℝ))
    (hscore : ∀ j ω z, z ∉ supp (act j ω) → cscore (NewDF.contrast (p j ω z) z) (w j ω)
      (ε - ∑ i, NewDF.contrast (p j ω z) z i * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
        ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2)
    (hrange : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      |NewDF.contrast (p j ω z) z i| / (w j ω i *
        (ε - ∑ x, NewDF.contrast (p j ω z) z x * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) x))
        ≤ (Fintype.card ι : ℝ) / ε)
    (hNz : ∀ j ω z, z ∉ supp (act j ω) → (cnt (I j ω) (N j ω) z : ℝ) ≤ 2 ^ j)
    (reach : ℕ → Set Ω) (hreachp : ∀ j, MeasurableSet[Pf j 0] (reach j))
    (hreachv : ∀ j, MeasurableSet[ℱ j 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ j : ℕ, Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) ≤ T j)
    (hT2 : ∀ j : ℕ, T j ≤ Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) + 1)
    (hfail : ∀ j, reach (j + 1) ⊆ reach j ∩
      {ω | ¬ Accept10 supp ε (T j) j (act j ω) (p j ω)
        (ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) (I j ω) (N j ω) (fun t => Y j t ω)})
    (hcost : ∀ j ω, ((Np j ω : ℝ) + (N j ω : ℝ)) ≤ 2 * 2 ^ j + 2 * (Fintype.card ι : ℝ))
    {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {j0 : ℕ} (hj0 : 1 ≤ j0) {D : ℝ}
    (hDdef : D = min (32 * (Fintype.card ι : ℝ) / ε ^ 2)
      ((Fintype.card ι : ℝ) * (800 * s / ε ^ 2 + 32 / ε)))
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * j0 * Real.log 2)
          (2 * Real.log (4 * (Fintype.card ι : ℝ))) ≤ 2 ^ j0) :
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        Accept10 supp ε (T j) j (act j ω) (p j ω)
          (ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) (I j ω) (N j ω) (fun t => Y j t ω)})
      ≤ ENNReal.ofReal δ ∧
    μ (⋂ j, reach j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))
          / (1 / (2 * D) * 2 ^ j0)) ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (Fintype.card ι : ℝ) * (j0 + 1)
          + (8 / (1 / (2 * D)) + 4 * (Fintype.card ι : ℝ) / (1 / (2 * D) * 2 ^ j0))
            * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      μ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (Fintype.card ι : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach i).indicator
              (fun ω => ENNReal.ofReal ((Np i ω : ℝ) + (N i ω : ℝ))) ω}
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j)))
    := by
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact c10_completion (μ := μ) supp hθ hε hε1 hδ0 hδ1 hs Pf Yp Ip Np hCp hvarp hNp ℱ Y I N hC
      hvar hpil act hact p hp hmix w hgate hw hscore hrange hNz reach hreachp hreachv T hT1 hT2
      hfail hcost hNinit hj0 hDdef hj0'
  · exact c10_completion_hoeffding (μ := μ) supp hθ hε hδ0 hδ1 Pf Yp Ip Np hCp hNp ℱ Y I N hC hpil
      act hact p hp hmix w hgate hw hscore reach hreachp hreachv T hT1 hT2 hfail hcost hNinit hj0
      (hDdef.trans (min_eq_left (DH_le_DE_of_one_lt hε1 hs (Nat.cast_nonneg _)))) hj0'

/-- **`thm:c10-completion` as written: "let `j₀ ≥ 1` be the first integer satisfying
`eq:c10-j0`".**  Under the hypotheses of `c10_completion_all` (no `ε ≤ 1`), the first integer
`j₀ ≥ 1` with `2^{j₀} ≥ D max {A₀ + 3 j₀ log 2, 2 log (4K)}`, `D = min {D_H, D_E}`,
`A₀ = log (4/δ) + 1`, exists (`exists_first_thr`; it is unique, `IsFirstThr.unique`), and with
this `j₀`: safety, almost-sure return, `eq:c10-epochs`, `eq:c10-total`, `eq:c10-tail`. -/
theorem c10_completion_first [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ s : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
    (Pf : ℕ → Filtration ℕ m0) (Yp : ℕ → ℕ → Ω → ℝ) (Ip : ℕ → Ω → ℕ → ι) (Np : ℕ → Ω → ℕ)
    (hCp : ∀ j, Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hvarp : ∀ j t, μ[fun ω => (Yp j t ω - θ (Ip j ω t)) ^ 2 | Pf j t] ≤ᵐ[μ] fun _ => s)
    (hNp : ∀ j ω i, (2 : ℝ) ^ j / (Fintype.card ι : ℝ) ≤ (cnt (Ip j ω) (Np j ω) i : ℝ))
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (hvar : ∀ j t, μ[fun ω => (Y j t ω - θ (I j ω t)) ^ 2 | ℱ j t] ≤ᵐ[μ] fun _ => s)
    (hpil : ∀ j i, Measurable[ℱ j 0] fun ω => ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z))
    (w : ℕ → Ω → ι → ℝ)
    (hgate : ∀ j ω z, z ∉ supp (act j ω) → ε / 2 ≤ ε - ∑ i, NewDF.contrast (p j ω z) z i
      * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
    (hw : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      0 < w j ω i ∧ (2 : ℝ) ^ j * w j ω i ≤ (cnt (I j ω) (N j ω) i : ℝ))
    (hscore : ∀ j ω z, z ∉ supp (act j ω) → cscore (NewDF.contrast (p j ω z) z) (w j ω)
      (ε - ∑ i, NewDF.contrast (p j ω z) z i * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) i)
        ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2)
    (hrange : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      |NewDF.contrast (p j ω z) z i| / (w j ω i *
        (ε - ∑ x, NewDF.contrast (p j ω z) z x * ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω) x))
        ≤ (Fintype.card ι : ℝ) / ε)
    (hNz : ∀ j ω z, z ∉ supp (act j ω) → (cnt (I j ω) (N j ω) z : ℝ) ≤ 2 ^ j)
    (reach : ℕ → Set Ω) (hreachp : ∀ j, MeasurableSet[Pf j 0] (reach j))
    (hreachv : ∀ j, MeasurableSet[ℱ j 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ j : ℕ, Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) ≤ T j)
    (hT2 : ∀ j : ℕ, T j ≤ Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) + 1)
    (hfail : ∀ j, reach (j + 1) ⊆ reach j ∩
      {ω | ¬ Accept10 supp ε (T j) j (act j ω) (p j ω)
        (ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) (I j ω) (N j ω) (fun t => Y j t ω)})
    (hcost : ∀ j ω, ((Np j ω : ℝ) + (N j ω : ℝ)) ≤ 2 * 2 ^ j + 2 * (Fintype.card ι : ℝ))
    {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {D : ℝ}
    (hDdef : D = min (32 * (Fintype.card ι : ℝ) / ε ^ 2)
      ((Fintype.card ι : ℝ) * (800 * s / ε ^ 2 + 32 / ε))) :
    ∃ j0 : ℕ, IsFirstThr D (Real.log (4 / δ) + 1) (2 * Real.log (4 * (Fintype.card ι : ℝ))) j0 ∧
     (
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        Accept10 supp ε (T j) j (act j ω) (p j ω)
          (ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) (I j ω) (N j ω) (fun t => Y j t ω)})
      ≤ ENNReal.ofReal δ ∧
    μ (⋂ j, reach j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))
          / (1 / (2 * D) * 2 ^ j0)) ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal ((Np j ω : ℝ) + (N j ω : ℝ))) ω) ∂μ
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (Fintype.card ι : ℝ) * (j0 + 1)
          + (8 / (1 / (2 * D)) + 4 * (Fintype.card ι : ℝ) / (1 / (2 * D) * 2 ^ j0))
            * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      μ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (Fintype.card ι : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach i).indicator
              (fun ω => ENNReal.ofReal ((Np i ω : ℝ) + (N i ω : ℝ))) ω}
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j)))
     ) := by
  have hK1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 0 < D := by
    rw [hDdef]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨j0, hfirst⟩ := exists_first_thr hD (Real.log (4 / δ) + 1)
    (2 * Real.log (4 * (Fintype.card ι : ℝ)))
  exact ⟨j0, hfirst, c10_completion_all (μ := μ) supp hθ hε hδ0 hδ1 hs Pf Yp Ip Np hCp hvarp hNp
    ℱ Y I N hC hvar hpil act hact p hp hmix w hgate hw hscore hrange hNz reach hreachp hreachv T
    hT1 hT2 hfail hcost hNinit hfirst.1 hDdef hfirst.2.1⟩

end C10

/-! ## `thm:c11-single-cost` in full: the intermediate display and the reach tail -/

section C11

open JointRootCert.NewDF JointRootCert.NewC10 JointRootCert.CloseC10

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **`thm:c11-single-cost` (Cost of adaptive coordinate precision), as written in full.**

Setting of `CloseC10.c11_single_cost` (one call of `Estimate(i, r, η)`; calibration and
evaluation blocks of `2^ℓ` observations in `[0,1]` with conditional mean `θ` and conditional
variance at most `s`; `stop` the first stage with `R_ℓ ≤ r`; `H` any event of the entry
history).  With `D_i = Dr s r` (`eq:c11-D`), `γ_i = 1/(2 D_i)`, `A(η) = log (8/η) + 1`, the
**first** integer `h_i ≥ 1` with `2^{h_i} ≥ D_i max {A(η) + 3 h_i log 2, 2 log 3}`
(`eq:c11-single-threshold`) exists, and with `t_i = 2^{h_i}`, `e_i = e^{-γ_i t_i / 2}`:
(1) `E[N; H] ≤ (4 t_i + (8/γ_i) e_i) P(H)` — the intermediate display of
`eq:c11-single-cost`, conditional on every entry history;
(2) `4 t_i + (8/γ_i) e_i ≤ B_i(η)` (`eq:c11-B`);
(3) for `ℓ ≥ h_i`, `P(stage ℓ+1 is reached; H) ≤ e^{-γ_i 2^ℓ} P(H)` — the reach-tail clause.

Clauses (1) and (3) were derived inside the proof of `CloseC10.c11_single_cost` (for a
threshold integer that need not be the first); here they are exported for the first one, by
the same steps: the stage-failure bound (`CloseC10.c11_stage_fail_E` on the branch `D_E`, the
deterministic Hoeffding radius on the branch `D_H`), `reach_of_fail`, `reach_cost_bound`; (2)
is `closed_threshold` plus minimality of `h_i`.  Together with `CloseC10.c11_single_cost`
(`E[N; H] ≤ B_i(η) P(H)`, implied by (1) and (2)) this is the theorem as written. -/
theorem c11_single_cost_full [IsProbabilityMeasure μ]
    (𝒞 ℱ : ℕ → Filtration ℕ m0) (Yc Ye : ℕ → ℕ → Ω → ℝ) (θ s r η : ℝ) (T : ℕ → ℝ)
    (stop : Ω → ℕ) (H : Set Ω)
    (hr : 0 < r) (hr16 : r ≤ 1 / 16) (hη : 0 < η) (hη1 : η < 1) (hs : 0 ≤ s) (_hs4 : s ≤ 1 / 4)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hT : ∀ ℓ : ℕ, Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) ≤ T ℓ ∧
      T ℓ ≤ Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) + 1)
    (hYcm : ∀ ℓ t, Measurable[𝒞 ℓ (t + 1)] (Yc ℓ t))
    (hYc : ∀ ℓ t ω, Yc ℓ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hcmean : ∀ ℓ t, μ[Yc ℓ t | 𝒞 ℓ t] =ᵐ[μ] fun _ => θ)
    (hcvar : ∀ ℓ t, μ[fun ω => (Yc ℓ t ω - θ) ^ 2 | 𝒞 ℓ t] ≤ᵐ[μ] fun _ => s)
    (hle : ∀ ℓ t, 𝒞 ℓ t ≤ ℱ ℓ 0)
    (hYem : ∀ ℓ t, Measurable[ℱ ℓ (t + 1)] (Ye ℓ t))
    (hYe : ∀ ℓ t ω, Ye ℓ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hemean : ∀ ℓ t, μ[Ye ℓ t | ℱ ℓ t] =ᵐ[μ] fun _ => θ)
    (hevar : ∀ ℓ t, μ[fun ω => (Ye ℓ t ω - θ) ^ 2 | ℱ ℓ t] ≤ᵐ[μ] fun _ => s)
    (hH : ∀ ℓ, MeasurableSet[𝒞 ℓ 0] H)
    (hstop : (∀ ω, stageR (Ye (stop ω)) (stageMean (Yc (stop ω)) (stop ω)) (T (stop ω))
        (stop ω) ω ≤ r) ∧
      ∀ ω ℓ, ℓ < stop ω → r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω) :
    ∃ hi : ℕ, IsFirstThr (Dr s r) (Real.log (8 / η) + 1) (2 * Real.log 3) hi ∧
      ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (4 * 2 ^ hi + 8 / (1 / (2 * Dr s r)) *
          Real.exp (-(1 / (2 * Dr s r) * 2 ^ hi) / 2)) * μ H ∧
      4 * 2 ^ hi + 8 / (1 / (2 * Dr s r)) * Real.exp (-(1 / (2 * Dr s r) * 2 ^ hi) / 2)
        ≤ Br η s r ∧
      ∀ ℓ, hi ≤ ℓ → μ (H ∩ {ω | ℓ + 1 ≤ stop ω}) ≤
        ENNReal.ofReal (Real.exp (-(1 / (2 * Dr s r) * 2 ^ ℓ))) * μ H := by
  have hHm : MeasurableSet[m0] H := (𝒞 0).le 0 _ (hH 0)
  have hD128 := Dr_ge hs hr hr16
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Dr s r := ⟨_, rfl⟩
  have hBr : Br η s r = 128 * D * (Real.log (8 / η) + 1 + 2 * Real.log 3 +
      3 * Real.log (32 * D) + 6) + 16 * D := by rw [hDdef]; rfl
  rw [← hDdef] at hD128 ⊢
  have hD : 0 < D := by linarith
  have hA0 : 0 ≤ Real.log (8 / η) + 1 := by
    have : 0 ≤ Real.log (8 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    linarith
  obtain ⟨hi, hfirst⟩ := exists_first_thr hD (Real.log (8 / η) + 1) (2 * Real.log 3)
  obtain ⟨hj01, hthr, hmin⟩ := hfirst
  obtain ⟨j0, hj0a, hj0b, hup⟩ := closed_threshold (D := D) (A0 := Real.log (8 / η) + 1)
    (by linarith) hA0
  have hle0 : hi ≤ j0 := hmin j0 hj0a hj0b
  have hup' : (2 : ℝ) ^ hi ≤ 32 * D * (Real.log (8 / η) + 1 + 2 * Real.log 3 +
      3 * Real.log (32 * D) + 6) :=
    (pow_le_pow_right₀ (by norm_num) hle0).trans hup
  have hbound : 4 * 2 ^ hi + 8 / (1 / (2 * D)) * Real.exp (-(1 / (2 * D) * 2 ^ hi) / 2)
      ≤ Br η s r := by
    have he : Real.exp (-(1 / (2 * D) * 2 ^ hi) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 1 / (2 * D) * (2 : ℝ) ^ hi := by positivity
      linarith
    have e1 : 8 / (1 / (2 * D)) = 16 * D := by field_simp; ring
    have h16 : 16 * D * Real.exp (-(1 / (2 * D) * 2 ^ hi) / 2) ≤ 16 * D * 1 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    rw [hBr, e1]
    linarith
  by_cases hμH : μ H = 0
  · refine ⟨hi, ⟨hj01, hthr, hmin⟩, ?_, hbound, fun ℓ _ => ?_⟩
    · rw [setLIntegral_measure_zero _ _ hμH, hμH, mul_zero]
    · rw [measure_mono_null Set.inter_subset_left hμH, hμH, mul_zero]
  have hT1 : ∀ ℓ : ℕ, 1 ≤ T ℓ := by
    intro ℓ
    refine le_trans ?_ (hT ℓ).1
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have h4 : (4 : ℝ) ≤ 2 * ((ℓ : ℝ) + 2) / (η / ((ℓ + 1) * (ℓ + 2))) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : 4 * (η / (((ℓ : ℝ) + 1) * (ℓ + 2))) ≤ 4 * (1 / (1 * 2)) := by
        gcongr <;> linarith
      linarith
    linarith [Real.exp_one_lt_d9]
  have hstage : ∀ ℓ : ℕ, D * T ℓ ≤ 2 ^ ℓ →
      μ (H ∩ {ω | r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω}) ≤
        ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) * μ H := by
    intro ℓ hℓ
    rcases le_total (1 / (2 * r ^ 2)) (128 * (s / r ^ 2 + 1 / r)) with hcase | hcase
    · have hDH : D = 1 / (2 * r ^ 2) := hDdef.trans (min_eq_left hcase)
      have hempty : H ∩ {ω | r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro ω ⟨-, hω⟩
        have hω' : r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω := hω
        have hRH : RH (1 / 2 ^ ℓ) (T ℓ) ≤ r := by
          unfold RH
          rw [Real.sqrt_le_iff]
          refine ⟨hr.le, ?_⟩
          have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
          rw [hDH, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hℓ
          rw [div_le_iff₀ (by norm_num), one_div, inv_mul_le_iff₀ h2]
          linarith
        have : stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω ≤ RH (1 / 2 ^ ℓ) (T ℓ) :=
          min_le_left _ _
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · have hDE : D = 128 * (s / r ^ 2 + 1 / r) := hDdef.trans (min_eq_right hcase)
      have h := c11_stage_fail_E (μ := μ) (𝒞 ℓ) (ℱ ℓ) (T := T ℓ) ℓ hr hr16 hs hθ (hT1 ℓ)
        (by rw [← hDE]; exact hℓ) (hYcm ℓ) (hYc ℓ) (hcmean ℓ) (hcvar ℓ) (hle ℓ) (hYem ℓ)
        (hYe ℓ) (hemean ℓ) (hevar ℓ) (hH ℓ)
      rw [← hDE] at h
      exact h
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ H) :=
    ProbabilityTheory.cond_isProbabilityMeasure hμH
  obtain ⟨P, hPdef⟩ : ∃ P : Measure Ω, P = ProbabilityTheory.cond μ H := ⟨_, rfl⟩
  have : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  have hμtop : μ H ≠ ∞ := measure_ne_top μ H
  obtain ⟨Rr, hRdef⟩ : ∃ Rr : ℕ → Set Ω, Rr = fun ℓ => toMeasurable P {ω | ℓ ≤ stop ω} :=
    ⟨_, rfl⟩
  have hRm : ∀ ℓ, MeasurableSet (Rr ℓ) := fun ℓ => by
    rw [hRdef]; exact measurableSet_toMeasurable _ _
  have hRP : ∀ ℓ, P (Rr ℓ) = (μ H)⁻¹ * μ (H ∩ {ω | ℓ ≤ stop ω}) := fun ℓ => by
    rw [hRdef]
    show P (toMeasurable P {ω | ℓ ≤ stop ω}) = _
    rw [measure_toMeasurable, hPdef, ProbabilityTheory.cond_apply hHm]
  have hfailP : ∀ ℓ : ℕ, D * T ℓ ≤ 2 ^ ℓ →
      P (Rr (ℓ + 1)) ≤ ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) := by
    intro ℓ hℓ
    rw [hRP]
    calc (μ H)⁻¹ * μ (H ∩ {ω | ℓ + 1 ≤ stop ω})
        ≤ (μ H)⁻¹ * μ (H ∩ {ω | r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω}) :=
          mul_le_mul' le_rfl (measure_mono (Set.inter_subset_inter_right _
            fun ω hω => hstop.2 ω ℓ (Nat.lt_of_succ_le hω)))
      _ ≤ (μ H)⁻¹ * (ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) * μ H) :=
          mul_le_mul' le_rfl (hstage ℓ hℓ)
      _ = ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hμH hμtop, mul_one]
  have hq := reach_of_fail (μ := P) (reach := Rr) (Cf := 3) (by norm_num) hD hA0
    (fun ℓ => c11_T_linear hη ℓ (hT ℓ).2) hfailP hj01 hthr
  refine ⟨hi, ⟨hj01, hthr, hmin⟩, ?_, hbound, ?_⟩
  · -- (1) the intermediate display
    have hτ : ∀ ω, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ≤
        ∑' ℓ : ℕ, (Rr ℓ).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ ℓ + 0)) ω := by
      intro ω
      have e : ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) =
          ∑ ℓ ∈ range (stop ω + 1),
            (Rr ℓ).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ ℓ + 0)) ω := by
        rw [Nat.cast_sum]
        refine sum_congr rfl fun ℓ hℓ => ?_
        have hmem : ω ∈ Rr ℓ := by
          rw [hRdef]
          exact subset_toMeasurable _ _ (Nat.lt_succ_iff.mp (mem_range.mp hℓ))
        rw [Set.indicator_of_mem hmem, add_zero, ← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [e]
      exact sum_le_tsum _
    have hcost := reach_cost_bound P Rr hRm hi (γ := 1 / (2 * D)) (A := 2) (C := 0)
      (by positivity) (by norm_num) le_rfl
      (fun j hj => hq j hj) (fun ω => ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞)) hτ
    have hexpr : 2 * 2 * 2 ^ hi + 0 * ((hi : ℝ) + 1) +
        (4 * 2 / (1 / (2 * D)) + 2 * 0 / (1 / (2 * D) * 2 ^ hi)) *
          Real.exp (-(1 / (2 * D) * 2 ^ hi) / 2) =
        4 * 2 ^ hi + 8 / (1 / (2 * D)) * Real.exp (-(1 / (2 * D) * 2 ^ hi) / 2) := by
      ring
    have hint : ∫⁻ ω, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂P =
        (μ H)⁻¹ * ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ := by
      rw [hPdef, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [hint, hexpr] at hcost
    calc ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ
        = μ H * ((μ H)⁻¹ *
            ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hμH hμtop, one_mul]
      _ ≤ μ H * ENNReal.ofReal (4 * 2 ^ hi + 8 / (1 / (2 * D)) *
            Real.exp (-(1 / (2 * D) * 2 ^ hi) / 2)) := mul_le_mul' le_rfl hcost
      _ = _ := mul_comm _ _
  · -- (3) the reach tail
    intro ℓ hℓ
    have h := hq ℓ hℓ
    rw [hRP] at h
    calc μ (H ∩ {ω | ℓ + 1 ≤ stop ω})
        = μ H * ((μ H)⁻¹ * μ (H ∩ {ω | ℓ + 1 ≤ stop ω})) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hμH hμtop, one_mul]
      _ ≤ μ H * ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ ℓ))) := mul_le_mul' le_rfl h
      _ = _ := mul_comm _ _

end C11

/-! ## The main-text theorem `thm:main-gap-exact` as one statement -/

section MainGap

open JointRootCert.NewC12 JointRootCert.NewC10 JointRootCert.CloseC12

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
variable {μ : Measure Ω} {θ s : Fin K → ℝ} {Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
  {ℱ 𝒞 : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0}

/-- **`thm:main-gap-exact` (Variance-sensitive exact certification), one assembled statement.**

Setting: `K ≥ 2` terminals (`M` in the main text), a known support family `F` with pool `𝒜₀`
and fallback, `0 ≤ ε ≤ 1/4`, `0 < δ < 1/2`, observations in `[0,1]` with fixed conditional
means `θ_i` and conditional variance bounds `s_i ≤ 1/4` (the observation contracts
`EpochContract`, `EpochCostContract` of `CloseC12`), the restarted precision policy calling the
concrete routine `Estimate(i, r_m, η_h)` with admissible budgets, and an initial cost
`N_init ≥ 0`.  `Gsep = max{ε, Γ₀}`, `gI i = d_i = max{G_sep, Δ_i}`.  Then:

1. **`δ`-safe, including `ε = 0`**: the probability that at some reached decision round of some
   entered epoch an `ε`-incorrect action passes the test (in particular, that an incorrect
   action is ever returned) is at most `δ/15 < δ`;
2. at `ε = 0`, except with probability `δ/15` every action that can pass retains a global
   maximiser (exact certification need not resolve retained ties);
3. **if `G_sep > 0`, the policy returns almost surely** (the event that every epoch is entered
   is null) **and `eq:main-gap-cost` holds**:
   `E τ ≤ N_init + C ∑_i (s_i/d_i² + 1/d_i)(1 + log(d_i/G_sep))(log(K/δ) + log(1/G_sep))`,
   `C = 3·36480·32768` (note `log(K/δ) + log(1/G) = log(K/(δ G))`);
4. **if `Γ₀ > 0` the bound is uniform down to `ε = 0`**: for every `0 ≤ ε ≤ Γ₀` the same
   bound holds with `G_sep = Γ₀` and `d_i = max{Γ₀, Δ_i}`, an expression not containing `ε`.

The policy's inputs are `ε`, `δ`, `K` and the family only (no gap, no variance bound).
Composition: (1) `CloseC12.c13_safe_concrete`, (2) `CloseC12.c13_exact_zero_concrete`,
(3) `CloseC12.c13_complete_concrete` and `CloseGap.c13_total_order`, (4) the same with
`NewC12.gaps_exact`.  `τ` charges the initial observations and every observation of every
entered call of every entered epoch (calibration, evaluation, failed epochs). -/
theorem main_gap_exact [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : EpochContract μ θ Yev Ycal ℱ) (hKc : EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    (μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧ δ / 15 < δ) ∧
    (ε = 0 →
      μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ ∃ y ∈ F.S a, θ y = thetaStar θ}
      ≤ ENNReal.ofReal (δ / 15)) ∧
    (0 < Gsep F ε θ →
      μ (⋂ h, EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) = 0 ∧
      ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
        ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
          ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
            (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
            (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)))) ∧
    (0 < Gam0 F θ → ε ≤ Gam0 F θ →
      ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
        ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
          ∑ i, (s i / max (Gam0 F θ) (gapD θ i) ^ 2 + 1 / max (Gam0 F θ) (gapD θ i)) *
            (1 + Real.log (max (Gam0 F θ) (gapD θ i) / Gam0 F θ)) *
            (Real.log (K / δ) + Real.log (1 / Gam0 F θ)))) := by
  have hδ1 : δ ≤ 1 := by linarith
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨hsafe, -, hlt, -⟩ := c13_safe_concrete F ε hδ hδ1 hθ hC hT
  refine ⟨⟨hsafe, hlt⟩, ?_, ?_, ?_⟩
  · intro h0
    subst h0
    exact c13_exact_zero_concrete F hδ hδ1 hθ hC hT
  · intro hG0
    exact ⟨(c13_complete_concrete F hδ hδ1 hε hG0 hθ hC hT).2.1,
      CloseGap.c13_total_order F hK2 hδ hδ2 hε hε1 hG0 hθ hs hC hKc hT hNi⟩
  · intro hΓ hεΓ
    obtain ⟨hG, hg⟩ := gaps_exact F θ hεΓ
    have hG0 : 0 < Gsep F ε θ := by rw [hG]; exact hΓ
    have h := CloseGap.c13_total_order F hK2 hδ hδ2 hε hε1 hG0 hθ hs hC hKc hT hNi
    simp only [hG, hg] at h
    exact h

/-- **`thm:main-gap-exact` on an explicit probability space, with no hypothesis on the
observations**: the four clauses of `main_gap_exact` for the restarted policy on the product
space of independent Bernoulli(`θ_i`) observations (`CloseC12.bernSpace`), with the canonical
budgets `Tstd` and `s_i = θ_i (1 - θ_i)`.  The only hypotheses are the parameter ranges. -/
theorem main_gap_exact_bernoulli (F : Family K α) (hK2 : 2 ≤ K) {θ : Fin K → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    let Yev := evOf (bernObs (K := K))
    let Ycal := calOf (bernObs (K := K))
    let T : ℕ → ℕ → ℝ := fun h => Tstd (etaE K δ h)
    let s : Fin K → ℝ := fun i => θ i * (1 - θ i)
    (bernSpace θ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧ δ / 15 < δ) ∧
    (ε = 0 →
      bernSpace θ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ ∃ y ∈ F.S a, θ y = thetaStar θ}
      ≤ ENNReal.ofReal (δ / 15)) ∧
    (0 < Gsep F ε θ →
      bernSpace θ (⋂ h, EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) = 0 ∧
      ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂(bernSpace θ) ≤
        ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
          ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
            (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
            (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)))) ∧
    (0 < Gam0 F θ → ε ≤ Gam0 F θ →
      ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂(bernSpace θ) ≤
        ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
          ∑ i, (s i / max (Gam0 F θ) (gapD θ i) ^ 2 + 1 / max (Gam0 F θ) (gapD θ i)) *
            (1 + Real.log (max (Gam0 F θ) (gapD θ i) / Gam0 F θ)) *
            (Real.log (K / δ) + Real.log (1 / Gam0 F θ)))) :=
  main_gap_exact F hK2 hε hε4 hδ hδ2 hθ (bern_var_range hθ) (bern_epochContract hθ)
    (bern_epochCostContract hθ) (fun h => tok_std (etaE K δ h)) hNi

end MainGap

/-! ## From the sequential adaptive experiment to the table of potential observations

The theorems of `CloseC12` (and `main_gap_exact`) are stated for a *table* of potential
observations indexed by slots `(b, h, i, m, ℓ, t)`.  The manuscript's experiment is
*sequential*: at global step `n = 0, 1, 2, …` the policy picks a coordinate `I_n` from the past
and receives a response `Y_n ∈ [0,1]` whose conditional mean given the past is `θ_{I_n}`
(`eq:c9-model`), with conditional variance at most `s_{I_n}` for the cost results.

* `SeqExp`, `SeqVar`: the sequential experiment (martingale contract; no independence);
  `seqExp_of_potential`, `seqVar_of_potential`: it holds for any predictable coordinate rule on
  a potential-outcome environment `R n i`; `bern_seqExp`: such an environment on `bernSpace`.
* `Sched`: a schedule assigns to every slot `σ` the (stopping) time `τ σ ∈ ℕ ∪ {∞}` at which the
  sequential run executes it (`∞`: never), the coordinate pulled at that time being the slot's
  coordinate, and the run respecting the order in which the policy issues its requests
  (within a block; calibration before evaluation; rounds; epochs).
* `seqTab`: the table read off the run: slot `σ` holds the response `Y_{τ σ}` if the slot is
  executed, and the constant `θ_i` otherwise (padding of unexecuted slots; a constant has the
  right conditional mean and zero conditional variance).
* `seq_epochContract`, `seq_epochCostContract`: **the table satisfies the contracts of
  `CloseC12`**, with the stopped σ-fields `𝒢_{τ σ}` as filtrations (`evF`, `calF`).
* `main_gap_exact_seq`: hence `thm:main-gap-exact` (and every `c12`/`c13` theorem) holds for
  the sequential experiment.
* `Faithful`, `executed_count`: if moreover the run executes exactly the slots the policy
  requests, the number of steps of the sequential run is the cost functional of the theorems.
* `streamTab`, `main_gap_exact_streams`: the independent-arms case (each arm an i.i.d. stream),
  where the table is a relabelling of the streams.

What is *not* constructed here is the schedule itself for the manuscript's policy run on a
given sequential environment (the program counter of the policy as a state machine, with the
proof that its request times are stopping times in the order required by `Sched` and that it
is `Faithful`); `Sched` and `Faithful` are hypotheses of the bridge. -/

section Bridge

open JointRootCert.NewC12 JointRootCert.NewC10 JointRootCert.CloseC12

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma top_or_coe (x : WithTop ℕ) : x = ⊤ ∨ ∃ n : ℕ, x = (n : WithTop ℕ) := by
  induction x using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

/-- The value of a process at a random time `τ ∈ ℕ ∪ {∞}`: `Z_τ` if `τ < ∞`, and the constant
`c` if `τ = ∞`. -/
def stopVal (c : ℝ) (Z : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  match τ ω with
  | none => c
  | some n => Z n ω

lemma stopVal_coe {c : ℝ} {Z : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {ω : Ω} {n : ℕ}
    (h : τ ω = (n : WithTop ℕ)) : stopVal c Z τ ω = Z n ω := by
  unfold stopVal; rw [h]; rfl

lemma stopVal_top {c : ℝ} {Z : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {ω : Ω}
    (h : τ ω = ⊤) : stopVal c Z τ ω = c := by
  unfold stopVal; rw [h]

lemma measurable_stopVal {m : MeasurableSpace Ω} {c : ℝ} {Z : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    (hpre : ∀ (n : ℕ) (B : Set ℝ), MeasurableSet B →
      MeasurableSet[m] (Z n ⁻¹' B ∩ {ω | τ ω = (n : WithTop ℕ)})) :
    Measurable[m] (stopVal c Z τ) := by
  intro B hB
  have e : stopVal c Z τ ⁻¹' B = (⋃ n : ℕ, (Z n ⁻¹' B ∩ {ω | τ ω = (n : WithTop ℕ)})) ∪
      ({_ω | c ∈ B} ∩ (⋃ n : ℕ, (Z n ⁻¹' Set.univ ∩ {ω | τ ω = (n : WithTop ℕ)}))ᶜ) := by
    ext ω
    rcases top_or_coe (τ ω) with h | ⟨n, h⟩
    · simp [stopVal_top h, h]
    · simp [stopVal_coe h, h]
  rw [e]
  exact (MeasurableSet.iUnion fun n => hpre n B hB).union
    ((MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun n => hpre n _ MeasurableSet.univ).compl)

/-- An event of time `n + 1` on `{τ = n}` belongs to the stopped σ-field of any stopping time
`ρ` that comes strictly after `τ` whenever `τ` is finite. -/
lemma measurableSet_stopped_of_before {𝒢 : Filtration ℕ m0} {τ ρ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) (hρ : IsStoppingTime 𝒢 ρ)
    (hb : ∀ ω, τ ω = ⊤ ∨ τ ω < ρ ω) (n : ℕ) {S : Set Ω} (hS : MeasurableSet[𝒢 (n + 1)] S) :
    MeasurableSet[hρ.measurableSpace] (S ∩ {ω | τ ω = (n : WithTop ℕ)}) := by
  refine ⟨((le_iSup (fun t => 𝒢 t) (n + 1)) _ hS).inter
    ((le_iSup (fun t => 𝒢 t) n) _ (hτ.measurableSet_eq n)), fun i => ?_⟩
  by_cases hi : n + 1 ≤ i
  · exact ((𝒢.mono hi _ hS).inter (𝒢.mono (by omega) _ (hτ.measurableSet_eq n))).inter (hρ i)
  · have : S ∩ {ω | τ ω = (n : WithTop ℕ)} ∩ {ω | ρ ω ≤ (i : WithTop ℕ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro ω ⟨⟨-, hn⟩, hρi⟩
      have hn' : τ ω = (n : WithTop ℕ) := hn
      have hρi' : ρ ω ≤ (i : WithTop ℕ) := hρi
      rcases hb ω with h | h
      · rw [hn'] at h; exact WithTop.coe_ne_top h
      · rw [hn'] at h
        have h2 : (n : WithTop ℕ) < (i : WithTop ℕ) := lt_of_lt_of_le h hρi'
        have h3 : n < i := by exact_mod_cast h2
        omega
    show MeasurableSet[𝒢 i] (S ∩ {ω | τ ω = (n : WithTop ℕ)} ∩ {ω | ρ ω ≤ (i : WithTop ℕ)})
    rw [this]
    exact @MeasurableSet.empty Ω (𝒢 i)

/-- **Optional sampling at a slot time, one-sided.**  `τ ≤ ρ`-type hypothesis `H`: wherever `τ`
is finite it equals `ρ`.  If every `Z n` has nonpositive conditional expectation given `𝒢 n`,
then `Z_τ 1{τ < ∞}` has nonpositive integral on every event of the stopped σ-field `𝒢_ρ`. -/
lemma setIntegral_stopVal_nonpos {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {τ ρ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) (hρ : IsStoppingTime 𝒢 ρ)
    (H : ∀ ω, τ ω = ρ ω ∨ τ ω = ⊤) {Z : ℕ → Ω → ℝ} (hZm : ∀ n, Measurable (Z n)) {C : ℝ}
    (hZb : ∀ n ω, |Z n ω| ≤ C) (hZ : ∀ n, μ[Z n | 𝒢 n] ≤ᵐ[μ] 0) {A : Set Ω}
    (hA : MeasurableSet[hρ.measurableSpace] A) :
    ∫ ω in A, stopVal 0 Z τ ω ∂μ ≤ 0 := by
  have hAm : MeasurableSet A := hρ.measurableSpace_le _ hA
  have hτn : ∀ n : ℕ, MeasurableSet {ω | τ ω = (n : WithTop ℕ)} := fun n =>
    𝒢.le n _ (hτ.measurableSet_eq n)
  have hWm : Measurable (stopVal 0 Z τ) :=
    measurable_stopVal fun n B hB => (hZm n hB).inter (hτn n)
  have hWb : ∀ ω, |stopVal 0 Z τ ω| ≤ max C 0 := by
    intro ω
    rcases top_or_coe (τ ω) with h | ⟨n, h⟩
    · rw [stopVal_top h, abs_zero]; exact le_max_right _ _
    · rw [stopVal_coe h]; exact (hZb n ω).trans (le_max_left _ _)
  have hWi : Integrable (stopVal 0 Z τ) μ := CloseC10.integrable_of_abs_le hWm hWb
  have hSn : ∀ n : ℕ, MeasurableSet[𝒢 n] (A ∩ {ω | τ ω = (n : WithTop ℕ)}) := by
    intro n
    have e : A ∩ {ω | τ ω = (n : WithTop ℕ)} =
        (A ∩ {ω | ρ ω ≤ (n : WithTop ℕ)}) ∩ {ω | τ ω = (n : WithTop ℕ)} := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        have h2' : τ ω = (n : WithTop ℕ) := h2
        refine ⟨⟨h1, ?_⟩, h2⟩
        rcases H ω with h | h
        · show ρ ω ≤ (n : WithTop ℕ)
          rw [← h, h2']
        · rw [h2'] at h; exact absurd h WithTop.coe_ne_top
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [e]
    exact (hA.2 n).inter (hτ.measurableSet_eq n)
  have hτtop : MeasurableSet {ω | τ ω = ⊤} := by
    have e : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω = (n : WithTop ℕ)})ᶜ := by
      ext ω
      rcases top_or_coe (τ ω) with h | ⟨n, h⟩
      · simp [h]
      · simp [h]
    rw [e]
    exact (MeasurableSet.iUnion hτn).compl
  have hSm : ∀ x : WithTop ℕ, MeasurableSet (A ∩ {ω | τ ω = x}) := by
    intro x
    rcases top_or_coe x with h | ⟨n, h⟩
    · rw [h]; exact hAm.inter hτtop
    · rw [h]; exact hAm.inter (hτn n)
  have hdisj : Pairwise (Function.onFun Disjoint fun x : WithTop ℕ => A ∩ {ω | τ ω = x}) := by
    intro x y hxy
    refine Set.disjoint_left.2 ?_
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    exact hxy ((show τ ω = x from h1).symm.trans h2)
  have hU : (⋃ x : WithTop ℕ, A ∩ {ω | τ ω = x}) = A := by
    ext ω
    simp
  have h1 := integral_iUnion (μ := μ) (f := stopVal 0 Z τ) hSm hdisj hWi.integrableOn
  rw [hU] at h1
  rw [h1]
  refine tsum_nonpos fun x => ?_
  rcases top_or_coe x with h | ⟨n, h⟩
  · rw [h]
    have : ∫ ω in A ∩ {ω | τ ω = ⊤}, stopVal 0 Z τ ω ∂μ = ∫ ω in A ∩ {ω | τ ω = ⊤}, (0 : ℝ) ∂μ :=
      setIntegral_congr_fun (hAm.inter hτtop) fun ω hω => stopVal_top hω.2
    rw [this]
    simp
  · rw [h]
    have h2 : ∫ ω in A ∩ {ω | τ ω = (n : WithTop ℕ)}, stopVal 0 Z τ ω ∂μ =
        ∫ ω in A ∩ {ω | τ ω = (n : WithTop ℕ)}, Z n ω ∂μ :=
      setIntegral_congr_fun (hAm.inter (hτn n)) fun ω hω => stopVal_coe hω.2
    have hZi : Integrable (Z n) μ := CloseC10.integrable_of_abs_le (hZm n) (hZb n)
    rw [h2, ← setIntegral_condExp (𝒢.le n) hZi (hSn n)]
    exact integral_nonpos_of_ae (ae_restrict_of_ae (hZ n))

/-- A conditional expectation is a.e. at most a constant if all set integrals over the
σ-field are. -/
lemma condExp_le_const_of_setIntegral {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ}
    (h : ∀ A, MeasurableSet[m] A → ∫ ω in A, f ω ∂μ ≤ ∫ _ω in A, c ∂μ) :
    μ[f | m] ≤ᵐ[μ] fun _ => c := by
  have hcm : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have h1 := ae_le_of_forall_setIntegral_le (μ := μ.trim hm) (f := μ[f | m]) (g := fun _ => c)
    (integrable_condExp.trim hm hcm) (integrable_const c) (fun A hA _ => by
      rw [← setIntegral_trim hm hcm hA, ← setIntegral_trim hm stronglyMeasurable_const hA,
        setIntegral_condExp hm hf hA]
      exact h A hA)
  exact ae_le_of_ae_le_trim h1

variable {K : ℕ}

/-- **The sequential adaptive experiment** (`eq:c9-model`).  `𝒢 n` is the history before step
`n`; the coordinate `I n` queried at step `n` is chosen from that history; the response `Y n`
lies in `[0,1]`, is known after the step, and has conditional mean `θ_{I n}` given the history.
No independence and no stationarity. -/
structure SeqExp (μ : Measure Ω) (θ : Fin K → ℝ) (𝒢 : Filtration ℕ m0) (I : ℕ → Ω → Fin K)
    (Y : ℕ → Ω → ℝ) : Prop where
  arm_pred : ∀ n i, MeasurableSet[𝒢 n] {ω | I n ω = i}
  adapted : ∀ n, Measurable[𝒢 (n + 1)] (Y n)
  range : ∀ n ω, Y n ω ∈ Set.Icc (0 : ℝ) 1
  mean : ∀ n, μ[Y n | 𝒢 n] =ᵐ[μ] fun ω => θ (I n ω)

/-- The deterministic conditional variance bounds `s_i` of the sequential experiment
(`eq:c11-variances`). -/
def SeqVar (μ : Measure Ω) (θ s : Fin K → ℝ) (𝒢 : Filtration ℕ m0) (I : ℕ → Ω → Fin K)
    (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ n, μ[fun ω => (Y n ω - θ (I n ω)) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun ω => s (I n ω)

/-- **A schedule of the table policy inside the sequential run.**  `τ σ ω ∈ ℕ ∪ {∞}` is the
global step at which slot `σ = (b, h, i, m, ℓ, t)` is executed (`∞`: never).
* `st`: whether `σ` is executed at step `n` is decided by the history before step `n`;
* `arm`: the coordinate queried at that step is the slot's coordinate;
* `ev_succ`, `cal_succ`: within a block, observation `t + 1` is taken (if at all) after
  observation `t`;
* `cal_ev`: an executed calibration observation of a stage precedes the stage's evaluation
  block;
* `rounds`, `epochs`: executed observations of earlier rounds (epochs) precede the blocks of
  later rounds (epochs).
Each "precedes" is: the earlier slot is unexecuted or strictly earlier. -/
structure Sched (𝒢 : Filtration ℕ m0) (I : ℕ → Ω → Fin K) (τ : Slot K → Ω → WithTop ℕ) :
    Prop where
  st : ∀ σ, IsStoppingTime 𝒢 (τ σ)
  arm : ∀ σ ω (n : ℕ), τ σ ω = (n : WithTop ℕ) → I n ω = σ.2.2.1
  ev_succ : ∀ h i m ℓ t ω, τ (true, h, i, m, ℓ, t) ω < τ (true, h, i, m, ℓ, t + 1) ω ∨
    τ (true, h, i, m, ℓ, t + 1) ω = ⊤
  cal_succ : ∀ h i m ℓ t ω, τ (false, h, i, m, ℓ, t) ω < τ (false, h, i, m, ℓ, t + 1) ω ∨
    τ (false, h, i, m, ℓ, t + 1) ω = ⊤
  cal_ev : ∀ h i m ℓ t ω, τ (false, h, i, m, ℓ, t) ω = ⊤ ∨
    τ (false, h, i, m, ℓ, t) ω < τ (true, h, i, m, ℓ, 0) ω
  rounds : ∀ (b b' : Bool) h i m ℓ j m' ℓ' t, m' < m → ∀ ω, τ (b', h, j, m', ℓ', t) ω = ⊤ ∨
    τ (b', h, j, m', ℓ', t) ω < τ (b, h, i, m, ℓ, 0) ω
  epochs : ∀ (b b' : Bool) h i m ℓ h' j m' ℓ' t, h' < h → ∀ ω, τ (b', h', j, m', ℓ', t) ω = ⊤ ∨
    τ (b', h', j, m', ℓ', t) ω < τ (b, h, i, m, ℓ, 0) ω

/-- **The table of potential observations read off the sequential run**: slot `σ` holds the
response at the step where it is executed, and the constant `θ_i` if it is never executed. -/
def seqTab (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ) (τ : Slot K → Ω → WithTop ℕ) : Slot K → Ω → ℝ :=
  fun σ => stopVal (θ σ.2.2.1) Y (τ σ)

/-- On an executed slot the table entry *is* the response of the sequential run. -/
lemma seqTab_executed (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ) (τ : Slot K → Ω → WithTop ℕ)
    {σ : Slot K} {ω : Ω} {n : ℕ} (h : τ σ ω = (n : WithTop ℕ)) : seqTab θ Y τ σ ω = Y n ω :=
  stopVal_coe h

lemma succ_before {a b : WithTop ℕ} (h : a < b ∨ b = ⊤) : a = ⊤ ∨ a < b := by
  rcases h with h | h
  · exact Or.inr h
  · rcases eq_or_ne a ⊤ with ha | ha
    · exact Or.inl ha
    · exact Or.inr (h ▸ lt_top_iff_ne_top.2 ha)

lemma succ_le {a b : WithTop ℕ} (h : a < b ∨ b = ⊤) : a ≤ b := by
  rcases h with h | h
  · exact h.le
  · rw [h]; exact le_top

section table

variable {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0} {I : ℕ → Ω → Fin K}
  {Y : ℕ → Ω → ℝ} {τ : Slot K → Ω → WithTop ℕ}

/-- Filtration of the evaluation block of stage `ℓ` of call `(h, i, m)`: the stopped σ-fields
at the execution times of its observations. -/
def evF (hS : Sched 𝒢 I τ) (h : ℕ) (i : Fin K) (m ℓ : ℕ) : Filtration ℕ m0 where
  seq t := (hS.st (true, h, i, m, ℓ, t)).measurableSpace
  mono' := monotone_nat_of_le_succ fun t =>
    IsStoppingTime.measurableSpace_mono _ _ fun ω => succ_le (hS.ev_succ h i m ℓ t ω)
  le' := fun t => (hS.st _).measurableSpace_le

/-- Filtration of the calibration block: the stopped σ-fields at the execution times of its
observations, capped at the start of the stage's evaluation block. -/
def calF (hS : Sched 𝒢 I τ) (h : ℕ) (i : Fin K) (m ℓ : ℕ) : Filtration ℕ m0 where
  seq t := ((hS.st (false, h, i, m, ℓ, t)).min (hS.st (true, h, i, m, ℓ, 0))).measurableSpace
  mono' := monotone_nat_of_le_succ fun t =>
    IsStoppingTime.measurableSpace_mono _ _ fun ω =>
      min_le_min (succ_le (hS.cal_succ h i m ℓ t ω)) le_rfl
  le' := fun t => ((hS.st _).min (hS.st _)).measurableSpace_le

lemma seqTab_range (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hE : SeqExp μ θ 𝒢 I Y) (σ : Slot K) (ω : Ω) :
    seqTab θ Y τ σ ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases top_or_coe (τ σ ω) with h | ⟨n, h⟩
  · rw [seqTab, stopVal_top h]; exact ⟨(hθ _).1, (hθ _).2⟩
  · rw [seqTab, stopVal_coe h]; exact hE.range n ω

/-- A slot's table entry is measurable in the stopped σ-field of every stopping time that
comes strictly after the slot's execution (if it is executed). -/
lemma seqTab_meas_before (hE : SeqExp μ θ 𝒢 I Y) (hS : Sched 𝒢 I τ) (σ : Slot K)
    {ρ : Ω → WithTop ℕ} (hρ : IsStoppingTime 𝒢 ρ) (hb : ∀ ω, τ σ ω = ⊤ ∨ τ σ ω < ρ ω) :
    Measurable[hρ.measurableSpace] (seqTab θ Y τ σ) :=
  measurable_stopVal fun n B hB =>
    measurableSet_stopped_of_before (hS.st σ) hρ hb n (hE.adapted n hB)

lemma SeqExp.arm_meas (hE : SeqExp μ θ 𝒢 I Y) (n : ℕ) : Measurable[𝒢 n] (I n) :=
  @measurable_to_countable' _ _ _ _ (𝒢 n) _ fun i => hE.arm_pred n i

lemma SeqExp.resp_meas (hE : SeqExp μ θ 𝒢 I Y) (n : ℕ) : Measurable (Y n) :=
  (hE.adapted n).mono (𝒢.le _) le_rfl

lemma seqTab_measurable (hE : SeqExp μ θ 𝒢 I Y) (hS : Sched 𝒢 I τ) (σ : Slot K) :
    Measurable (seqTab θ Y τ σ) :=
  measurable_stopVal fun n B hB =>
    (hE.resp_meas n hB).inter (𝒢.le n _ ((hS.st σ).measurableSet_eq n))

/-- **Conditional mean of a slot's entry given the past of its execution** (optional sampling
with padding): if `ρ` is a stopping time that equals `τ σ` wherever slot `σ` is executed, then
`E[X_σ | 𝒢_ρ] = θ_i`. -/
theorem seqTab_condExp [IsProbabilityMeasure μ] (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hE : SeqExp μ θ 𝒢 I Y) (hS : Sched 𝒢 I τ) (σ : Slot K) {ρ : Ω → WithTop ℕ}
    (hρ : IsStoppingTime 𝒢 ρ) (H : ∀ ω, τ σ ω = ρ ω ∨ τ σ ω = ⊤) :
    μ[seqTab θ Y τ σ | hρ.measurableSpace] =ᵐ[μ] fun _ => θ σ.2.2.1 := by
  have hθI : ∀ n, Measurable fun ω => θ (I n ω) := fun n =>
    (measurable_from_top (f := θ)).comp ((hE.arm_meas n).mono (𝒢.le _) le_rfl)
  have hθIg : ∀ n, Measurable[𝒢 n] fun ω => θ (I n ω) := fun n =>
    (measurable_from_top (f := θ)).comp (hE.arm_meas n)
  have hYi : ∀ n, Integrable (Y n) μ := fun n =>
    CloseC10.integrable_of_abs_le (C := 1) (hE.resp_meas n) fun ω => by
      rw [abs_le]; constructor <;> linarith [(hE.range n ω).1, (hE.range n ω).2]
  have hθi : ∀ n, Integrable (fun ω => θ (I n ω)) μ := fun n =>
    CloseC10.integrable_of_abs_le (C := 1) (hθI n) fun ω => by
      rw [abs_le]; constructor <;> linarith [(hθ (I n ω)).1, (hθ (I n ω)).2]
  have hZ0 : ∀ n, μ[Y n - fun ω => θ (I n ω) | 𝒢 n] =ᵐ[μ] 0 := by
    intro n
    have h1 := condExp_sub (hYi n) (hθi n) (𝒢 n)
    have h2 : μ[fun ω => θ (I n ω) | 𝒢 n] = fun ω => θ (I n ω) :=
      condExp_of_stronglyMeasurable (𝒢.le n) (hθIg n).stronglyMeasurable (hθi n)
    filter_upwards [h1, hE.mean n] with ω a b
    rw [a, Pi.sub_apply, h2, b]
    simp
  have hZm : ∀ n, Measurable (Y n - fun ω => θ (I n ω)) := fun n =>
    (hE.resp_meas n).sub (hθI n)
  have hZb : ∀ n ω, |(Y n - fun ω => θ (I n ω)) ω| ≤ 1 := fun n ω => by
    rw [Pi.sub_apply, abs_le]
    constructor <;>
      linarith [(hE.range n ω).1, (hE.range n ω).2, (hθ (I n ω)).1, (hθ (I n ω)).2]
  have hXW : ∀ ω, seqTab θ Y τ σ ω =
      stopVal 0 (fun n => Y n - fun ω => θ (I n ω)) (τ σ) ω + θ σ.2.2.1 := by
    intro ω
    rcases top_or_coe (τ σ ω) with h | ⟨n, h⟩
    · rw [seqTab, stopVal_top h, stopVal_top h, zero_add]
    · rw [seqTab, stopVal_coe h, stopVal_coe h, Pi.sub_apply, hS.arm σ ω n h]; ring
  have hXi : Integrable (seqTab θ Y τ σ) μ :=
    CloseC10.integrable_of_abs_le (C := 1) (seqTab_measurable hE hS σ) fun ω => by
      have := seqTab_range (τ := τ) hθ hE σ ω
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hWm : Measurable (stopVal 0 (fun n => Y n - fun ω => θ (I n ω)) (τ σ)) :=
    measurable_stopVal fun n B hB =>
      (hZm n hB).inter (𝒢.le n _ ((hS.st σ).measurableSet_eq n))
  have hWi : Integrable (stopVal 0 (fun n => Y n - fun ω => θ (I n ω)) (τ σ)) μ :=
    CloseC10.integrable_of_abs_le (C := 1) hWm fun ω => by
      rcases top_or_coe (τ σ ω) with h | ⟨n, h⟩
      · rw [stopVal_top h, abs_zero]; exact zero_le_one
      · rw [stopVal_coe h]; exact hZb n ω
  refine (ae_eq_condExp_of_forall_setIntegral_eq hρ.measurableSpace_le hXi
    (fun _ _ _ => (integrable_const _).integrableOn) (fun A hA _ => ?_)
    aestronglyMeasurable_const).symm
  have hle := setIntegral_stopVal_nonpos (μ := μ) (hS.st σ) hρ H hZm hZb
    (fun n => (hZ0 n).le) hA
  have hge := setIntegral_stopVal_nonpos (μ := μ) (hS.st σ) hρ H
    (Z := fun n => -(Y n - fun ω => θ (I n ω))) (fun n => (hZm n).neg) (C := 1)
    (fun n ω => by rw [Pi.neg_apply, abs_neg]; exact hZb n ω)
    (fun n => by
      filter_upwards [condExp_neg (μ := μ) (m := 𝒢 n) (Y n - fun ω => θ (I n ω)), hZ0 n]
        with ω a b
      rw [a, Pi.neg_apply, b]
      simp) hA
  have hneg : ∀ ω, stopVal 0 (fun n => -(Y n - fun ω => θ (I n ω))) (τ σ) ω =
      -stopVal 0 (fun n => Y n - fun ω => θ (I n ω)) (τ σ) ω := by
    intro ω
    rcases top_or_coe (τ σ ω) with h | ⟨n, h⟩
    · rw [stopVal_top h, stopVal_top h, neg_zero]
    · rw [stopVal_coe h, stopVal_coe h]; rfl
  simp_rw [hneg, integral_neg] at hge
  have h0 : ∫ ω in A, stopVal 0 (fun n => Y n - fun ω => θ (I n ω)) (τ σ) ω ∂μ = 0 := by
    linarith
  simp_rw [hXW]
  rw [integral_add hWi.integrableOn (integrable_const _).integrableOn, h0, zero_add]

/-- **Conditional variance of a slot's entry given the past of its execution**: at most
`s_i`. -/
theorem seqTab_condVar [IsProbabilityMeasure μ] (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ i, 0 ≤ s i) (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y) (hS : Sched 𝒢 I τ)
    (σ : Slot K) {ρ : Ω → WithTop ℕ} (hρ : IsStoppingTime 𝒢 ρ)
    (H : ∀ ω, τ σ ω = ρ ω ∨ τ σ ω = ⊤) :
    μ[fun ω => (seqTab θ Y τ σ ω - θ σ.2.2.1) ^ 2 | hρ.measurableSpace] ≤ᵐ[μ]
      fun _ => s σ.2.2.1 := by
  have hIm : ∀ n, Measurable (I n) := fun n => (hE.arm_meas n).mono (𝒢.le _) le_rfl
  have hfm : ∀ n, Measurable fun ω => (Y n ω - θ (I n ω)) ^ 2 := fun n =>
    ((hE.resp_meas n).sub ((measurable_from_top (f := θ)).comp (hIm n))).pow_const 2
  have hgm : ∀ n, Measurable[𝒢 n] fun ω => s (I n ω) := fun n =>
    (measurable_from_top (f := s)).comp (hE.arm_meas n)
  have hf1 : ∀ n ω, (Y n ω - θ (I n ω)) ^ 2 ≤ 1 := fun n ω => by
    have h1 : |Y n ω - θ (I n ω)| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [(hE.range n ω).1, (hE.range n ω).2, (hθ (I n ω)).1, (hθ (I n ω)).2]
    calc (Y n ω - θ (I n ω)) ^ 2 = |Y n ω - θ (I n ω)| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 1 := one_pow 2
  have hsS : ∀ i, s i ≤ ∑ j, s j := fun i => single_le_sum (fun j _ => hs j) (mem_univ i)
  have hfi : ∀ n, Integrable (fun ω => (Y n ω - θ (I n ω)) ^ 2) μ := fun n =>
    CloseC10.integrable_of_abs_le (C := 1) (hfm n) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hf1 n ω
  have hgi : ∀ n, Integrable (fun ω => s (I n ω)) μ := fun n =>
    CloseC10.integrable_of_abs_le (C := ∑ j, s j) ((hgm n).mono (𝒢.le _) le_rfl) fun ω => by
      rw [abs_of_nonneg (hs _)]; exact hsS _
  have hZm : ∀ n, Measurable ((fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω)) :=
    fun n => (hfm n).sub ((hgm n).mono (𝒢.le _) le_rfl)
  have hZb : ∀ n ω, |((fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω)) ω| ≤
      1 + ∑ j, s j := fun n ω => by
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [hf1 n ω, sq_nonneg (Y n ω - θ (I n ω)), hs (I n ω), hsS (I n ω)]
  have hZ : ∀ n, μ[(fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω) | 𝒢 n] ≤ᵐ[μ] 0 := by
    intro n
    have h1 := condExp_sub (hfi n) (hgi n) (𝒢 n)
    have h2 : μ[fun ω => s (I n ω) | 𝒢 n] = fun ω => s (I n ω) :=
      condExp_of_stronglyMeasurable (𝒢.le n) (hgm n).stronglyMeasurable (hgi n)
    filter_upwards [h1, hV n] with ω a b
    rw [a, Pi.sub_apply, h2]
    simpa using b
  have hXm := seqTab_measurable (θ := θ) hE hS σ
  have hX1 : ∀ ω, (seqTab θ Y τ σ ω - θ σ.2.2.1) ^ 2 ≤ 1 := fun ω => by
    have h := seqTab_range (τ := τ) hθ hE σ ω
    have h1 : |seqTab θ Y τ σ ω - θ σ.2.2.1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h.1, h.2, (hθ σ.2.2.1).1, (hθ σ.2.2.1).2]
    calc (seqTab θ Y τ σ ω - θ σ.2.2.1) ^ 2 = |seqTab θ Y τ σ ω - θ σ.2.2.1| ^ 2 :=
          (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 1 := one_pow 2
  have hXi : Integrable (fun ω => (seqTab θ Y τ σ ω - θ σ.2.2.1) ^ 2) μ :=
    CloseC10.integrable_of_abs_le (C := 1) ((hXm.sub_const _).pow_const 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hX1 ω
  have hWm : Measurable (stopVal 0
      (fun n => (fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω)) (τ σ)) :=
    measurable_stopVal fun n B hB =>
      (hZm n hB).inter (𝒢.le n _ ((hS.st σ).measurableSet_eq n))
  have hWi : Integrable (stopVal 0
      (fun n => (fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω)) (τ σ)) μ :=
    CloseC10.integrable_of_abs_le (C := 1 + ∑ j, s j) hWm fun ω => by
      rcases top_or_coe (τ σ ω) with h | ⟨n, h⟩
      · rw [stopVal_top h, abs_zero]
        have := sum_nonneg fun j (_ : j ∈ univ) => hs j
        linarith
      · rw [stopVal_coe h]; exact hZb n ω
  have hpt : ∀ ω, (seqTab θ Y τ σ ω - θ σ.2.2.1) ^ 2 - s σ.2.2.1 ≤ stopVal 0
      (fun n => (fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω)) (τ σ) ω := by
    intro ω
    rcases top_or_coe (τ σ ω) with h | ⟨n, h⟩
    · rw [seqTab, stopVal_top h, stopVal_top h]
      have := hs σ.2.2.1
      simp only [sub_self]
      nlinarith
    · rw [seqTab, stopVal_coe h, stopVal_coe h, Pi.sub_apply, hS.arm σ ω n h]
  refine condExp_le_const_of_setIntegral hρ.measurableSpace_le hXi fun A hA => ?_
  have hle := setIntegral_stopVal_nonpos (μ := μ) (hS.st σ) hρ H hZm hZb hZ hA
  have hmono : ∫ ω in A, ((seqTab θ Y τ σ ω - θ σ.2.2.1) ^ 2 - s σ.2.2.1) ∂μ ≤
      ∫ ω in A, stopVal 0
        (fun n => (fun ω => (Y n ω - θ (I n ω)) ^ 2) - fun ω => s (I n ω)) (τ σ) ω ∂μ :=
    integral_mono (hXi.sub (integrable_const _)).integrableOn hWi.integrableOn hpt
  rw [integral_sub hXi.integrableOn (integrable_const _).integrableOn] at hmono
  linarith

/-- **The table read off a scheduled sequential run satisfies the observation contract of the
restarted policy** (`CloseC12.EpochContract`, hence the one-epoch `Contract` for every epoch),
with the stopped σ-fields `evF` as filtrations. -/
theorem seq_epochContract [IsProbabilityMeasure μ] (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hE : SeqExp μ θ 𝒢 I Y) (hS : Sched 𝒢 I τ) :
    EpochContract μ θ (evOf (seqTab θ Y τ)) (calOf (seqTab θ Y τ)) (evF hS) where
  epoch h :=
    { ev_adapted := fun i m ℓ t => seqTab_meas_before hE hS _ (hS.st _)
        fun ω => succ_before (hS.ev_succ h i m ℓ t ω)
      ev_range := fun i m ℓ t ω => seqTab_range hθ hE _ ω
      ev_mean := fun i m ℓ t =>
        seqTab_condExp hθ hE hS (true, h, i, m, ℓ, t) (hS.st _) fun ω => Or.inl rfl
      cal_past := fun i m ℓ t => seqTab_meas_before hE hS _ (hS.st _) (hS.cal_ev h i m ℓ t)
      cal_range := fun i m ℓ t ω => seqTab_range hθ hE _ ω
      rounds_past := fun i m ℓ j m' ℓ' t hm' =>
        ⟨seqTab_meas_before hE hS _ (hS.st _) (hS.rounds true true h i m ℓ j m' ℓ' t hm'),
          seqTab_meas_before hE hS _ (hS.st _) (hS.rounds true false h i m ℓ j m' ℓ' t hm')⟩ }
  epochs_past h i m ℓ h' j m' ℓ' t hh' :=
    ⟨seqTab_meas_before hE hS _ (hS.st _) (hS.epochs true true h i m ℓ h' j m' ℓ' t hh'),
      seqTab_meas_before hE hS _ (hS.st _) (hS.epochs true false h i m ℓ h' j m' ℓ' t hh')⟩

lemma before_min {a b c : WithTop ℕ} (h1 : a = ⊤ ∨ a < b) (h2 : a = ⊤ ∨ a < c) :
    a = ⊤ ∨ a < min b c := by
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (lt_min h1 h2)

/-- **The table read off a scheduled sequential run satisfies the cost contract**
(`CloseC12.EpochCostContract`) under the variance bounds `s_i` of the sequential experiment. -/
theorem seq_epochCostContract [IsProbabilityMeasure μ] (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ i, 0 ≤ s i) (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y)
    (hS : Sched 𝒢 I τ) :
    EpochCostContract μ θ s (evOf (seqTab θ Y τ)) (calOf (seqTab θ Y τ)) (evF hS)
      (calF hS) where
  epoch h :=
    { cal_adapted := fun i m ℓ t =>
        seqTab_meas_before hE hS _ ((hS.st _).min (hS.st _)) fun ω =>
          before_min (succ_before (hS.cal_succ h i m ℓ t ω)) (hS.cal_ev h i m ℓ t ω)
      cal_mean := fun i m ℓ t =>
        seqTab_condExp hθ hE hS (false, h, i, m, ℓ, t) ((hS.st _).min (hS.st _)) fun ω => by
          rcases hS.cal_ev h i m ℓ t ω with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (min_eq_left h1.le).symm
      cal_var := fun i m ℓ t =>
        seqTab_condVar hθ hs hE hV hS (false, h, i, m, ℓ, t) ((hS.st _).min (hS.st _))
          fun ω => by
            rcases hS.cal_ev h i m ℓ t ω with h1 | h1
            · exact Or.inr h1
            · exact Or.inl (min_eq_left h1.le).symm
      ev_var := fun i m ℓ t =>
        seqTab_condVar hθ hs hE hV hS (true, h, i, m, ℓ, t) (hS.st _) fun ω => Or.inl rfl
      cal_le := fun i m ℓ t =>
        IsStoppingTime.measurableSpace_mono
          ((hS.st (false, h, i, m, ℓ, t)).min (hS.st (true, h, i, m, ℓ, 0)))
          (hS.st (true, h, i, m, ℓ, 0)) fun ω => min_le_right _ _
      rounds_past_cal := fun i m ℓ j m' ℓ' t hm' =>
        ⟨seqTab_meas_before hE hS _ ((hS.st _).min (hS.st _)) fun ω =>
            before_min (hS.rounds false true h i m ℓ j m' ℓ' t hm' ω)
              (hS.rounds true true h i m ℓ j m' ℓ' t hm' ω),
          seqTab_meas_before hE hS _ ((hS.st _).min (hS.st _)) fun ω =>
            before_min (hS.rounds false false h i m ℓ j m' ℓ' t hm' ω)
              (hS.rounds true false h i m ℓ j m' ℓ' t hm' ω)⟩ }
  epochs_past_cal h i m ℓ h' j m' ℓ' t hh' :=
    ⟨seqTab_meas_before hE hS _ ((hS.st _).min (hS.st _)) fun ω =>
        before_min (hS.epochs false true h i m ℓ h' j m' ℓ' t hh' ω)
          (hS.epochs true true h i m ℓ h' j m' ℓ' t hh' ω),
      seqTab_meas_before hE hS _ ((hS.st _).min (hS.st _)) fun ω =>
        before_min (hS.epochs false false h i m ℓ h' j m' ℓ' t hh' ω)
          (hS.epochs true false h i m ℓ h' j m' ℓ' t hh' ω)⟩

end table

end Bridge

/-! ## `thm:main-gap-exact` for the sequential experiment; sequential environments; streams -/

section SeqMain

open JointRootCert.NewC12 JointRootCert.NewC10 JointRootCert.CloseC12

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ}

/-- The four clauses of `main_gap_exact` (safety; the zero-tolerance clause; almost-sure return
and `eq:main-gap-cost` when `G_sep > 0`; the bound uniform in `ε ≤ Γ₀`), verbatim, as a
predicate of the observation table. -/
def MainGapClaim [NeZero K] {α : Type*} (μ : Measure Ω) (F : Family K α) (ε δ : ℝ)
    (θ s : Fin K → ℝ) (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℕ → ℝ)
    (Ninit : ℝ) : Prop :=
    (μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧ δ / 15 < δ) ∧
    (ε = 0 →
      μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ ∃ y ∈ F.S a, θ y = thetaStar θ}
      ≤ ENNReal.ofReal (δ / 15)) ∧
    (0 < Gsep F ε θ →
      μ (⋂ h, EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) = 0 ∧
      ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
        ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
          ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
            (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
            (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)))) ∧
    (0 < Gam0 F θ → ε ≤ Gam0 F θ →
      ∫⁻ ω, (ENNReal.ofReal Ninit +
          ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
        ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
          ∑ i, (s i / max (Gam0 F θ) (gapD θ i) ^ 2 + 1 / max (Gam0 F θ) (gapD θ i)) *
            (1 + Real.log (max (Gam0 F θ) (gapD θ i) / Gam0 F θ)) *
            (Real.log (K / δ) + Real.log (1 / Gam0 F θ))))

section seq

variable [NeZero K] {α : Type*} {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}
  {I : ℕ → Ω → Fin K} {Y : ℕ → Ω → ℝ} {τ : Slot K → Ω → WithTop ℕ}

/-- **`thm:main-gap-exact` for the sequential adaptive experiment.**  Let `(I_n, Y_n)` be a
sequential experiment (`SeqExp`: the coordinate is chosen from the past, the response lies in
`[0,1]` and has conditional mean `θ_{I_n}` given the past; `SeqVar`: conditional variance at
most `s_{I_n}`), and let `τ` be a schedule (`Sched`) of the restarted precision policy inside
it.  Then the four clauses of `main_gap_exact` hold for the policy run on the realised
observations `seqTab θ Y τ` (the response `Y_{τ σ}` at every executed slot `σ`).
Composition: `main_gap_exact` with the contracts supplied by `seq_epochContract` and
`seq_epochCostContract`.  The same substitution gives every `c12`/`c13` theorem of `CloseC12`
and `CloseGap` for the sequential experiment. -/
theorem main_gap_exact_seq [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hE : SeqExp μ θ 𝒢 I Y) (hV : SeqVar μ θ s 𝒢 I Y) (hS : Sched 𝒢 I τ)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    MainGapClaim μ F ε δ θ s (evOf (seqTab θ Y τ)) (calOf (seqTab θ Y τ)) T Ninit :=
  main_gap_exact F hK2 hε hε4 hδ hδ2 hθ hs (seq_epochContract hθ hE hS)
    (seq_epochCostContract hθ (fun i => (hs i).1) hE hV hS) hT hNi

/-- A slot is requested by the table policy on the path `ω`: its epoch is entered, its call is
queried, its stage is at most the stopping stage of the call, and its index lies in the stage's
block of `2^ℓ` observations. -/
def Needed (F : Family K α) (ε : ℝ) (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℕ → ℝ) (ω : Ω) (σ : Slot K) : Prop :=
  (Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) σ.2.1 ∧ σ.2.2.2.1 ≤ σ.2.1 ∧
    Queried F ε (loE Yev Ycal T ω σ.2.1) (hiE Yev Ycal T ω σ.2.1) σ.2.2.1 σ.2.2.2.1) ∧
  σ.2.2.2.2.1 ≤ stp (Yev σ.2.1) (Ycal σ.2.1) (T σ.2.1) σ.2.2.1 σ.2.2.2.1 ω ∧
  σ.2.2.2.2.2 < 2 ^ σ.2.2.2.2.1

/-- The schedule is **faithful** to the policy: on every path the sequential run executes
exactly the slots that the table policy, run on the realised table, requests. -/
def Faithful (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (Y : ℕ → Ω → ℝ)
    (τ : Slot K → Ω → WithTop ℕ) (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ ω σ, τ σ ω ≠ ⊤ ↔ Needed F ε (evOf (seqTab θ Y τ)) (calOf (seqTab θ Y τ)) T ω σ

open Classical in
lemma tsum_block (ℓ N : ℕ) :
    ∑' t : ℕ, (if ℓ ≤ N ∧ t < 2 ^ ℓ then (1 : ℝ≥0∞) else 0) =
      if ℓ ≤ N then ((2 ^ ℓ : ℕ) : ℝ≥0∞) else 0 := by
  by_cases h : ℓ ≤ N
  · simp only [h, true_and, if_true]
    rw [tsum_eq_sum (s := range (2 ^ ℓ)) (fun t ht => if_neg (fun h' => ht (mem_range.2 h'))),
      sum_congr rfl (fun t ht => if_pos (mem_range.1 ht))]
    simp
  · simp [h]

open Classical in
lemma tsum_stages (N : ℕ) :
    ∑' ℓ : ℕ, ∑' t : ℕ, (if ℓ ≤ N ∧ t < 2 ^ ℓ then (1 : ℝ≥0∞) else 0) =
      ((∑ ℓ ∈ range (N + 1), 2 ^ ℓ : ℕ) : ℝ≥0∞) := by
  simp_rw [tsum_block]
  rw [tsum_eq_sum (s := range (N + 1))
      (fun ℓ hℓ => if_neg (fun h' => hℓ (mem_range.2 (Nat.lt_succ_of_le h')))),
    sum_congr rfl (fun ℓ hℓ => if_pos (Nat.lt_succ_iff.1 (mem_range.1 hℓ))), Nat.cast_sum]

open Classical in
/-- **The cost functional of the theorems is the number of requested slots**: on every path,
the number of slots requested by the table policy equals `∑_h ∑_{i, m ≤ h} N_{h,i,m}`. -/
theorem needed_count (F : Family K α) (ε : ℝ) (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℕ → ℝ) (ω : Ω) :
    ∑' σ : Slot K, (if Needed F ε Yev Ycal T ω σ then (1 : ℝ≥0∞) else 0) =
      ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω := by
  have inner : ∀ (b : Bool) (h : ℕ) (i : Fin K) (m : ℕ),
      ∑' ℓ : ℕ, ∑' t : ℕ, (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0)
        = if (Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ m ≤ h ∧
            Queried F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) i m)
          then ((∑ ℓ ∈ range (stp (Yev h) (Ycal h) (T h) i m ω + 1), 2 ^ ℓ : ℕ) : ℝ≥0∞)
          else 0 := by
    intro b h i m
    by_cases hP : Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ m ≤ h ∧
        Queried F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) i m
    · rw [if_pos hP, ← tsum_stages]
      refine tsum_congr fun ℓ => tsum_congr fun t => ?_
      simp only [Needed, hP, true_and]
    · rw [if_neg hP]
      have : ∀ ℓ t : ℕ, (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0)
          = 0 := fun ℓ t => if_neg fun hN => hP hN.1
      simp [this]
  have step : ∀ (h : ℕ) (i : Fin K) (m : ℕ),
      ∑' b : Bool, ∑' ℓ : ℕ, ∑' t : ℕ,
        (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) =
      if m ≤ h then NcallE F ε Yev Ycal T h i m ω else 0 := by
    intro h i m
    simp_rw [inner]
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hm : m ≤ h
    · rw [if_pos hm]
      by_cases hE : Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h
      · by_cases hQ : Queried F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) i m
        · have hω1 : ω ∈ EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h := hE
          have hω2 : ω ∈ QSet F ε (lo (Yev h) (Ycal h) (T h)) (hi (Yev h) (Ycal h) (T h)) i m :=
            hQ
          rw [if_pos ⟨hE, hm, hQ⟩, NcallE, Set.indicator_of_mem hω1, Ncall,
            Set.indicator_of_mem hω2, obs]
          push_cast
          rw [← two_mul, mul_sum]
        · have hω2 : ω ∉ QSet F ε (lo (Yev h) (Ycal h) (T h)) (hi (Yev h) (Ycal h) (T h)) i m :=
            hQ
          have hω1 : ω ∈ EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h := hE
          rw [if_neg (fun hc => hQ hc.2.2), NcallE, Set.indicator_of_mem hω1, Ncall,
            Set.indicator_of_notMem hω2, add_zero]
      · have hω1 : ω ∉ EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h := hE
        rw [if_neg (fun hc => hE hc.1), NcallE, Set.indicator_of_notMem hω1, add_zero]
    · rw [if_neg hm, if_neg (fun hc => hm hc.2.1), add_zero]
  calc ∑' σ : Slot K, (if Needed F ε Yev Ycal T ω σ then (1 : ℝ≥0∞) else 0)
      = ∑' (b : Bool) (h : ℕ) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) := by
        simp_rw [ENNReal.tsum_prod']
    _ = ∑' (h : ℕ) (b : Bool) (i : Fin K) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_comm
    _ = ∑' (h : ℕ) (i : Fin K) (b : Bool) (m : ℕ) (ℓ : ℕ) (t : ℕ),
          (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun h => ENNReal.tsum_comm
    _ = ∑' (h : ℕ) (i : Fin K) (m : ℕ) (b : Bool) (ℓ : ℕ) (t : ℕ),
          (if Needed F ε Yev Ycal T ω (b, h, i, m, ℓ, t) then (1 : ℝ≥0∞) else 0) :=
        tsum_congr fun h => tsum_congr fun i => ENNReal.tsum_comm
    _ = ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω := by
        refine tsum_congr fun h => ?_
        rw [tsum_fintype]
        refine sum_congr rfl fun i _ => ?_
        simp_rw [step]
        rw [tsum_eq_sum (s := range (h + 1))
          (fun m hm => if_neg (fun h' => hm (mem_range.2 (Nat.lt_succ_of_le h'))))]
        exact sum_congr rfl fun m hm => if_pos (Nat.lt_succ_iff.1 (mem_range.1 hm))

open Classical in
/-- **For a faithful schedule, the number of steps of the sequential run is the cost
functional of the theorems**: the number of executed slots equals
`∑_h ∑_{i, m ≤ h} N_{h,i,m}` on every path, so `eq:main-gap-cost` in `main_gap_exact_seq`
bounds `N_init` plus the expected number of observations of the sequential run. -/
theorem executed_count (F : Family K α) (ε : ℝ) {T : ℕ → ℕ → ℝ}
    (hF : Faithful F ε θ Y τ T) (ω : Ω) :
    ∑' σ : Slot K, (if τ σ ω ≠ ⊤ then (1 : ℝ≥0∞) else 0) =
      ∑' h, ∑ i, ∑ m ∈ range (h + 1),
        NcallE F ε (evOf (seqTab θ Y τ)) (calOf (seqTab θ Y τ)) T h i m ω := by
  rw [← needed_count]
  refine tsum_congr fun σ => ?_
  by_cases h : τ σ ω ≠ ⊤
  · rw [if_pos h, if_pos ((hF ω σ).1 h)]
  · rw [if_neg h, if_neg (fun hN => h ((hF ω σ).2 hN))]

end seq

/-! ### Sequential environments -/

section env

variable {μ : Measure Ω} {θ s : Fin K → ℝ} {𝒢 : Filtration ℕ m0}

lemma sum_indicator_arm (J : Ω → Fin K) (g : Fin K → Ω → ℝ) (ω : Ω) :
    ∑ i, {ω | J ω = i}.indicator (g i) ω = g (J ω) ω := by
  rw [Finset.sum_eq_single (J ω)]
  · exact Set.indicator_of_mem (show ω ∈ {ω | J ω = J ω} from rfl) _
  · intro i _ hi
    exact Set.indicator_of_notMem (fun h : J ω = i => hi h.symm) _
  · intro h
    exact absurd (mem_univ _) h

/-- **A potential-outcome environment gives a sequential experiment for every predictable
coordinate rule.**  `R n i` is the response that step `n` would produce if coordinate `i` were
queried: `𝒢 (n+1)`-measurable, in `[0,1]`, with conditional mean `θ_i` given `𝒢 n`.  For any
rule `I n` decided by the history `𝒢 n`, the realised responses `Y n = R n (I n)` satisfy
`SeqExp`. -/
theorem seqExp_of_potential [IsFiniteMeasure μ] {R : ℕ → Fin K → Ω → ℝ}
    (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRmean : ∀ n i, μ[R n i | 𝒢 n] =ᵐ[μ] fun _ => θ i) {I : ℕ → Ω → Fin K}
    (hI : ∀ n i, MeasurableSet[𝒢 n] {ω | I n ω = i}) :
    SeqExp μ θ 𝒢 I (fun n ω => R n (I n ω) ω) where
  arm_pred := hI
  adapted n := NewDF.measurable_dep (fun i => 𝒢.mono (Nat.le_succ n) _ (hI n i)) (hRm n)
  range n ω := hRr n _ ω
  mean n := by
    have e : (fun ω => R n (I n ω) ω) = ∑ i, {ω | I n ω = i}.indicator (R n i) := by
      funext ω
      rw [Finset.sum_apply, sum_indicator_arm]
    have hint : ∀ i, Integrable (R n i) μ := fun i =>
      CloseC10.integrable_of_abs_le (C := 1) ((hRm n i).mono (𝒢.le _) le_rfl) fun ω => by
        rw [abs_le]; constructor <;> linarith [(hRr n i ω).1, (hRr n i ω).2]
    have hIm : ∀ i, MeasurableSet {ω | I n ω = i} := fun i => 𝒢.le n _ (hI n i)
    rw [e]
    have h1 := condExp_finsetSum (μ := μ) (s := univ)
      (f := fun i => {ω | I n ω = i}.indicator (R n i))
      (fun i _ => (hint i).indicator (hIm i)) (𝒢 n)
    filter_upwards [h1, ae_all_iff.2 fun i => condExp_indicator (hint i) (hI n i),
      ae_all_iff.2 fun i => hRmean n i] with ω a b c
    rw [a, Finset.sum_apply]
    simp_rw [b]
    rw [sum_indicator_arm (fun ω => I n ω) (fun i => μ[R n i | 𝒢 n]) ω]
    exact c _

/-- The variance bounds of the sequential experiment from those of the potential outcomes. -/
theorem seqVar_of_potential [IsFiniteMeasure μ] (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {R : ℕ → Fin K → Ω → ℝ} (hRm : ∀ n i, Measurable[𝒢 (n + 1)] (R n i))
    (hRr : ∀ n i ω, R n i ω ∈ Set.Icc (0 : ℝ) 1)
    (hRvar : ∀ n i, μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => s i)
    {I : ℕ → Ω → Fin K} (hI : ∀ n i, MeasurableSet[𝒢 n] {ω | I n ω = i}) :
    SeqVar μ θ s 𝒢 I (fun n ω => R n (I n ω) ω) := by
  intro n
  have e : (fun ω => (R n (I n ω) ω - θ (I n ω)) ^ 2) =
      ∑ i, {ω | I n ω = i}.indicator (fun ω => (R n i ω - θ i) ^ 2) := by
    funext ω
    rw [Finset.sum_apply, sum_indicator_arm (fun ω => I n ω) (fun i ω => (R n i ω - θ i) ^ 2)]
  have hint : ∀ i, Integrable (fun ω => (R n i ω - θ i) ^ 2) μ := fun i =>
    CloseC10.integrable_of_abs_le (C := 1)
      ((((hRm n i).mono (𝒢.le _) le_rfl).sub_const _).pow_const 2) fun ω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |R n i ω - θ i| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [(hRr n i ω).1, (hRr n i ω).2, (hθ i).1, (hθ i).2]
        calc (R n i ω - θ i) ^ 2 = |R n i ω - θ i| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 1 := one_pow 2
  have hIm : ∀ i, MeasurableSet {ω | I n ω = i} := fun i => 𝒢.le n _ (hI n i)
  rw [e]
  have h1 := condExp_finsetSum (μ := μ) (s := univ)
    (f := fun i => {ω | I n ω = i}.indicator (fun ω => (R n i ω - θ i) ^ 2))
    (fun i _ => (hint i).indicator (hIm i)) (𝒢 n)
  filter_upwards [h1, ae_all_iff.2 fun i => condExp_indicator (hint i) (hI n i),
    ae_all_iff.2 fun i => hRvar n i] with ω a b c
  rw [a, Finset.sum_apply]
  simp_rw [b]
  rw [sum_indicator_arm (fun ω => I n ω) (fun i => μ[fun ω => (R n i ω - θ i) ^ 2 | 𝒢 n]) ω]
  exact c _

/-- History filtration of the Bernoulli sequential environment: `bernG n` is generated by the
potential responses of the steps `< n`. -/
def bernG : Filtration ℕ (inferInstance : MeasurableSpace (Slot K → ℝ)) where
  seq n := sig bernObs {σ : Slot K | σ.2.1 < n}
  mono' := fun a b hab => sig_mono bernObs fun σ (hσ : σ.2.1 < a) => lt_of_lt_of_le hσ hab
  le' := fun n => sig_le bernObs measurable_bernObs _

/-- Potential response of step `n` for coordinate `i` in the Bernoulli environment. -/
def bernR (n : ℕ) (i : Fin K) : (Slot K → ℝ) → ℝ := bernObs (false, n, i, 0, 0, 0)

/-- **A concrete sequential environment**: on `bernSpace θ` the potential responses `bernR n i`
are independent Bernoulli(`θ_i`); for *every* coordinate rule decided by the history, the
realised run is a sequential experiment (`SeqExp`) with variance bounds `θ_i (1 - θ_i)`
(`SeqVar`).  So the hypotheses `SeqExp`, `SeqVar` of the bridge hold for genuinely adaptive
sequential runs. -/
theorem bern_seqExp {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {I : ℕ → (Slot K → ℝ) → Fin K} (hI : ∀ n i, MeasurableSet[bernG n] {ω | I n ω = i}) :
    SeqExp (bernSpace θ) θ bernG I (fun n ω => bernR n (I n ω) ω) ∧
    SeqVar (bernSpace θ) θ (fun i => θ i * (1 - θ i)) bernG I
      (fun n ω => bernR n (I n ω) ω) := by
  have hRm : ∀ n (i : Fin K), Measurable[(bernG (K := K)) (n + 1)] (bernR n i) := fun n i =>
    measurable_sig bernObs (S := {σ : Slot K | σ.2.1 < n + 1}) (Nat.lt_succ_self n)
  have hRr : ∀ n (i : Fin K) ω, bernR n i ω ∈ Set.Icc (0 : ℝ) 1 := fun n i ω =>
    bernObs_range _ ω
  refine ⟨seqExp_of_potential hRm hRr (fun n i => ?_) hI,
    seqVar_of_potential hθ hRm hRr (fun n i => ?_) hI⟩
  · have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs
      (σ0 := (false, n, i, 0, 0, 0)) (S := {σ : Slot K | σ.2.1 < n})
      (fun h => lt_irrefl n h) measurable_id
    simp only [id] at h1
    rw [bernObs_mean hθ] at h1
    exact h1
  · have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs
      (σ0 := (false, n, i, 0, 0, 0)) (S := {σ : Slot K | σ.2.1 < n})
      (fun h => lt_irrefl n h) (g := fun x => (x - θ i) ^ 2)
      ((measurable_id.sub_const _).pow_const 2)
    filter_upwards [h1] with ω hω
    show (bernSpace θ)[fun ω => (bernObs (false, n, i, 0, 0, 0) ω - θ i) ^ 2 |
      sig bernObs {σ : Slot K | σ.2.1 < n}] ω ≤ θ i * (1 - θ i)
    rw [hω]
    exact bernObs_var hθ false n i 0 0 0

/-! ### A schedule instance (joint satisfiability of `SeqExp` and `Sched`) -/

/-- Execution times of the round-robin opening schedule: the calibration and the evaluation
observation of stage `0` of the calls `(0, i, 0)` are taken at the steps `2i` and `2i + 1`;
no other slot is executed. -/
def toyC (σ : Slot K) : WithTop ℕ :=
  if σ.2.1 = 0 ∧ σ.2.2.2.1 = 0 ∧ σ.2.2.2.2.1 = 0 ∧ σ.2.2.2.2.2 = 0 then
    ((2 * σ.2.2.1.val + (if σ.1 then 1 else 0) : ℕ) : WithTop ℕ)
  else ⊤

/-- Coordinate rule of the opening schedule: steps `2i`, `2i + 1` query coordinate `i`. -/
def toyI [NeZero K] (n : ℕ) : Fin K := Fin.ofNat K (n / 2)

/-- The opening schedule is a schedule (for any filtration): the hypotheses `Sched` are
satisfiable, jointly with `SeqExp`/`SeqVar` on the Bernoulli environment (`toy_seq`).  It is
not the full run of the policy (it stops after the first stage of the first round). -/
theorem toy_sched [NeZero K] (𝒢 : Filtration ℕ m0) :
    Sched 𝒢 (fun n (_ : Ω) => toyI (K := K) n) (fun σ _ => toyC σ) where
  st σ := fun i => MeasurableSet.const _
  arm σ ω n h := by
    have h' : toyC σ = (n : WithTop ℕ) := h
    by_cases hc : σ.2.1 = 0 ∧ σ.2.2.2.1 = 0 ∧ σ.2.2.2.2.1 = 0 ∧ σ.2.2.2.2.2 = 0
    · rw [toyC, if_pos hc] at h'
      have h2 : 2 * σ.2.2.1.val + (if σ.1 then 1 else 0) = n := by exact_mod_cast h'
      have h3 : n / 2 = σ.2.2.1.val := by
        split_ifs at h2 <;> omega
      apply Fin.ext
      show (n / 2) % K = σ.2.2.1.val
      rw [h3, Nat.mod_eq_of_lt σ.2.2.1.isLt]
    · rw [toyC, if_neg hc] at h'
      exact absurd h'.symm WithTop.coe_ne_top
  ev_succ h i m ℓ t ω := Or.inr (if_neg fun hc => Nat.succ_ne_zero t hc.2.2.2)
  cal_succ h i m ℓ t ω := Or.inr (if_neg fun hc => Nat.succ_ne_zero t hc.2.2.2)
  cal_ev h i m ℓ t ω := by
    by_cases hc : h = 0 ∧ m = 0 ∧ ℓ = 0 ∧ t = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      right
      show toyC (false, 0, i, 0, 0, 0) < toyC (true, 0, i, 0, 0, 0)
      simp [toyC]
      exact_mod_cast Nat.lt_succ_self (2 * (i : ℕ))
    · exact Or.inl (if_neg hc)
  rounds b b' h i m ℓ j m' ℓ' t hm' ω := by
    have ht : toyC (b, h, i, m, ℓ, 0) = ⊤ := if_neg fun hc => by
      have : m = 0 := hc.2.1
      omega
    show toyC (b', h, j, m', ℓ', t) = ⊤ ∨ toyC (b', h, j, m', ℓ', t) < toyC (b, h, i, m, ℓ, 0)
    rw [ht]
    exact (eq_or_ne _ _).imp id lt_top_iff_ne_top.2
  epochs b b' h i m ℓ h' j m' ℓ' t hh' ω := by
    have ht : toyC (b, h, i, m, ℓ, 0) = ⊤ := if_neg fun hc => by
      have : h = 0 := hc.1
      omega
    show toyC (b', h', j, m', ℓ', t) = ⊤ ∨ toyC (b', h', j, m', ℓ', t) < toyC (b, h, i, m, ℓ, 0)
    rw [ht]
    exact (eq_or_ne _ _).imp id lt_top_iff_ne_top.2

/-- **Joint satisfiability of the hypotheses of the bridge** (`SeqExp`, `SeqVar`, `Sched`) on
the Bernoulli sequential environment, with the round-robin opening schedule. -/
theorem toy_seq [NeZero K] {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    SeqExp (bernSpace θ) θ bernG (fun n _ => toyI (K := K) n)
      (fun n ω => bernR n (toyI n) ω) ∧
    SeqVar (bernSpace θ) θ (fun i => θ i * (1 - θ i)) bernG (fun n _ => toyI (K := K) n)
      (fun n ω => bernR n (toyI n) ω) ∧
    Sched (bernG (K := K)) (fun n _ => toyI (K := K) n) (fun σ _ => toyC σ) :=
  ⟨(bern_seqExp hθ (I := fun n _ => toyI n) fun n i => MeasurableSet.const _).1,
    (bern_seqExp hθ (I := fun n _ => toyI n) fun n i => MeasurableSet.const _).2,
    toy_sched _⟩

end env

/-! ### Independent arms: each arm an i.i.d. stream -/

section streams

variable [NeZero K] {α : Type*} {μ : Measure Ω} {θ s : Fin K → ℝ}

/-- Position in its arm's stream read by a slot (an injective code of `(b, h, m, ℓ, t)`). -/
def slotCode (σ : Slot K) : ℕ := Encodable.encode (σ.1, σ.2.1, σ.2.2.2)

/-- **The table of the independent-arms experiment is the streams, relabelled**: slot
`(b, h, i, m, ℓ, t)` reads the entry `slotCode σ` of the stream of arm `i`. -/
def streamTab (Z : Fin K → ℕ → Ω → ℝ) : Slot K → Ω → ℝ := fun σ => Z σ.2.2.1 (slotCode σ)

lemma slot_stream_injective : Function.Injective fun σ : Slot K => (σ.2.2.1, slotCode σ) := by
  rintro ⟨b, h, i, m, ℓ, t⟩ ⟨b', h', i', m', ℓ', t'⟩ heq
  simp only [Prod.mk.injEq, slotCode] at heq
  obtain ⟨rfl, h2⟩ := heq
  have h3 := Encodable.encode_injective h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
  rfl

/-- **The independent-arms case: the contracts.**  Each arm `i` is a stream `Z i 0, Z i 1, …`
of `[0,1]`-valued observations with mean `θ_i` and variance at most `s_i`, all stream entries
independent (i.i.d. streams are a special case).  Then the table `streamTab Z` satisfies the
observation and cost contracts of `CloseC12`, with the explicit filtrations `evFil`,
`calFil`. -/
theorem stream_contracts [IsProbabilityMeasure μ] {Z : Fin K → ℕ → Ω → ℝ}
    (hI : iIndepFun (fun p : Fin K × ℕ => Z p.1 p.2) μ) (hZm : ∀ i k, Measurable (Z i k))
    (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i k, ∫ ω, Z i k ω ∂μ = θ i)
    (hvar : ∀ i k, ∫ ω, (Z i k ω - θ i) ^ 2 ∂μ ≤ s i) :
    EpochContract μ θ (evOf (streamTab Z)) (calOf (streamTab Z))
      (evFil (streamTab Z) fun σ => hZm σ.2.2.1 (slotCode σ)) ∧
    EpochCostContract μ θ s (evOf (streamTab Z)) (calOf (streamTab Z))
      (evFil (streamTab Z) fun σ => hZm σ.2.2.1 (slotCode σ))
      (calFil (streamTab Z) fun σ => hZm σ.2.2.1 (slotCode σ)) :=
  ⟨indep_epochContract (hI.precomp slot_stream_injective) _ (fun σ ω => hZr _ _ ω)
      (fun b h i m ℓ t => hmean i _),
    indep_epochCostContract (hI.precomp slot_stream_injective) _
      (fun b h i m ℓ t => hmean i _) (fun b h i m ℓ t => hvar i _)⟩

/-- **`thm:main-gap-exact` for independent arms (each arm an i.i.d. stream).**  The four
clauses of `main_gap_exact` for the restarted policy reading its observations from the streams
(`streamTab`).  No contract hypothesis: independence, range, means and variances of the
streams only. -/
theorem main_gap_exact_streams [IsProbabilityMeasure μ] (F : Family K α) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    {Z : Fin K → ℕ → Ω → ℝ}
    (hI : iIndepFun (fun p : Fin K × ℕ => Z p.1 p.2) μ) (hZm : ∀ i k, Measurable (Z i k))
    (hZr : ∀ i k ω, Z i k ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i k, ∫ ω, Z i k ω ∂μ = θ i)
    (hvar : ∀ i k, ∫ ω, (Z i k ω - θ i) ^ 2 ∂μ ≤ s i)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    MainGapClaim μ F ε δ θ s (evOf (streamTab Z)) (calOf (streamTab Z)) T Ninit :=
  main_gap_exact F hK2 hε hε4 hδ hδ2 hθ hs (stream_contracts hI hZm hZr hmean hvar).1
    (stream_contracts hI hZm hZr hmean hvar).2 hT hNi

end streams

end SeqMain

end

end JointRootCert.FinalGap

/-!
# Joint-satisfiability instance of the hypothesis bundle of `thm:c10-completion`

`CloseC10.c10_completion` (and `c10_safety_policy`, `c10_completion_hoeffding`) take a long bundle
of hypotheses about an abstract combined policy.  Here the manuscript's fallback policy is built
on the product space of independent Bernoulli observations (`CloseC12.bernSpace`), every
hypothesis of the bundle is proved for it, and the theorems are applied: the resulting statements
have only parameters as hypotheses.

The policy (terminals `Fin K`, actions `A = Fin K` with support `{a}`):
* epoch `j` samples every terminal `n_j = ⌈2^j / K⌉` times in round-robin order (pilot block),
  takes the least-index maximiser `a` of the pilot means, proposes the action `a` with the point
  mixture `e_a`, and validates with the uniform design `w = 1/K` (again `n_j` round-robin
  observations per terminal);
* the block returns iff the combined test `eq:c10-test` passes at
  `T_j = log ((j+2)/α_j)`; otherwise the next epoch is attempted.
-/

namespace JointRootCert.FinalGap.InstC10

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewDF JointRootCert.NewC10 JointRootCert.CloseC10 JointRootCert.CloseC12

/-! ### Generic measurability helpers -/

section helpers

variable {Ω : Type*} {m : MeasurableSpace Ω}

lemma measurable_ybar {ι : Type*} [DecidableEq ι] (I : ℕ → ι) (N : ℕ) {y : ℕ → Ω → ℝ}
    (hy : ∀ t, Measurable[m] (y t)) (i : ι) :
    Measurable[m] fun ω => ybar I N (fun t => y t ω) i := by
  unfold ybar
  exact (Finset.measurable_sum _ fun t _ => hy t).div measurable_const

lemma measurable_muhat {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (I : ℕ → ι) (N : ℕ)
    {y : ℕ → Ω → ℝ} (hy : ∀ t, Measurable[m] (y t)) :
    Measurable[m] fun ω => muhat g I N (fun t => y t ω) := by
  unfold muhat
  exact Finset.measurable_sum _ fun i _ => (measurable_ybar I N hy i).const_mul (g i)

lemma measurable_Qres {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (I : ℕ → ι) (N : ℕ)
    {c : Ω → ι → ℝ} (hc : ∀ i, Measurable[m] fun ω => c ω i)
    {y : ℕ → Ω → ℝ} (hy : ∀ t, Measurable[m] (y t)) :
    Measurable[m] fun ω => Qres g I N (c ω) (fun t => y t ω) := by
  unfold Qres
  exact Finset.measurable_sum _ fun t _ =>
    (((hy t).sub (hc (I t))).pow_const 2).const_mul (wgt g I N t ^ 2)

lemma measurable_RE (b T : ℝ) (j : ℕ) : Measurable fun Q : ℝ => RE b Q T j := by
  refine measurable_of_Ioi fun a => ?_
  have e : (fun Q : ℝ => RE b Q T j) ⁻¹' Set.Ioi a =
      ⋂ k ∈ range (j + 1), {Q : ℝ | a < lam b k * Q + T / lam b k} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iInter, Set.mem_ofPred_eq]
    unfold RE
    exact Finset.lt_inf'_iff _
  rw [e]
  exact Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_lt measurable_const ((measurable_id.const_mul _).add_const _)

lemma measurableSet_imp (c : Prop) {P : Ω → Prop} (h : MeasurableSet[m] {ω | P ω}) :
    MeasurableSet[m] {ω | c → P ω} := by
  by_cases hc : c
  · simpa [hc] using h
  · simp [hc]

end helpers

variable {K : ℕ} [NeZero K]

/-! ### Least-index argmax -/

/-- The least index maximising `v`. -/
noncomputable def amax (v : Fin K → ℝ) : Fin K :=
  (univ.filter fun a => ∀ i, v i ≤ v a).min' (by
    obtain ⟨a, ha⟩ := Finite.exists_max v
    exact ⟨a, mem_filter.2 ⟨mem_univ a, ha⟩⟩)

lemma amax_spec (v : Fin K → ℝ) (i : Fin K) : v i ≤ v (amax v) :=
  (mem_filter.1 (min'_mem (univ.filter fun a => ∀ i, v i ≤ v a) _)).2 i

lemma amax_eq_iff (v : Fin K → ℝ) (a : Fin K) :
    amax v = a ↔ (∀ i, v i ≤ v a) ∧ ∀ b, (∀ i, v i ≤ v b) → a ≤ b := by
  unfold amax
  rw [Finset.min'_eq_iff]
  simp

lemma measurableSet_amax {Ω : Type*} {m : MeasurableSpace Ω} {v : Ω → Fin K → ℝ}
    (hv : ∀ i, Measurable[m] fun ω => v ω i) (a : Fin K) :
    MeasurableSet[m] {ω | amax (v ω) = a} := by
  have hM : ∀ b, MeasurableSet[m] {ω | ∀ i, v ω i ≤ v ω b} := fun b => by
    have : {ω | ∀ i, v ω i ≤ v ω b} = ⋂ i, {ω | v ω i ≤ v ω b} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (hv i) (hv b)
  have : {ω | amax (v ω) = a} = {ω | ∀ i, v ω i ≤ v ω a} ∩
      ⋂ b, ({ω | ∀ i, v ω i ≤ v ω b}ᶜ ∪ {_ω | a ≤ b}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff]
    rw [amax_eq_iff]
    exact and_congr_right fun _ => forall_congr' fun b => imp_iff_not_or
  rw [this]
  exact (hM a).inter (MeasurableSet.iInter fun b => (hM b).compl.union (MeasurableSet.const _))

/-! ### Round-robin order and epoch sizes -/

/-- Round-robin sampling order. -/
def rr (K : ℕ) [NeZero K] (t : ℕ) : Fin K := ⟨t % K, Nat.mod_lt _ (NeZero.pos K)⟩

lemma cnt_rr (n : ℕ) (i : Fin K) : cnt (rr K) (K * n) i = n := by
  unfold cnt
  have hK := NeZero.pos K
  conv_rhs => rw [← card_range n]
  refine card_bij' (fun t _ => t / K) (fun s _ => K * s + i) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, mem_range] at ht
    rw [mem_range]
    exact Nat.div_lt_of_lt_mul ht.1
  · intro s hs
    rw [mem_range] at hs
    rw [mem_filter, mem_range]
    refine ⟨?_, ?_⟩
    · have h1 : K * (s + 1) ≤ K * n := Nat.mul_le_mul_left K hs
      have h2 : K * (s + 1) = K * s + K := by ring
      have := i.2
      omega
    · apply Fin.ext
      show (K * s + i) % K = i
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  · intro t ht
    rw [mem_filter, mem_range] at ht
    have h : (i : ℕ) = t % K := by rw [← ht.2]; rfl
    show K * (t / K) + i = t
    rw [h]
    exact Nat.div_add_mod t K
  · intro s _
    show (K * s + i) / K = s
    rw [Nat.mul_add_div hK, Nat.div_eq_of_lt i.2, add_zero]

/-- Per-terminal sample size of epoch `j`: `n_j = ⌈2^j / K⌉`. -/
noncomputable def nj (K j : ℕ) : ℕ := ⌈(2 : ℝ) ^ j / (K : ℝ)⌉₊

omit [NeZero K] in
lemma nj_ge (j : ℕ) : (2 : ℝ) ^ j / (K : ℝ) ≤ (nj K j : ℝ) := Nat.le_ceil _

lemma Kpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (NeZero.pos K)

lemma nj_pos (j : ℕ) : 0 < nj K j :=
  Nat.ceil_pos.2 (div_pos (by positivity) Kpos)

lemma nj_le (j : ℕ) : (nj K j : ℝ) ≤ 2 ^ j := by
  have h : nj K j ≤ 2 ^ j := by
    refine Nat.ceil_le.2 ?_
    push_cast
    exact div_le_self (by positivity) (by exact_mod_cast NeZero.pos K)
  exact_mod_cast h

lemma K_mul_nj_le (j : ℕ) : ((K * nj K j : ℕ) : ℝ) ≤ 2 ^ j + (K : ℝ) := by
  have hK := Kpos (K := K)
  have h : (nj K j : ℝ) < 2 ^ j / (K : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hK.le)
  have h2 : (K : ℝ) * (nj K j : ℝ) ≤ (K : ℝ) * (2 ^ j / (K : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left h.le hK.le
  have h3 : (K : ℝ) * (2 ^ j / (K : ℝ) + 1) = 2 ^ j + (K : ℝ) := by
    field_simp
  push_cast
  linarith

/-! ### Slots, filtrations, observations -/

/-- Slot of the `t`-th pilot observation of epoch `j`. -/
def pSlot (j t : ℕ) : Slot K := (false, j, rr K t, 0, 0, t)

/-- Slot of the `t`-th validation observation of epoch `j`. -/
def vSlot (j t : ℕ) : Slot K := (true, j, rr K t, 0, 0, t)

/-- Slots of the epochs before `j`. -/
def ePast (j : ℕ) : Set (Slot K) := {σ | σ.2.1 < j}

/-- Past of the `t`-th pilot observation of epoch `j`. -/
def pPast (j t : ℕ) : Set (Slot K) :=
  {σ | σ.2.1 < j ∨ (σ.2.1 = j ∧ σ.1 = false ∧ σ.2.2.2.2.2 < t)}

/-- Past of the `t`-th validation observation of epoch `j` (contains the whole pilot block). -/
def vPast (j t : ℕ) : Set (Slot K) :=
  {σ | σ.2.1 < j ∨ (σ.2.1 = j ∧ (σ.1 = false ∨ σ.2.2.2.2.2 < t))}

/-- Filtration of the pilot block of epoch `j`. -/
def pFil (j : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Slot K → ℝ)) where
  seq t := sig bernObs (pPast j t)
  mono' := fun _ _ hab => sig_mono _ fun _ hσ =>
    hσ.imp id fun h => ⟨h.1, h.2.1, lt_of_lt_of_le h.2.2 hab⟩
  le' := fun _ => sig_le _ measurable_bernObs _

/-- Filtration of the validation block of epoch `j`. -/
def vFil (j : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Slot K → ℝ)) where
  seq t := sig bernObs (vPast j t)
  mono' := fun _ _ hab => sig_mono _ fun _ hσ =>
    hσ.imp id fun h => ⟨h.1, h.2.imp id fun h' => lt_of_lt_of_le h' hab⟩
  le' := fun _ => sig_le _ measurable_bernObs _

/-- Pilot observations. -/
def Yp (j t : ℕ) (ω : Slot K → ℝ) : ℝ := bernObs (pSlot j t) ω

/-- Validation observations. -/
def Yv (j t : ℕ) (ω : Slot K → ℝ) : ℝ := bernObs (vSlot j t) ω

lemma pSlot_notMem (j t : ℕ) : pSlot (K := K) j t ∉ pPast j t := by
  rintro (h | h)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2.2

lemma vSlot_notMem (j t : ℕ) : vSlot (K := K) j t ∉ vPast j t := by
  rintro (h | ⟨_, h | h⟩)
  · exact lt_irrefl _ h
  · simp [vSlot] at h
  · exact lt_irrefl _ h

section contracts

variable {θ : Fin K → ℝ}

/-- The pilot block of epoch `j` satisfies the observation contract `eq:c9-model`. -/
lemma pContract (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (j : ℕ) :
    Contract (bernSpace θ) (pFil j) (Yp j) θ (fun _ => rr K) (fun _ => K * nj K j) where
  meas t := measurable_sig bernObs (S := pPast j (t + 1))
    (Or.inr ⟨rfl, rfl, Nat.lt_succ_self t⟩)
  mem t ω := bernObs_range _ ω
  mean t := by
    have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs (pSlot_notMem j t)
      measurable_id
    simp only [id] at h1
    rw [show ∫ ω, bernObs (pSlot j t) ω ∂bernSpace θ = θ (rr K t) from
      bernObs_mean hθ false j (rr K t) 0 0 t] at h1
    exact h1
  order t i := MeasurableSet.const _
  len n := MeasurableSet.const _

/-- The validation block of epoch `j` satisfies the observation contract `eq:c9-model`. -/
lemma vContract (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (j : ℕ) :
    Contract (bernSpace θ) (vFil j) (Yv j) θ (fun _ => rr K) (fun _ => K * nj K j) where
  meas t := measurable_sig bernObs (S := vPast j (t + 1))
    (Or.inr ⟨rfl, Or.inr (Nat.lt_succ_self t)⟩)
  mem t ω := bernObs_range _ ω
  mean t := by
    have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs (vSlot_notMem j t)
      measurable_id
    simp only [id] at h1
    rw [show ∫ ω, bernObs (vSlot j t) ω ∂bernSpace θ = θ (rr K t) from
      bernObs_mean hθ true j (rr K t) 0 0 t] at h1
    exact h1
  order t i := MeasurableSet.const _
  len n := MeasurableSet.const _

lemma pVar (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (j t : ℕ) :
    condExp (pFil j t) (bernSpace θ) (fun ω => (Yp j t ω - θ (rr K t)) ^ 2)
      ≤ᵐ[bernSpace θ] fun _ => (1 / 4 : ℝ) := by
  have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs (pSlot_notMem j t)
    (g := fun x => (x - θ (rr K t)) ^ 2) ((measurable_id.sub_const _).pow_const 2)
  filter_upwards [h1] with ω hω
  show (condExp (sig bernObs (pPast j t)) (bernSpace θ)
    (fun ω => (bernObs (pSlot j t) ω - θ (rr K t)) ^ 2)) ω ≤ 1 / 4
  rw [hω]
  exact (bernObs_var hθ false j (rr K t) 0 0 t).trans (bern_var_range hθ _).2

lemma vVar (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (j t : ℕ) :
    condExp (vFil j t) (bernSpace θ) (fun ω => (Yv j t ω - θ (rr K t)) ^ 2)
      ≤ᵐ[bernSpace θ] fun _ => (1 / 4 : ℝ) := by
  have h1 := condExp_sig (iIndepFun_bernObs θ) measurable_bernObs (vSlot_notMem j t)
    (g := fun x => (x - θ (rr K t)) ^ 2) ((measurable_id.sub_const _).pow_const 2)
  filter_upwards [h1] with ω hω
  show (condExp (sig bernObs (vPast j t)) (bernSpace θ)
    (fun ω => (bernObs (vSlot j t) ω - θ (rr K t)) ^ 2)) ω ≤ 1 / 4
  rw [hω]
  exact (bernObs_var hθ true j (rr K t) 0 0 t).trans (bern_var_range hθ _).2

end contracts

/-! ### The policy -/

/-- Supports: action `a` retains the single terminal `a`. -/
abbrev supp1 : Fin K → Finset (Fin K) := fun a => {a}

omit [NeZero K] in
/-- For `K ≥ 2` every action has outsiders, so the test is not vacuous. -/
lemma exists_outsider (hK : 2 ≤ K) (a : Fin K) : ∃ z, z ∉ supp1 a := by
  have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
  obtain ⟨z, hz⟩ := exists_ne a
  exact ⟨z, fun h => hz (mem_singleton.1 h)⟩

/-- Pilot means of epoch `j`. -/
noncomputable def pbar (j : ℕ) (ω : Slot K → ℝ) : Fin K → ℝ :=
  ybar (rr K) (K * nj K j) (fun t => Yp j t ω)

/-- Proposed action of epoch `j`: the pilot argmax. -/
noncomputable def act (j : ℕ) (ω : Slot K → ℝ) : Fin K := amax (pbar j ω)

/-- Point mass at `a`. -/
def pt (a : Fin K) : Fin K → ℝ := fun y => if a = y then 1 else 0

/-- The mixtures of epoch `j`: the point mass at the proposed action, for every outsider. -/
noncomputable def pmix (j : ℕ) (ω : Slot K → ℝ) : Fin K → Fin K → ℝ := fun _ => pt (act j ω)

lemma act_spec (j : ℕ) (ω : Slot K → ℝ) (z : Fin K) : pbar j ω z ≤ pbar j ω (act j ω) :=
  amax_spec _ z

omit [NeZero K] in
lemma isMix_pt (a : Fin K) : IsMix (supp1 a) (pt a) where
  nonneg i := by unfold pt; split_ifs <;> norm_num
  supp i hi := by
    have h : ¬ a = i := fun h => hi (mem_singleton.2 h.symm)
    simp [pt, h]
  sum := by simp [pt]

omit [NeZero K] in
lemma contrast_dot_pt (a z : Fin K) (v : Fin K → ℝ) :
    ∑ i, NewDF.contrast (pt a) z i * v i = v z - v a := by
  simp only [NewDF.contrast, pt, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', sum_ite_eq, mem_univ, ite_true]

omit [NeZero K] in
lemma abs_contrast_pt_le (a z i : Fin K) : |NewDF.contrast (pt a) z i| ≤ 1 := by
  unfold NewDF.contrast pt
  split_ifs <;> norm_num

omit [NeZero K] in
lemma sum_sq_contrast_pt_le (a z : Fin K) : ∑ i, NewDF.contrast (pt a) z i ^ 2 ≤ 2 := by
  have h : ∀ i, NewDF.contrast (pt a) z i ^ 2
      ≤ (if i = z then (1 : ℝ) else 0) + (if a = i then (1 : ℝ) else 0) := by
    intro i
    unfold NewDF.contrast pt
    split_ifs <;> norm_num
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib]
  simp
  norm_num

/-- Measurability of the pilot means in the planning history of the validation block. -/
lemma hpil (j : ℕ) (i : Fin K) :
    Measurable[vFil (K := K) j 0] fun ω => ybar (rr K) (K * nj K j) (fun t => Yp j t ω) i :=
  measurable_ybar (rr K) _
    (fun _ => measurable_sig bernObs (S := vPast j 0) (Or.inr ⟨rfl, Or.inl rfl⟩)) i

lemma hact (j : ℕ) (a : Fin K) : MeasurableSet[vFil (K := K) j 0] {ω | act j ω = a} :=
  measurableSet_amax (v := fun ω => pbar j ω) (hpil j) a

lemma hp (j : ℕ) (z y : Fin K) : Measurable[vFil (K := K) j 0] fun ω => pmix j ω z y := by
  show Measurable[vFil (K := K) j 0] fun ω => if act j ω = y then (1 : ℝ) else 0
  exact Measurable.ite (hact j y) measurable_const measurable_const

lemma hmix (j : ℕ) (ω : Slot K → ℝ) (z : Fin K) (_ : z ∉ supp1 (act j ω)) :
    IsMix (supp1 (act j ω)) (pmix j ω z) := isMix_pt _

/-- The pilot margin of the argmax action is at least `ε`. -/
lemma margin_ge (ε : ℝ) (j : ℕ) (ω : Slot K → ℝ) (z : Fin K) :
    ε ≤ ε - ∑ i, NewDF.contrast (pmix j ω z) z i * pbar j ω i := by
  rw [show pmix j ω z = pt (act j ω) from rfl, contrast_dot_pt]
  linarith [act_spec j ω z]

lemma hgate {ε : ℝ} (hε : 0 < ε) (j : ℕ) (ω : Slot K → ℝ) (z : Fin K)
    (_ : z ∉ supp1 (act j ω)) :
    ε / 2 ≤ ε - ∑ i, NewDF.contrast (pmix j ω z) z i * pbar j ω i := by
  linarith [margin_ge ε j ω z]

lemma hNp (j : ℕ) (_ω : Slot K → ℝ) (i : Fin K) :
    (2 : ℝ) ^ j / (Fintype.card (Fin K) : ℝ) ≤ (cnt (rr K) (K * nj K j) i : ℝ) := by
  rw [cnt_rr, Fintype.card_fin]
  exact nj_ge j

lemma hw (j : ℕ) (ω : Slot K → ℝ) (z : Fin K) (_ : z ∉ supp1 (act j ω)) (i : Fin K)
    (_ : NewDF.contrast (pmix j ω z) z i ≠ 0) :
    0 < 1 / (K : ℝ) ∧ (2 : ℝ) ^ j * (1 / (K : ℝ)) ≤ (cnt (rr K) (K * nj K j) i : ℝ) := by
  refine ⟨one_div_pos.2 Kpos, ?_⟩
  rw [cnt_rr, mul_one_div]
  exact nj_ge j

lemma hscore {ε : ℝ} (hε : 0 < ε) (j : ℕ) (ω : Slot K → ℝ) (z : Fin K)
    (_ : z ∉ supp1 (act j ω)) :
    cscore (NewDF.contrast (pmix j ω z) z) (fun _ => 1 / (K : ℝ))
      (ε - ∑ i, NewDF.contrast (pmix j ω z) z i * pbar j ω i)
        ≤ 2 * (Fintype.card (Fin K) : ℝ) / ε ^ 2 := by
  rw [Fintype.card_fin]
  have hK := Kpos (K := K)
  have hm := margin_ge ε j ω z
  unfold cscore
  have e : ∑ i, NewDF.contrast (pmix j ω z) z i ^ 2 / (1 / (K : ℝ))
      = (K : ℝ) * ∑ i, NewDF.contrast (pmix j ω z) z i ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  have h2 : ∑ i, NewDF.contrast (pmix j ω z) z i ^ 2 / (1 / (K : ℝ)) ≤ 2 * (K : ℝ) := by
    rw [e]
    have := sum_sq_contrast_pt_le (act j ω) z
    have h3 : (K : ℝ) * ∑ i, NewDF.contrast (pmix j ω z) z i ^ 2 ≤ (K : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left this hK.le
    linarith
  exact div_le_div₀ (by positivity) h2 (by positivity) (pow_le_pow_left₀ hε.le hm 2)

lemma hrange {ε : ℝ} (hε : 0 < ε) (j : ℕ) (ω : Slot K → ℝ) (z : Fin K)
    (_ : z ∉ supp1 (act j ω)) (i : Fin K) (_ : NewDF.contrast (pmix j ω z) z i ≠ 0) :
    |NewDF.contrast (pmix j ω z) z i| / (1 / (K : ℝ) *
        (ε - ∑ x, NewDF.contrast (pmix j ω z) z x * pbar j ω x))
      ≤ (Fintype.card (Fin K) : ℝ) / ε := by
  rw [Fintype.card_fin]
  have hK := Kpos (K := K)
  have hm := margin_ge ε j ω z
  have hK' : 0 < 1 / (K : ℝ) := one_div_pos.2 hK
  calc |NewDF.contrast (pmix j ω z) z i| / (1 / (K : ℝ) *
          (ε - ∑ x, NewDF.contrast (pmix j ω z) z x * pbar j ω x))
      ≤ 1 / (1 / (K : ℝ) * ε) :=
        div_le_div₀ zero_le_one (abs_contrast_pt_le _ _ _) (mul_pos hK' hε)
          (mul_le_mul_of_nonneg_left hm hK'.le)
    _ = (K : ℝ) / ε := by field_simp

lemma hNz (j : ℕ) (ω : Slot K → ℝ) (z : Fin K) (_ : z ∉ supp1 (act j ω)) :
    (cnt (rr K) (K * nj K j) z : ℝ) ≤ 2 ^ j := by
  rw [cnt_rr]
  exact nj_le j

lemma hcnt (j : ℕ) (ω : Slot K → ℝ) (z : Fin K) (_ : z ∉ supp1 (act j ω)) (i : Fin K)
    (_ : NewDF.contrast (pmix j ω z) z i ≠ 0) : 0 < cnt (rr K) (K * nj K j) i := by
  rw [cnt_rr]
  exact nj_pos j

lemma hcost (j : ℕ) (_ω : Slot K → ℝ) :
    ((K * nj K j : ℕ) : ℝ) + ((K * nj K j : ℕ) : ℝ)
      ≤ 2 * 2 ^ j + 2 * (Fintype.card (Fin K) : ℝ) := by
  rw [Fintype.card_fin]
  linarith [K_mul_nj_le (K := K) j]

/-- The budgets `T_j = log ((j+2)/α_j)`, `α_j = δ/((j+1)(j+2))` (`eq:c10-budget`). -/
noncomputable def Tb (δ : ℝ) (j : ℕ) : ℝ :=
  Real.log (((j : ℝ) + 2) / (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2))))

lemma Tb_le (δ : ℝ) (j : ℕ) :
    Tb δ j ≤ Real.log (((j : ℝ) + 2) / (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) + 1 := by
  unfold Tb
  linarith

/-- The acceptance event of epoch `j` (combined test `eq:c10-test`). -/
def accSet (ε δ : ℝ) (j : ℕ) : Set (Slot K → ℝ) :=
  {ω | Accept10 supp1 ε (Tb δ j) j (act j ω) (pmix j ω) (pbar j ω) (rr K) (K * nj K j)
    (fun t => Yv j t ω)}

/-- Epoch `j` is attempted iff all earlier epochs rejected. -/
def reach (ε δ : ℝ) : ℕ → Set (Slot K → ℝ)
  | 0 => Set.univ
  | j + 1 => reach ε δ j ∩ (accSet ε δ j)ᶜ

lemma measurableSet_accSet (ε δ : ℝ) (j : ℕ) :
    MeasurableSet[sig bernObs (ePast (K := K) (j + 1))] (accSet ε δ j) := by
  have hYp : ∀ t, Measurable[sig bernObs (ePast (K := K) (j + 1))] (Yp (K := K) j t) :=
    fun t => measurable_sig bernObs (S := ePast (j + 1)) (Nat.lt_succ_self j)
  have hYv : ∀ t, Measurable[sig bernObs (ePast (K := K) (j + 1))] (Yv (K := K) j t) :=
    fun t => measurable_sig bernObs (S := ePast (j + 1)) (Nat.lt_succ_self j)
  have hpb : ∀ i, Measurable[sig bernObs (ePast (K := K) (j + 1))] fun ω => pbar j ω i :=
    fun i => measurable_ybar (rr K) _ hYp i
  have hac : ∀ a, MeasurableSet[sig bernObs (ePast (K := K) (j + 1))] {ω | act j ω = a} :=
    fun a => measurableSet_amax (v := fun ω => pbar j ω) hpb a
  have e : accSet (K := K) ε δ j = ⋃ a : Fin K, ({ω | act j ω = a} ∩ ⋂ z : Fin K,
      {ω | z ∉ supp1 a →
        muhat (NewDF.contrast (pt a) z) (rr K) (K * nj K j) (fun t => Yv j t ω) +
          min (RH (vproxy (NewDF.contrast (pt a) z) (cnt (rr K) (K * nj K j))) (Tb δ j))
            (RE (bmax (NewDF.contrast (pt a) z) (cnt (rr K) (K * nj K j)))
              (Qres (NewDF.contrast (pt a) z) (rr K) (K * nj K j) (pbar j ω)
                (fun t => Yv j t ω)) (Tb δ j) j) ≤ ε}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨act j ω, rfl, h⟩
    · rintro ⟨a, rfl, h⟩
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun a => (hac a).inter (MeasurableSet.iInter fun z => ?_)
  refine measurableSet_imp _ (measurableSet_le ?_ measurable_const)
  exact (measurable_muhat _ _ _ hYv).add
    (measurable_const.min ((measurable_RE _ _ _).comp (measurable_Qres _ _ _ hpb hYv)))

lemma measurableSet_reach (ε δ : ℝ) :
    ∀ j, MeasurableSet[sig bernObs (ePast (K := K) j)] (reach ε δ j)
  | 0 => MeasurableSet.univ
  | j + 1 =>
    ((sig_mono bernObs (fun _ hσ => Nat.lt_succ_of_lt hσ)) _ (measurableSet_reach ε δ j)).inter
      (measurableSet_accSet ε δ j).compl

lemma hreachp (ε δ : ℝ) (j : ℕ) : MeasurableSet[pFil (K := K) j 0] (reach ε δ j) :=
  (sig_mono bernObs (S' := pPast j 0) (fun _ hσ => Or.inl hσ)) _ (measurableSet_reach ε δ j)

lemma hreachv (ε δ : ℝ) (j : ℕ) : MeasurableSet[vFil (K := K) j 0] (reach ε δ j) :=
  (sig_mono bernObs (S' := vPast j 0) (fun _ hσ => Or.inl hσ)) _ (measurableSet_reach ε δ j)

lemma hfail (ε δ : ℝ) (j : ℕ) : reach (K := K) ε δ (j + 1) ⊆ reach ε δ j ∩
    {ω | ¬ Accept10 supp1 ε (Tb δ j) j (act j ω) (pmix j ω) (pbar j ω) (rr K) (K * nj K j)
      (fun t => Yv j t ω)} := fun _ h => h

/-! ### The end-to-end statements -/

/-- **Joint-satisfiability instance of the hypothesis bundle of `thm:c10-safety`**
(`CloseC10.c10_safety_policy`).  On the product space of independent Bernoulli(`θ_i`)
observations, for the fallback policy of this file (round-robin pilot of `⌈2^j/K⌉` observations
per terminal, pilot-argmax action with point mixture, round-robin validation block, combined
test `eq:c10-test` centred at the pilot means, budgets `eq:c10-budget`), the probability of ever
returning an `ε`-incorrect action is at most `δ`.  All hypotheses `hC, hact, hp, hmix, hcnt, hcm,
hc, hreach, hT` of `c10_safety_policy` are proved for the concrete objects; only parameters
remain. -/
theorem c10_safety_bernoulli {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    bernSpace θ (⋃ j, reach ε δ j ∩ {ω | Incorrect θ ε (supp1 (act j ω)) ∧
        Accept10 supp1 ε (Tb δ j) j (act j ω) (pmix j ω) (pbar j ω) (rr K) (K * nj K j)
          (fun t => Yv j t ω)})
      ≤ ENNReal.ofReal δ :=
  c10_safety_policy (μ := bernSpace θ) supp1 (θ := θ) (fun i => hθ i) hε hδ0 hδ1
    vFil Yv (fun _ _ => rr K) (fun j _ => K * nj K j) (vContract hθ) act hact pmix hp hmix hcnt
    pbar hpil (fun _ ω i => ybar_mem _ _ (fun _ => bernObs_range _ ω) i)
    (reach ε δ) (hreachv ε δ) (Tb δ) (fun _ => le_rfl)

/-- **Joint-satisfiability instance of the hypothesis bundle of `thm:c10-completion`**
(`CloseC10.c10_completion`, both branches `D = min {D_H, D_E}`, with the variance bound
`s = 1/4 ≥ θ_i (1 - θ_i)`).  On the product space of independent Bernoulli(`θ_i`) observations,
the fallback policy of this file satisfies every hypothesis of the bundle (`hCp, hvarp, hNp, hC,
hvar, hpil, hact, hp, hmix, hgate, hw, hscore, hrange, hNz, hreachp, hreachv, hT1, hT2, hfail,
hcost`), so the five conclusions hold with only parameters as hypotheses: safety, almost-sure
return, `eq:c10-epochs`, `eq:c10-total`, `eq:c10-tail`.  The per-epoch cost is
`2 K ⌈2^j/K⌉`. -/
theorem c10_completion_bernoulli {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {j0 : ℕ} (hj0 : 1 ≤ j0) {D : ℝ}
    (hDdef : D = min (32 * (K : ℝ) / ε ^ 2) ((K : ℝ) * (800 * (1 / 4) / ε ^ 2 + 32 / ε)))
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * j0 * Real.log 2)
          (2 * Real.log (4 * (K : ℝ))) ≤ 2 ^ j0) :
    bernSpace θ (⋃ j, reach ε δ j ∩ {ω | Incorrect θ ε (supp1 (act j ω)) ∧
        Accept10 supp1 ε (Tb δ j) j (act j ω) (pmix j ω) (pbar j ω) (rr K) (K * nj K j)
          (fun t => Yv j t ω)})
      ≤ ENNReal.ofReal δ ∧
    bernSpace θ (⋂ j, reach (K := K) ε δ j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach (K := K) ε δ j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(bernSpace θ)
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))
          / (1 / (2 * D) * 2 ^ j0)) ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach (K := K) ε δ j).indicator
        (fun _ => ENNReal.ofReal (((K * nj K j : ℕ) : ℝ) + ((K * nj K j : ℕ) : ℝ))) ω)
          ∂(bernSpace θ)
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (K : ℝ) * (j0 + 1)
          + (8 / (1 / (2 * D)) + 4 * (K : ℝ) / (1 / (2 * D) * 2 ^ j0))
            * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      bernSpace θ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (K : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach (K := K) ε δ i).indicator
              (fun _ => ENNReal.ofReal (((K * nj K i : ℕ) : ℝ) + ((K * nj K i : ℕ) : ℝ))) ω}
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) := by
  have hc : (Fintype.card (Fin K) : ℝ) = (K : ℝ) := by simp
  have key := c10_completion (μ := bernSpace θ) supp1 (θ := θ) (fun i => hθ i) (s := 1 / 4)
    hε hε1 hδ0 hδ1 (by norm_num)
    pFil Yp (fun _ _ => rr K) (fun j _ => K * nj K j) (pContract hθ) (pVar hθ) hNp
    vFil Yv (fun _ _ => rr K) (fun j _ => K * nj K j) (vContract hθ) (vVar hθ) hpil
    act hact pmix hp hmix (fun _ _ _ => 1 / (K : ℝ)) (hgate hε) hw (hscore hε) (hrange hε) hNz
    (reach ε δ) (hreachp ε δ) (hreachv ε δ) (Tb δ) (fun _ => le_rfl) (Tb_le δ) (hfail ε δ)
    hcost hNinit hj0 (D := D) (by rw [hc]; exact hDdef) (by rw [hc]; exact hj0')
  rw [hc] at key
  exact key

/-- **Joint-satisfiability instance of the hypothesis bundle of
`CloseC10.c10_completion_hoeffding`** (`thm:c10-completion`, Hoeffding branch
`D = D_H = 32K/ε²`; no variance input and no restriction `ε ≤ 1`): the same five conclusions for
the fallback policy on independent Bernoulli observations, with only parameters as hypotheses. -/
theorem c10_completion_hoeffding_bernoulli {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {j0 : ℕ} (hj0 : 1 ≤ j0) {D : ℝ}
    (hDdef : D = 32 * (K : ℝ) / ε ^ 2)
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * j0 * Real.log 2)
          (2 * Real.log (4 * (K : ℝ))) ≤ 2 ^ j0) :
    bernSpace θ (⋃ j, reach ε δ j ∩ {ω | Incorrect θ ε (supp1 (act j ω)) ∧
        Accept10 supp1 ε (Tb δ j) j (act j ω) (pmix j ω) (pbar j ω) (rr K) (K * nj K j)
          (fun t => Yv j t ω)})
      ≤ ENNReal.ofReal δ ∧
    bernSpace θ (⋂ j, reach (K := K) ε δ j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach (K := K) ε δ j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(bernSpace θ)
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))
          / (1 / (2 * D) * 2 ^ j0)) ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach (K := K) ε δ j).indicator
        (fun _ => ENNReal.ofReal (((K * nj K j : ℕ) : ℝ) + ((K * nj K j : ℕ) : ℝ))) ω)
          ∂(bernSpace θ)
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (K : ℝ) * (j0 + 1)
          + (8 / (1 / (2 * D)) + 4 * (K : ℝ) / (1 / (2 * D) * 2 ^ j0))
            * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      bernSpace θ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (K : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach (K := K) ε δ i).indicator
              (fun _ => ENNReal.ofReal (((K * nj K i : ℕ) : ℝ) + ((K * nj K i : ℕ) : ℝ))) ω}
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) := by
  have hc : (Fintype.card (Fin K) : ℝ) = (K : ℝ) := by simp
  have key := c10_completion_hoeffding (μ := bernSpace θ) supp1 (θ := θ) (fun i => hθ i)
    hε hδ0 hδ1
    pFil Yp (fun _ _ => rr K) (fun j _ => K * nj K j) (pContract hθ) hNp
    vFil Yv (fun _ _ => rr K) (fun j _ => K * nj K j) (vContract hθ) hpil
    act hact pmix hp hmix (fun _ _ _ => 1 / (K : ℝ)) (hgate hε) hw (hscore hε)
    (reach ε δ) (hreachp ε δ) (hreachv ε δ) (Tb δ) (fun _ => le_rfl) (Tb_le δ) (hfail ε δ)
    hcost hNinit hj0 (D := D) (by rw [hc]; exact hDdef) (by rw [hc]; exact hj0')
  rw [hc] at key
  exact key

/-- **`thm:c10-completion` on the Bernoulli instance with no hypothesis beyond the parameter
ranges**: for every `ε > 0` (no `ε ≤ 1`) and `0 < δ ≤ 1`, with `D = min {D_H, D_E}` (`s = 1/4`),
the first integer `j₀ ≥ 1` satisfying `eq:c10-j0` exists and the five conclusions hold for the
fallback policy of this namespace.  (`c10_completion_bernoulli` for `ε ≤ 1`,
`c10_completion_hoeffding_bernoulli` with `D = D_H` for `ε > 1`, `FinalGap.exists_first_thr`.) -/
theorem c10_completion_bernoulli_first {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {D : ℝ}
    (hDdef : D = min (32 * (K : ℝ) / ε ^ 2) ((K : ℝ) * (800 * (1 / 4) / ε ^ 2 + 32 / ε))) :
    ∃ j0 : ℕ, FinalGap.IsFirstThr D (Real.log (4 / δ) + 1) (2 * Real.log (4 * (K : ℝ))) j0 ∧
     (
    bernSpace θ (⋃ j, reach ε δ j ∩ {ω | Incorrect θ ε (supp1 (act j ω)) ∧
        Accept10 supp1 ε (Tb δ j) j (act j ω) (pmix j ω) (pbar j ω) (rr K) (K * nj K j)
          (fun t => Yv j t ω)})
      ≤ ENNReal.ofReal δ ∧
    bernSpace θ (⋂ j, reach (K := K) ε δ j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach (K := K) ε δ j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(bernSpace θ)
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))
          / (1 / (2 * D) * 2 ^ j0)) ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach (K := K) ε δ j).indicator
        (fun _ => ENNReal.ofReal (((K * nj K j : ℕ) : ℝ) + ((K * nj K j : ℕ) : ℝ))) ω)
          ∂(bernSpace θ)
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * (K : ℝ) * (j0 + 1)
          + (8 / (1 / (2 * D)) + 4 * (K : ℝ) / (1 / (2 * D) * 2 ^ j0))
            * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      bernSpace θ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * (K : ℝ) * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach (K := K) ε δ i).indicator
              (fun _ => ENNReal.ofReal (((K * nj K i : ℕ) : ℝ) + ((K * nj K i : ℕ) : ℝ))) ω}
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j)))
     ) := by
  have hK0 : (0 : ℝ) < K := by
    have : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
    exact_mod_cast this
  have hD : 0 < D := by
    rw [hDdef]
    exact lt_min (div_pos (mul_pos (by norm_num) hK0) (by positivity))
      (mul_pos hK0 (by positivity))
  obtain ⟨j0, hf⟩ := FinalGap.exists_first_thr hD (Real.log (4 / δ) + 1)
    (2 * Real.log (4 * (K : ℝ)))
  refine ⟨j0, hf, ?_⟩
  rcases le_or_gt ε 1 with h1 | h1
  · exact c10_completion_bernoulli hθ hε h1 hδ0 hδ1 hNinit hf.1 hDdef hf.2.1
  · exact c10_completion_hoeffding_bernoulli hθ hε hδ0 hδ1 hNinit hf.1
      (hDdef.trans (min_eq_left
        (FinalGap.DH_le_DE_of_one_lt h1 (by norm_num) hK0.le))) hf.2.1

end JointRootCert.FinalGap.InstC10

/-!
# A concrete instance of the hypothesis bundle of `thm:c11-safety`

`CloseC10.c11_safety_policy` (manuscript `thm:c11-safety`) takes a long bundle of hypotheses:
planning σ-fields, stage filtrations, evaluation observations, calibration means, a frozen action
and retained set, reach events, thresholds and stopping stages.  This file builds genuine,
data-dependent objects on the product space of independent Bernoulli observations
(`CloseC12.bernSpace`) that satisfy all of them, and applies the theorem
(`c11_safety_bernoulli`).  Hence the bundle is jointly satisfiable.

The policy: attempt `j` draws one pilot observation per terminal, freezes the least-index
maximiser `w` of the pilot draws, proposes the action `f w` and retains `U = {w}`; every
coordinate is then estimated by the adaptive routine to radius `r` (first stage at which the
stage radius is at most `r`), and the attempt is made iff all earlier attempts failed their
coordinate test.
-/

namespace JointRootCert.FinalGap.InstC11

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC10

/-! ## Generic ingredients -/

section generic

variable {K : ℕ}

/-- `i` is the least-index maximiser of `v`. -/
def IsAmax (v : Fin K → ℝ) (i : Fin K) : Prop :=
  (∀ i', v i' ≤ v i) ∧ ∀ i', i' < i → v i' < v i

lemma IsAmax.unique {v : Fin K → ℝ} {i i' : Fin K} (h : IsAmax v i) (h' : IsAmax v i') :
    i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (h'.2 i hlt) (not_lt.2 (h.1 i'))
  · exact heq
  · exact absurd (h.2 i' hgt) (not_lt.2 (h'.1 i))

lemma exists_isAmax [NeZero K] (v : Fin K → ℝ) : ∃ i, IsAmax v i := by
  classical
  have hne : (univ.filter fun i : Fin K => ∀ i', v i' ≤ v i).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (univ : Finset (Fin K)) v ⟨0, mem_univ _⟩
    exact ⟨i, mem_filter.2 ⟨mem_univ _, fun i' => hi i' (mem_univ _)⟩⟩
  have hmem := (mem_filter.1 (min'_mem _ hne)).2
  refine ⟨_, hmem, fun i' hi' => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h2 : i' ∈ univ.filter fun i : Fin K => ∀ i', v i' ≤ v i :=
    mem_filter.2 ⟨mem_univ _, fun k => (hmem k).trans hcon⟩
  exact absurd (min'_le _ _ h2) (not_le.2 hi')

/-- The least-index maximiser of a vector. -/
noncomputable def amax [NeZero K] (v : Fin K → ℝ) : Fin K := Classical.choose (exists_isAmax v)

lemma amax_spec [NeZero K] (v : Fin K → ℝ) : IsAmax v (amax v) :=
  Classical.choose_spec (exists_isAmax v)

lemma amax_eq_iff [NeZero K] (v : Fin K → ℝ) (i : Fin K) : amax v = i ↔ IsAmax v i :=
  ⟨fun h => h ▸ amax_spec v, fun h => (amax_spec v).unique h⟩

lemma measurableSet_amax [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω] {v : Fin K → Ω → ℝ}
    (hv : ∀ i, Measurable (v i)) (i : Fin K) :
    MeasurableSet {ω | amax (fun k => v k ω) = i} := by
  have : {ω | amax (fun k => v k ω) = i} =
      (⋂ i', {ω | v i' ω ≤ v i ω}) ∩ ⋂ i', {ω | i' < i → v i' ω < v i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, amax_eq_iff, IsAmax, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  refine (MeasurableSet.iInter fun i' => measurableSet_le (hv i') (hv i)).inter
    (MeasurableSet.iInter fun i' => ?_)
  by_cases h : i' < i
  · simp only [h, forall_true_left]
    exact measurableSet_lt (hv i') (hv i)
  · simp only [h, false_imp_iff, Set.ofPred_true, MeasurableSet.univ]

variable {Ω : Type*}

open Classical in
/-- The first stage at which the stage radius is at most `r` (`0` if there is none). -/
noncomputable def firstStop (Ye : ℕ → ℕ → Ω → ℝ) (cal : ℕ → Ω → ℝ) (T : ℕ → ℝ) (r : ℝ)
    (ω : Ω) : ℕ :=
  if h : ∃ ℓ, stageR (Ye ℓ) (cal ℓ) (T ℓ) ℓ ω ≤ r then Nat.find h else 0

open Classical in
lemma firstStop_spec {Ye : ℕ → ℕ → Ω → ℝ} {cal : ℕ → Ω → ℝ} {T : ℕ → ℝ} {r : ℝ} {ω : Ω}
    (h : ∃ ℓ, stageR (Ye ℓ) (cal ℓ) (T ℓ) ℓ ω ≤ r) :
    stageR (Ye (firstStop Ye cal T r ω)) (cal (firstStop Ye cal T r ω))
      (T (firstStop Ye cal T r ω)) (firstStop Ye cal T r ω) ω ≤ r := by
  unfold firstStop
  rw [dite_eq_left h]
  exact Nat.find_spec h

open Classical in
/-- Minimality: the radius exceeds `r` at every stage before the stopping stage. -/
lemma firstStop_min {Ye : ℕ → ℕ → Ω → ℝ} {cal : ℕ → Ω → ℝ} {T : ℕ → ℝ} {r : ℝ} {ω : Ω}
    {ℓ : ℕ} (hℓ : ℓ < firstStop Ye cal T r ω) : r < stageR (Ye ℓ) (cal ℓ) (T ℓ) ℓ ω := by
  unfold firstStop at hℓ
  by_cases h : ∃ ℓ, stageR (Ye ℓ) (cal ℓ) (T ℓ) ℓ ω ≤ r
  · rw [dite_eq_left h] at hℓ
    exact not_le.1 (Nat.find_min h hℓ)
  · rw [dite_eq_right h] at hℓ
    exact absurd hℓ (Nat.not_lt_zero _)

open Classical in
lemma measurableSet_firstStop [mΩ : MeasurableSpace Ω] {Ye : ℕ → ℕ → Ω → ℝ}
    {cal : ℕ → Ω → ℝ} {T : ℕ → ℝ} {r : ℝ}
    (hex : ∀ ω, ∃ ℓ, stageR (Ye ℓ) (cal ℓ) (T ℓ) ℓ ω ≤ r)
    (hY : ∀ ℓ t, Measurable (Ye ℓ t)) (hc : ∀ ℓ, Measurable (cal ℓ)) (n : ℕ) :
    MeasurableSet {ω | firstStop Ye cal T r ω = n} := by
  have hfun : firstStop Ye cal T r = fun ω => Nat.find (hex ω) :=
    funext fun ω => dite_eq_left (hex ω)
  have hm : Measurable fun ω => Nat.find (hex ω) :=
    measurable_find hex fun k => CloseC12.measurableSet_stageR_le k (hY k) (hc k) (T k) r
  have hm' : Measurable (firstStop Ye cal T r) := by
    rw [hfun]
    exact hm
  exact hm' (measurableSet_singleton n)

/-- The coordinate test of an attempt with frozen winner `w`, action `f w` and retained set
`{w}` is measurable as soon as the winner and the centres are. -/
lemma measurableSet_pass [mΩ : MeasurableSpace Ω] {A : Type*} (supp : A → Finset (Fin K))
    (f : Fin K → A) {w : Ω → Fin K} (hw : ∀ i, MeasurableSet {ω | w ω = i})
    {c : Fin K → Ω → ℝ} (hc : ∀ i, Measurable (c i)) (ε r : ℝ) :
    MeasurableSet {ω | ∀ z, z ∉ supp (f (w ω)) → ∃ y ∈ ({w ω} : Finset (Fin K)),
      min 1 (c z ω + r) ≤ ε + max 0 (c y ω - r)} := by
  have : {ω | ∀ z, z ∉ supp (f (w ω)) → ∃ y ∈ ({w ω} : Finset (Fin K)),
        min 1 (c z ω + r) ≤ ε + max 0 (c y ω - r)} =
      ⋃ i, ({ω | w ω = i} ∩
        ⋂ z, {ω | z ∉ supp (f i) → min 1 (c z ω + r) ≤ ε + max 0 (c i ω - r)}) := by
    ext ω
    simp only [mem_singleton, exists_eq_left, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨w ω, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact h
  rw [this]
  refine MeasurableSet.iUnion fun i => (hw i).inter (MeasurableSet.iInter fun z => ?_)
  by_cases hz : z ∈ supp (f i)
  · simp only [hz, not_true_eq_false, false_imp_iff, Set.ofPred_true, MeasurableSet.univ]
  · simp only [hz, not_false_eq_true, forall_true_left]
    exact measurableSet_le (measurable_const.min ((hc z).add_const r))
      ((measurable_const.max ((hc i).sub_const r)).const_add ε)

lemma log_mono_eta {a b η₁ η₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (h2 : 0 < η₂) (h : η₂ ≤ η₁) :
    Real.log (a / (η₁ / b)) ≤ Real.log (a / (η₂ / b)) := by
  have h1 : 0 < η₁ := lt_of_lt_of_le h2 h
  refine Real.log_le_log (by positivity) ?_
  gcongr

end generic

/-! ## The concrete objects -/

section concrete

open CloseC12 (Slot sig bernObs bernSpace evPast evFil)

variable {K : ℕ} [NeZero K] {A : Type*} (supp : A → Finset (Fin K)) (f : Fin K → A)
  (ε δ r : ℝ)

/-- Slots visible when attempt `j` is planned: all slots of earlier attempts, and the pilot
slots (call index `0`) of attempt `j`. -/
def planS (j : ℕ) : Set (Slot K) := {σ | σ.2.1 < j ∨ (σ.2.1 = j ∧ σ.2.2.2.1 = 0)}

/-- The planning history of attempt `j`. -/
abbrev plan (j : ℕ) : MeasurableSpace (Slot K → ℝ) := sig bernObs (planS (K := K) j)

/-- The pilot draw of attempt `j` for terminal `i`. -/
def pilot (j : ℕ) (i : Fin K) : (Slot K → ℝ) → ℝ := bernObs (false, j, i, 0, 0, 0)

/-- The frozen winner of attempt `j`: least-index maximiser of the pilot draws. -/
noncomputable def win (j : ℕ) (ω : Slot K → ℝ) : Fin K := amax fun i => pilot j i ω

/-- The frozen action of attempt `j`. -/
noncomputable def act (j : ℕ) (ω : Slot K → ℝ) : A := f (win j ω)

/-- The frozen retained set of attempt `j`. -/
noncomputable def Uset (j : ℕ) (ω : Slot K → ℝ) : Finset (Fin K) := {win j ω}

/-- Evaluation observations of stage `ℓ` of the call `(j, i)`. -/
def Yc (j : ℕ) (i : Fin K) (ℓ t : ℕ) : (Slot K → ℝ) → ℝ := bernObs (true, j, i, 1, ℓ, t)

/-- Calibration observations of stage `ℓ` of the call `(j, i)`. -/
def Ycal (j : ℕ) (i : Fin K) (ℓ t : ℕ) : (Slot K → ℝ) → ℝ := bernObs (false, j, i, 1, ℓ, t)

/-- Calibration mean of stage `ℓ` of the call `(j, i)`. -/
noncomputable def cal (j : ℕ) (i : Fin K) (ℓ : ℕ) : (Slot K → ℝ) → ℝ :=
  stageMean (Ycal j i ℓ) ℓ

/-- Stage filtrations of the call `(j, i)`: everything except the not-yet-seen evaluation
observations of the stage. -/
def Fc (j : ℕ) (i : Fin K) (ℓ : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Slot K → ℝ)) :=
  evFil bernObs CloseC12.measurable_bernObs j i 1 ℓ

/-- Confidence level of `eq:c11-validation-budgets` for a retained set of `c` elements
(`c = 1` is also the outsider level): `min {α_j / (2 max(1,c)), 1/(16K)}`,
`α_j = δ/((j+1)(j+2))`. -/
noncomputable def eta (δ : ℝ) (K c j : ℕ) : ℝ :=
  min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 * max 1 (c : ℝ))) (1 / (16 * (K : ℝ)))

/-- The stage threshold `log (2(ℓ+2)/η_ℓ)`, `η_ℓ = η/((ℓ+1)(ℓ+2))`. -/
noncomputable def thr (δ : ℝ) (K c j ℓ : ℕ) : ℝ :=
  Real.log (2 * ((ℓ : ℝ) + 2) / (eta δ K c j / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))))

/-- The thresholds: exactly the logarithm of `hTL` on the retained set, which dominates that of
`hTU` for outsiders (they coincide for a one-element retained set). -/
noncomputable def T (j : ℕ) (_a : A) (V : Finset (Fin K)) (_i : Fin K) (ℓ : ℕ) : ℝ :=
  thr δ K V.card j ℓ

/-- The stopping stage of the call `(j, i)`: first stage with radius at most `r`. -/
noncomputable def stop (j : ℕ) (i : Fin K) (ω : Slot K → ℝ) : ℕ :=
  firstStop (Yc j i) (cal j i) (thr δ K 1 j) r ω

/-- The coordinate test `eq:c11-coordinate-test` of attempt `j`. -/
def Pass (j : ℕ) : Set (Slot K → ℝ) :=
  {ω | ∀ z, z ∉ supp (act f j ω) → ∃ y ∈ Uset j ω,
    min 1 (stageMean (Yc j z (stop δ r j z ω)) (stop δ r j z ω) ω + r) ≤
      ε + max 0 (stageMean (Yc j y (stop δ r j y ω)) (stop δ r j y ω) ω - r)}

/-- Attempt `j` is reached iff all earlier attempts failed their coordinate test. -/
def reach : ℕ → Set (Slot K → ℝ)
  | 0 => Set.univ
  | j + 1 => reach j \ Pass supp f ε δ r j

lemma mem_reach_iff (j : ℕ) (ω : Slot K → ℝ) :
    ω ∈ reach supp f ε δ r j ↔ ∀ j' < j, ω ∉ Pass supp f ε δ r j' := by
  induction j with
  | zero => simp [reach]
  | succ j ih =>
    simp only [reach, Set.mem_sdiff, ih]
    constructor
    · rintro ⟨h1, h2⟩ j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact h1 j' h
      · exact h2
    · intro h
      exact ⟨fun j' hj' => h j' (Nat.lt_succ_of_lt hj'), h j (Nat.lt_succ_self j)⟩

/-! ## The hypotheses of `c11_safety_policy` -/

omit [NeZero K] in
lemma planS_mono (j : ℕ) : planS (K := K) j ⊆ planS (j + 1) := by
  rintro σ (h | ⟨h, -⟩)
  · exact Or.inl (Nat.lt_succ_of_lt h)
  · exact Or.inl (h ▸ Nat.lt_succ_self _)

omit [NeZero K] in
lemma planS_sub_evPast (j : ℕ) (i : Fin K) (ℓ : ℕ) : planS (K := K) j ⊆ evPast j i 1 ℓ 0 := by
  rintro σ hσ t' - rfl
  rcases hσ with h | ⟨-, h⟩
  · exact lt_irrefl _ h
  · exact one_ne_zero h

omit [NeZero K] in
lemma plan_le (j : ℕ) (i : Fin K) (ℓ : ℕ) : plan (K := K) j ≤ Fc j i ℓ 0 :=
  CloseC12.sig_mono bernObs (planS_sub_evPast j i ℓ)

omit [NeZero K] in
lemma measurable_plan_succ (j : ℕ) (σ : Slot K) (hσ : σ.2.1 = j) :
    Measurable[plan (j + 1)] (bernObs σ) :=
  CloseC12.measurable_sig bernObs (S := planS (j + 1)) (Or.inl (hσ ▸ Nat.lt_succ_self _))

lemma measurableSet_win (j : ℕ) (i : Fin K) :
    MeasurableSet[plan (K := K) j] {ω | win j ω = i} :=
  measurableSet_amax (mΩ := plan j) (v := pilot j)
    (fun _ => CloseC12.measurable_sig bernObs (S := planS j) (Or.inr ⟨rfl, rfl⟩)) i

lemma measurableSet_act [Countable A] (j : ℕ) (a : A) :
    MeasurableSet[plan (K := K) j] {ω | act f j ω = a} :=
  NewDF.measurableSet_dep (m := plan j) (J := win j) (measurableSet_win j) fun i => f i = a

lemma measurableSet_Uset (j : ℕ) (V : Finset (Fin K)) :
    MeasurableSet[plan (K := K) j] {ω | Uset j ω = V} :=
  NewDF.measurableSet_dep (m := plan j) (J := win j) (measurableSet_win j)
    fun i => ({i} : Finset (Fin K)) = V

lemma Uset_sub (hf : ∀ i, i ∈ supp (f i)) (j : ℕ) (ω : Slot K → ℝ) :
    Uset j ω ⊆ supp (act f j ω) :=
  singleton_subset_iff.2 (hf _)

lemma eta_pos {δ : ℝ} (hδ : 0 < δ) (c j : ℕ) : 0 < eta δ K c j := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have hm : (0 : ℝ) < max 1 (c : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold eta
  exact lt_min (by positivity) (by positivity)

/-- Every call terminates, whatever the observations (`NewC10.c11_termination`). -/
lemma stop_ex {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (j : ℕ) (i : Fin K) (ω : Slot K → ℝ) :
    ∃ ℓ, stageR (Yc j i ℓ) (cal j i ℓ) (thr δ K 1 j ℓ) ℓ ω ≤ r := by
  obtain ⟨L0, h⟩ := c11_termination (Ω := Slot K → ℝ) (η := eta δ K 1 j) (r := r)
    (eta_pos hδ 1 j) hr (T := thr δ K 1 j) (fun ℓ => by unfold thr; linarith)
  exact ⟨L0, h _ _ ω⟩

lemma stop_spec {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (j : ℕ) (i : Fin K) (ω : Slot K → ℝ) :
    stageR (Yc j i (stop δ r j i ω)) (cal j i (stop δ r j i ω))
      (thr δ K 1 j (stop δ r j i ω)) (stop δ r j i ω) ω ≤ r :=
  firstStop_spec (stop_ex hδ hr j i ω)

/-- The coordinate test of attempt `j` is decided by the observations of attempts `≤ j`. -/
lemma measurableSet_Pass {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (j : ℕ) :
    MeasurableSet[plan (K := K) (j + 1)] (Pass supp f ε δ r j) := by
  have hYc : ∀ i ℓ t, Measurable[plan (j + 1)] (Yc (K := K) j i ℓ t) := fun i ℓ t =>
    measurable_plan_succ j _ rfl
  have hYcal : ∀ i ℓ t, Measurable[plan (j + 1)] (Ycal (K := K) j i ℓ t) := fun i ℓ t =>
    measurable_plan_succ j _ rfl
  have hcal : ∀ i ℓ, Measurable[plan (j + 1)] (cal (K := K) j i ℓ) := fun i ℓ =>
    CloseC12.measurable_stageMean (mΩ := plan (j + 1)) ℓ (hYcal i ℓ)
  have hstop : ∀ i n, MeasurableSet[plan (j + 1)] {ω | stop (K := K) δ r j i ω = n} :=
    fun i n => measurableSet_firstStop (mΩ := plan (j + 1)) (stop_ex hδ hr j i) (hYc i) (hcal i) n
  have hcen : ∀ i, Measurable[plan (j + 1)]
      fun ω => stageMean (Yc (K := K) j i (stop δ r j i ω)) (stop δ r j i ω) ω := fun i =>
    NewDF.measurable_dep (m := plan (j + 1)) (J := stop δ r j i)
      (f := fun ℓ ω => stageMean (Yc j i ℓ) ℓ ω) (hstop i)
      fun ℓ => CloseC12.measurable_stageMean (mΩ := plan (j + 1)) ℓ (hYc i ℓ)
  have hwin : ∀ i, MeasurableSet[plan (j + 1)] {ω | win (K := K) j ω = i} := fun i =>
    CloseC12.sig_mono bernObs (planS_mono j) _ (measurableSet_win j i)
  exact measurableSet_pass (mΩ := plan (j + 1)) supp f hwin hcen ε r

lemma measurableSet_reach {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (j : ℕ) :
    MeasurableSet[plan (K := K) j] (reach supp f ε δ r j) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih =>
    exact MeasurableSet.diff (CloseC12.sig_mono bernObs (planS_mono j) _ ih)
      (measurableSet_Pass supp f ε hδ hr j)

/-- **Joint-satisfiability instance of the hypothesis bundle of `thm:c11-safety`
(`CloseC10.c11_safety_policy`).**

On the product space `CloseC12.bernSpace θ` of independent Bernoulli(`θ_i`) observations
(`K ≥ 1` terminals, any `θ ∈ [0,1]^K`), with a countable action set `A`, supports `supp` and a
fallback `f` with `i ∈ supp (f i)` (e.g. `A = Fin K`, `supp i = {i}`, so that outsiders exist as
soon as `K ≥ 2`), the following genuine data-dependent policy satisfies *every* hypothesis of
`c11_safety_policy`, with no assumption left on the observations:

* planning history `plan j`: all observations of attempts `< j` and the pilot draws of attempt `j`;
* `act j = f w`, `Uset j = {w}`, `w = win j` the least-index maximiser of the pilot draws;
* stage filtrations `Fc j i ℓ` (everything but the unseen evaluation observations of the stage),
  evaluation observations `Yc`, calibration means `cal` of fresh calibration blocks;
* thresholds `T = thr δ K |V| j ℓ`: equal to the logarithm of `hTL` on the retained set and above
  that of `hTU` for outsiders;
* `stop j i`: the first stage whose radius is at most `r` (it exists for every `ω` by
  `NewC10.c11_termination`);
* `reach j`: all attempts `< j` failed their coordinate test (`mem_reach_iff`), which is
  `plan j`-measurable (`measurableSet_reach`).

Conclusion (that of `c11_safety_policy` for these objects): the probability that some reached
attempt returns an incorrect action is at most `δ`. -/
theorem c11_safety_bernoulli [Countable A] (hf : ∀ i, i ∈ supp (f i)) {θ : Fin K → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ r : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hr : 0 < r) :
    bernSpace θ (⋃ j, reach supp f ε δ r j ∩
        {ω | NewDF.Incorrect θ ε (supp (act f j ω)) ∧
          ∀ z, z ∉ supp (act f j ω) → ∃ y ∈ Uset j ω,
            min 1 (stageMean (Yc j z (stop δ r j z ω)) (stop δ r j z ω) ω + r) ≤
              ε + max 0 (stageMean (Yc j y (stop δ r j y ω)) (stop δ r j y ω) ω - r)})
      ≤ ENNReal.ofReal δ := by
  have hC := fun j => (CloseC12.bern_epochContract hθ).epoch j
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  refine CloseC10.c11_safety_policy (μ := bernSpace θ) supp (θ := θ) (ε := ε) (δ := δ) (r := r)
    (fun i => ⟨(hθ i).1, (hθ i).2⟩) hε hδ plan Fc Yc cal plan_le
    (fun j i ℓ t => (hC j).ev_adapted i 1 ℓ t)
    (fun j i ℓ t ω => CloseC12.bernObs_range _ ω)
    (fun j i ℓ t => (hC j).ev_mean i 1 ℓ t)
    (fun j i ℓ => CloseC12.measurable_stageMean (mΩ := Fc j i ℓ 0) ℓ
      fun t => (hC j).cal_past i 1 ℓ t)
    (fun j i ℓ ω => CloseC12.stageMean_mem (fun t ω => CloseC12.bernObs_range _ ω) ℓ ω)
    (act f) (measurableSet_act f) Uset measurableSet_Uset (Uset_sub supp f hf)
    (reach supp f ε δ r) (measurableSet_reach supp f ε hδ hr)
    (T (A := A) δ) ?_ ?_ (stop δ r) ?_
  · intro j a V z _ ℓ
    have hαj : (0 : ℝ) < δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by positivity
    rw [Fintype.card_fin]
    show _ ≤ thr δ K V.card j ℓ
    unfold thr
    refine log_mono_eta (by positivity) (by positivity) (eta_pos hδ _ _) ?_
    unfold eta
    refine min_le_min ?_ le_rfl
    have hm : (1 : ℝ) ≤ max 1 (V.card : ℝ) := le_max_left _ _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · intro j a V y _ hy ℓ
    have hc : max (1 : ℝ) (V.card : ℝ) = V.card :=
      max_eq_right (by exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩)
    rw [Fintype.card_fin]
    show _ ≤ thr δ K V.card j ℓ
    unfold thr eta
    rw [hc]
  · intro j i ω _
    show stageR (Yc j i (stop δ r j i ω)) (cal j i (stop δ r j i ω))
      (thr δ K (Finset.card {win j ω}) j (stop δ r j i ω)) (stop δ r j i ω) ω ≤ r
    rw [Finset.card_singleton]
    exact stop_spec hδ hr j i ω

end concrete

end JointRootCert.FinalGap.InstC11
