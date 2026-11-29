/-
Closing pass for the signed-residual validator (`c10`) and the adaptive coordinate-precision
routine (`c11`): the items of `AUDIT_ROUND3.md` that `NewC10.lean` left open.

* `lem:c10-bernstein`: `bernstein_mean_mgf`, `bernstein_resid_mgf` (the two conditional MGF
  bounds), `c10_bernstein_mean`, `c10_bernstein_resid`, `c10_bernstein` (the two tails and their
  union, with the manuscript's constants; on events of the history), `c10_Q_upper_second`,
  `c10_bernstein_block`, `c10_bernstein_block_each` (frozen blocks of history-dependent length).
* `lem:c10-power`: `c10_power` (probability clause), `c10_power_accept`.
* `thm:c10-safety` for the policy's actions, supports and mixtures: `c10_safety_policy`.
* `thm:c11-safety` with the coverage derived from `lem:c11-single-safety`: `c11_safety_policy`,
  `c11_safety_policy_mixture`.
* `thm:c10-completion`: `c10_completion_of_fail`, `c10_completion_hoeffding` (`D = D_H`),
  `c10_epoch_fail_E` (the bound `4K e^{-n_j/D_E}`), `c10_completion` (`D = min {D_H, D_E}`).
* `thm:c11-single-cost`: `c11_stage_fail_E`, `closed_threshold`, `c11_single_cost`
  (the statement `E[N; H] ≤ B_i(η) P(H)`, in the form of `CloseC12.C11SingleCost`).
-/
import JointRootCert.NewC10
import JointRootCert.NewDFb

namespace JointRootCert.CloseC10

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC10

/-! ## Scalar inequalities behind Bernstein's bound -/

lemma two_mul_three_pow_le_factorial (n : ℕ) : 2 * 3 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.zero_le n]

/-- The series bound with `r! ≥ 2·3^{r-2}`: `e^c ≤ 1 + c + c² / (2 (1 - c/3))` for `0 ≤ c < 3`. -/
lemma exp_le_bernstein {c : ℝ} (hc0 : 0 ≤ c) (hc3 : c < 3) :
    Real.exp c ≤ 1 + c + c ^ 2 / (2 * (1 - c / 3)) := by
  have hs : HasSum (fun n : ℕ => c ^ n / (n.factorial : ℝ)) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have hs2 : HasSum (fun n : ℕ => c ^ (n + 2) / ((n + 2).factorial : ℝ))
      (Real.exp c - (1 + c)) := by
    have := (hasSum_nat_add_iff' 2).mpr hs
    simpa [Finset.sum_range_succ] using this
  have hg : HasSum (fun n : ℕ => c ^ 2 / 2 * (c / 3) ^ n) (c ^ 2 / 2 * (1 - c / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hle := hasSum_le (fun n => ?_) hs2 hg
  · have h1 : 0 < 1 - c / 3 := by linarith
    have e : c ^ 2 / (2 * (1 - c / 3)) = c ^ 2 / 2 * (1 - c / 3)⁻¹ := by
      field_simp
    rw [e]
    linarith
  · have hf : (2 : ℝ) * 3 ^ n ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_three_pow_le_factorial n
    have e : c ^ 2 / 2 * (c / 3) ^ n = c ^ (n + 2) / (2 * 3 ^ n) := by
      rw [div_pow, pow_add]
      field_simp
    show c ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ c ^ 2 / 2 * (c / 3) ^ n
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

/-- Two-sided version: for `|x| ≤ κ < 3`, `e^x ≤ 1 + x + x² / (2 (1 - κ/3))`. -/
lemma exp_le_bernstein_abs {x κ : ℝ} (hx : |x| ≤ κ) (hκ : κ < 3) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - κ / 3)) := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h1 := exp_le_bernstein h0 (lt_of_le_of_lt hx hκ)
  have hd1 : 0 < 1 - |x| / 3 := by linarith
  have hd2 : 0 < 1 - κ / 3 := by linarith
  have h2 : |x| ^ 2 / (2 * (1 - |x| / 3)) ≤ x ^ 2 / (2 * (1 - κ / 3)) := by
    rw [sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  have h3 : Real.exp x - x ≤ Real.exp |x| - |x| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]
      have := Real.self_le_sinh_iff.mpr (by linarith : (0 : ℝ) ≤ -x)
      rw [Real.sinh_eq, neg_neg] at this
      linarith
  linarith

/-- The tuning `λ = a / (1 + b a / 3)`, `a = √(2u/V)` of the proof of `lem:c10-bernstein`. -/
noncomputable def bernLam (V b u : ℝ) : ℝ :=
  Real.sqrt (2 * u / V) / (1 + b * Real.sqrt (2 * u / V) / 3)

lemma bernLam_nonneg {V b u : ℝ} (hb : 0 ≤ b) : 0 ≤ bernLam V b u := by
  unfold bernLam
  positivity

lemma bernLam_mul_lt {V b u : ℝ} (hb : 0 ≤ b) : bernLam V b u * b < 3 := by
  unfold bernLam
  have ha := Real.sqrt_nonneg (2 * u / V)
  have hd : 0 < 1 + b * Real.sqrt (2 * u / V) / 3 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
  nlinarith [mul_nonneg hb ha]

/-- At the threshold `√(2Vu) + b u/3` the exponent is exactly `-u`:
`λ x - λ² V / (2 (1 - λ b/3)) ≥ u` whenever `x ≥ √(2Vu) + b u/3`. -/
lemma bernLam_exponent {V b u x : ℝ} (hV : 0 < V) (hb : 0 ≤ b) (hu : 0 < u)
    (hx : Real.sqrt (2 * V * u) + b * u / 3 ≤ x) :
    u ≤ bernLam V b u * x -
      bernLam V b u ^ 2 * V / (2 * (1 - bernLam V b u * b / 3)) := by
  set a := Real.sqrt (2 * u / V) with ha
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * u / V := Real.sq_sqrt (by positivity)
  have hd : 0 < 1 + b * a / 3 := by positivity
  have hs : Real.sqrt (2 * V * u) = a * V := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : a * V * (a * V) = a ^ 2 * V ^ 2 := by ring
    rw [this, ha2]
    field_simp
  have hl : bernLam V b u = a / (1 + b * a / 3) := rfl
  have h1 : 1 - bernLam V b u * b / 3 = 1 / (1 + b * a / 3) := by
    rw [hl]
    field_simp
    ring
  have h2 : bernLam V b u ^ 2 * V / (2 * (1 - bernLam V b u * b / 3)) = u / (1 + b * a / 3) := by
    rw [h1, hl, div_pow]
    have : a ^ 2 * V = 2 * u := by rw [ha2]; field_simp
    field_simp
    linarith
  rw [h2, hl]
  have h3 : a / (1 + b * a / 3) * (a * V + b * u / 3) ≤ a / (1 + b * a / 3) * x :=
    mul_le_mul_of_nonneg_left (by rw [← hs]; exact hx) (by positivity)
  have h4 : a / (1 + b * a / 3) * (a * V + b * u / 3) - u / (1 + b * a / 3) = u := by
    have : a ^ 2 * V = 2 * u := by rw [ha2]; field_simp
    field_simp
    nlinarith
  linarith

/-! ## Conditional Bernstein kernels -/

section Kernel

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

lemma integrable_of_abs_le [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_mem_Icc (-C) C hf.aemeasurable (Filter.Eventually.of_forall fun ω => abs_le.mp (h ω))

/-- One-step bound through a quadratic majorant in the centred observation `X = Y - m`:
if `F ≤ A + B X + C X²` with `A, B, C` `𝒢`-measurable and bounded, `C ≥ 0`, `E[Y | 𝒢] = m`,
`E[(Y - m)² | 𝒢] ≤ s` and `A + C s ≤ 1`, then `E[F | 𝒢] ≤ 1`. -/
lemma condExp_le_one_of_quad [IsFiniteMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m0)
    {F A B C Y m : Ω → ℝ} {CF CA CB CC s : ℝ}
    (hF : Measurable[m0] F) (hFC : ∀ ω, |F ω| ≤ CF)
    (hYm : Measurable[m0] Y) (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : Measurable[𝒢] m) (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : μ[Y | 𝒢] =ᵐ[μ] m)
    (hvar : μ[fun ω => (Y ω - m ω) ^ 2 | 𝒢] ≤ᵐ[μ] fun _ => s)
    (hA : Measurable[𝒢] A) (hB : Measurable[𝒢] B) (hC : Measurable[𝒢] C)
    (hAC : ∀ ω, |A ω| ≤ CA) (hBC : ∀ ω, |B ω| ≤ CB) (hCC : ∀ ω, |C ω| ≤ CC)
    (hC0 : ∀ ω, 0 ≤ C ω)
    (hle : ∀ ω, F ω ≤ A ω + B ω * (Y ω - m ω) + C ω * (Y ω - m ω) ^ 2)
    (hfin : ∀ ω, A ω + C ω * s ≤ 1) :
    μ[F | 𝒢] ≤ᵐ[μ] fun _ => 1 := by
  set X : Ω → ℝ := Y - m with hX
  set W : Ω → ℝ := fun ω => (Y ω - m ω) ^ 2 with hW
  have hmm0 : Measurable[m0] m := hmm.mono h𝒢 le_rfl
  have hXm : Measurable[m0] X := hYm.sub hmm0
  have hXb : ∀ ω, |X ω| ≤ 1 := fun ω =>
    abs_le.mpr ⟨by simp only [hX, Pi.sub_apply]; linarith [(hY ω).1, (hm ω).2],
      by simp only [hX, Pi.sub_apply]; linarith [(hY ω).2, (hm ω).1]⟩
  have hWb : ∀ ω, |W ω| ≤ 1 := fun ω => by
    have h1 := abs_le.mp (hXb ω)
    simp only [hX, Pi.sub_apply] at h1
    simp only [hW]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hWm : Measurable[m0] W := (hYm.sub hmm0).pow_const 2
  have hYint : Integrable Y μ :=
    Integrable.of_mem_Icc 0 1 hYm.aemeasurable (Filter.Eventually.of_forall hY)
  have hmint : Integrable m μ :=
    Integrable.of_mem_Icc 0 1 hmm0.aemeasurable (Filter.Eventually.of_forall hm)
  have hXint : Integrable X μ := hYint.sub hmint
  have hWint : Integrable W μ := integrable_of_abs_le hWm hWb
  have hFint : Integrable F μ := integrable_of_abs_le hF hFC
  have hAint : Integrable A μ := integrable_of_abs_le (hA.mono h𝒢 le_rfl) hAC
  have hBXint : Integrable (B * X) μ := by
    refine integrable_of_abs_le ((hB.mono h𝒢 le_rfl).mul hXm) (C := |CB|) fun ω => ?_
    rw [Pi.mul_apply, abs_mul]
    calc |B ω| * |X ω| ≤ |B ω| * 1 := mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg _)
      _ ≤ |CB| := by rw [mul_one]; exact (hBC ω).trans (le_abs_self _)
  have hCWint : Integrable (C * W) μ := by
    refine integrable_of_abs_le ((hC.mono h𝒢 le_rfl).mul hWm) (C := |CC|) fun ω => ?_
    rw [Pi.mul_apply, abs_mul]
    calc |C ω| * |W ω| ≤ |C ω| * 1 := mul_le_mul_of_nonneg_left (hWb ω) (abs_nonneg _)
      _ ≤ |CC| := by rw [mul_one]; exact (hCC ω).trans (le_abs_self _)
  have hX0 : μ[X | 𝒢] =ᵐ[μ] 0 := by
    have h1 : μ[X | 𝒢] =ᵐ[μ] μ[Y | 𝒢] - μ[m | 𝒢] := condExp_sub hYint hmint 𝒢
    have h2 : μ[m | 𝒢] = m := condExp_of_stronglyMeasurable h𝒢 hmm.stronglyMeasurable hmint
    filter_upwards [h1, hmean] with ω h1 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp
  have hBX : μ[B * X | 𝒢] =ᵐ[μ] B * μ[X | 𝒢] :=
    condExp_stronglyMeasurable_mul_of_bound h𝒢 hB.stronglyMeasurable hXint CB
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hBC ω)
  have hCW : μ[C * W | 𝒢] =ᵐ[μ] C * μ[W | 𝒢] :=
    condExp_stronglyMeasurable_mul_of_bound h𝒢 hC.stronglyMeasurable hWint CC
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hCC ω)
  have hmono := condExp_mono (m := 𝒢) hFint ((hAint.add hBXint).add hCWint)
    (Filter.Eventually.of_forall fun ω => hle ω)
  have hadd1 := condExp_add (hAint.add hBXint) hCWint 𝒢
  have hadd2 := condExp_add hAint hBXint 𝒢
  have hAc : μ[A | 𝒢] = A := condExp_of_stronglyMeasurable h𝒢 hA.stronglyMeasurable hAint
  filter_upwards [hmono, hadd1, hadd2, hBX, hCW, hX0, hvar] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.mul_apply, Pi.mul_apply, h6, hAc] at h1
  simp only [Pi.zero_apply, mul_zero, add_zero] at h1
  have h8 : C ω * (μ[W | 𝒢]) ω ≤ C ω * s := mul_le_mul_of_nonneg_left h7 (hC0 ω)
  linarith [hfin ω]

variable [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {Y m : ℕ → Ω → ℝ}

/-- **Conditional Bernstein MGF bound for the weighted sum** (proof of `lem:c10-bernstein`).
Observations `Y t ∈ [0,1]`, `E[Y t | ℱ t] = m t`, `E[(Y t - m t)² | ℱ t] ≤ s`; scaled
coefficients `α t = λ a_t` predictable with `|α t| ≤ κ < 3` (`κ = λ b`, frozen).  Then
`E[exp (∑ α_t (Y_t - m_t) - ∑ α_t² s / (2 (1 - κ/3))) | ℱ 0] ≤ 1`. -/
theorem bernstein_mean_mgf {α : ℕ → Ω → ℝ} {κ : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (hαm : ∀ t, Measurable[ℱ t] (α t)) (hκm : Measurable[ℱ 0] κ)
    (hακ : ∀ t ω, |α t ω| ≤ κ ω) (hκ : ∀ ω, κ ω < 3) (n : ℕ) :
    μ[fun ω => Real.exp (∑ t ∈ range n, α t ω * (Y t ω - m t ω) -
        ∑ t ∈ range n, α t ω ^ 2 * s / (2 * (1 - κ ω / 3))) | ℱ 0] ≤ᵐ[μ] fun _ => 1 := by
  set F : ℕ → Ω → ℝ := fun t ω =>
    Real.exp (α t ω * (Y t ω - m t ω) - α t ω ^ 2 * s / (2 * (1 - κ ω / 3))) with hF
  have hrew : (fun ω => Real.exp (∑ t ∈ range n, α t ω * (Y t ω - m t ω) -
      ∑ t ∈ range n, α t ω ^ 2 * s / (2 * (1 - κ ω / 3)))) = fun ω => ∏ t ∈ range n, F t ω := by
    funext ω
    rw [← sum_sub_distrib, Real.exp_sum]
  rw [hrew]
  have hκt : ∀ t, Measurable[ℱ t] κ := fun t => hκm.mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hD : ∀ ω, 0 < 2 * (1 - κ ω / 3) := fun ω => by linarith [hκ ω]
  have hy0 : ∀ t ω, 0 ≤ α t ω ^ 2 * s / (2 * (1 - κ ω / 3)) := fun t ω =>
    div_nonneg (mul_nonneg (sq_nonneg _) hs.le) (hD ω).le
  have hXb : ∀ t ω, |Y t ω - m t ω| ≤ 1 := fun t ω =>
    abs_le.mpr ⟨by linarith [(hY t ω).1, (hm t ω).2], by linarith [(hY t ω).2, (hm t ω).1]⟩
  have hαX : ∀ t ω, |α t ω * (Y t ω - m t ω)| ≤ κ ω := by
    intro t ω
    rw [abs_mul]
    calc |α t ω| * |Y t ω - m t ω| ≤ |α t ω| * 1 :=
          mul_le_mul_of_nonneg_left (hXb t ω) (abs_nonneg _)
      _ ≤ κ ω := by rw [mul_one]; exact hακ t ω
  have hexp : ∀ t ω, α t ω * (Y t ω - m t ω) - α t ω ^ 2 * s / (2 * (1 - κ ω / 3)) ≤ 3 := by
    intro t ω
    linarith [(abs_le.mp (hαX t ω)).2, hκ ω, hy0 t ω]
  have hFmeas : ∀ (t : ℕ) (𝒢 : MeasurableSpace Ω), Measurable[𝒢] (Y t) → Measurable[𝒢] (m t) →
      Measurable[𝒢] (α t) → Measurable[𝒢] κ → Measurable[𝒢] (F t) := by
    intro t 𝒢 h1 h2 h3 h4
    exact ((h3.mul (h1.sub h2)).sub
      (((h3.pow_const 2).mul_const s).div (((h4.div_const 3).const_sub 1).const_mul 2))).exp
  refine condExp_prod_le_one ℱ (C := Real.exp 3)
    (fun t => hFmeas t _ (hYm t) ((hmm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
      ((hαm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (hκt (t + 1)))
    (fun t ω => (Real.exp_pos _).le) (fun t ω => Real.exp_le_exp.mpr (hexp t ω)) (fun t => ?_) n
  -- one step
  set y : Ω → ℝ := fun ω => α t ω ^ 2 * s / (2 * (1 - κ ω / 3)) with hy
  have hym : Measurable[ℱ t] y :=
    (((hαm t).pow_const 2).mul_const s).div ((((hκt t).div_const 3).const_sub 1).const_mul 2)
  have hE1 : ∀ ω, Real.exp (-(y ω)) ≤ 1 := fun ω => Real.exp_le_one_iff.mpr (by linarith [hy0 t ω])
  have hEy : ∀ ω, Real.exp (-(y ω)) * (1 + y ω) ≤ 1 := by
    intro ω
    have h1 := Real.add_one_le_exp (y ω)
    calc Real.exp (-(y ω)) * (1 + y ω) ≤ Real.exp (-(y ω)) * Real.exp (y ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hCeq : ∀ ω, Real.exp (-(y ω)) * (α t ω ^ 2 / (2 * (1 - κ ω / 3))) * s =
      Real.exp (-(y ω)) * y ω := by
    intro ω
    simp only [hy]
    ring
  refine condExp_le_one_of_quad (μ := μ) (ℱ.le t)
    (A := fun ω => Real.exp (-(y ω))) (B := fun ω => Real.exp (-(y ω)) * α t ω)
    (C := fun ω => Real.exp (-(y ω)) * (α t ω ^ 2 / (2 * (1 - κ ω / 3))))
    (CF := Real.exp 3) (CA := 1) (CB := 3) (CC := 1 / s)
    (hFmeas t _ ((hYm t).mono (ℱ.le (t + 1)) le_rfl) ((hmm t).mono (ℱ.le t) le_rfl)
      ((hαm t).mono (ℱ.le t) le_rfl) (hκm.mono (ℱ.le 0) le_rfl))
    (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hexp t ω))
    ((hYm t).mono (ℱ.le (t + 1)) le_rfl) (hY t) (hmm t) (hm t) (hmean t) (hvar t)
    hym.neg.exp (hym.neg.exp.mul (hαm t))
    (hym.neg.exp.mul (((hαm t).pow_const 2).div ((((hκt t).div_const 3).const_sub 1).const_mul 2)))
    (fun ω => by rw [abs_of_pos (Real.exp_pos _)]; exact hE1 ω)
    (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |α t ω| ≤ 3 := (hακ t ω).trans (hκ ω).le
    calc Real.exp (-(y ω)) * |α t ω| ≤ 1 * 3 :=
          mul_le_mul (hE1 ω) h1 (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  · have h0 : 0 ≤ Real.exp (-(y ω)) * (α t ω ^ 2 / (2 * (1 - κ ω / 3))) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (hD ω).le)
    rw [abs_of_nonneg h0, le_div_iff₀ hs, hCeq]
    have := hEy ω
    nlinarith [Real.exp_pos (-(y ω))]
  · exact mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (hD ω).le)
  · have h5 := exp_le_bernstein_abs (hαX t ω) (hκ ω)
    have e1 : F t ω = Real.exp (-(y ω)) * Real.exp (α t ω * (Y t ω - m t ω)) := by
      rw [← Real.exp_add]
      simp only [hF, hy]
      congr 1
      ring
    show F t ω ≤ _
    rw [e1]
    calc Real.exp (-(y ω)) * Real.exp (α t ω * (Y t ω - m t ω))
        ≤ Real.exp (-(y ω)) * (1 + α t ω * (Y t ω - m t ω) +
            (α t ω * (Y t ω - m t ω)) ^ 2 / (2 * (1 - κ ω / 3))) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = _ := by ring
  · rw [hCeq]
    have := hEy ω
    linarith

/-- **Conditional Bernstein MGF bound for the residual sum** (proof of `lem:c10-bernstein`,
second half).  `x t = λ a_t²` predictable with `0 ≤ x t ≤ β < 3` (`β = λ b²`, frozen); centres
`c t ∈ [0,1]` predictable with `|c t - m t| ≤ h`.  With `q = s + h²` (so `d_t = a_t² q`):
`E[exp (∑ x_t (Y_t - c_t)² - ∑ q x_t (1 + β / (2 (1 - β/3)))) | ℱ 0] ≤ 1`, i.e.
`E[exp (λ (Q - ∑ d_t) - (∑ d_t) b² λ² / (2 (1 - λ b²/3)))] ≤ 1`. -/
theorem bernstein_resid_mgf {x c : ℕ → Ω → ℝ} {β : Ω → ℝ} {s h : ℝ} (hs : 0 ≤ s)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (hxm : ∀ t, Measurable[ℱ t] (x t)) (hβm : Measurable[ℱ 0] β)
    (hx0 : ∀ t ω, 0 ≤ x t ω) (hxβ : ∀ t ω, x t ω ≤ β ω) (hβ : ∀ ω, β ω < 3)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hch : ∀ t ω, |c t ω - m t ω| ≤ h) (n : ℕ) :
    μ[fun ω => Real.exp (∑ t ∈ range n, x t ω * (Y t ω - c t ω) ^ 2 -
        ∑ t ∈ range n, (s + h ^ 2) * x t ω * (1 + β ω / (2 * (1 - β ω / 3)))) | ℱ 0]
      ≤ᵐ[μ] fun _ => 1 := by
  set q : ℝ := s + h ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  set F : ℕ → Ω → ℝ := fun t ω =>
    Real.exp (x t ω * (Y t ω - c t ω) ^ 2 - q * x t ω * (1 + β ω / (2 * (1 - β ω / 3)))) with hF
  have hrew : (fun ω => Real.exp (∑ t ∈ range n, x t ω * (Y t ω - c t ω) ^ 2 -
      ∑ t ∈ range n, q * x t ω * (1 + β ω / (2 * (1 - β ω / 3))))) =
      fun ω => ∏ t ∈ range n, F t ω := by
    funext ω
    rw [← sum_sub_distrib, Real.exp_sum]
  rw [hrew]
  have hβt : ∀ t, Measurable[ℱ t] β := fun t => hβm.mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hD : ∀ ω, 0 < 2 * (1 - β ω / 3) := fun ω => by linarith [hβ ω]
  have hβ0 : ∀ ω, 0 ≤ β ω := fun ω => (hx0 0 ω).trans (hxβ 0 ω)
  have hg0 : ∀ ω, 0 ≤ β ω / (2 * (1 - β ω / 3)) := fun ω => div_nonneg (hβ0 ω) (hD ω).le
  have hy0 : ∀ t ω, 0 ≤ q * x t ω * (1 + β ω / (2 * (1 - β ω / 3))) := fun t ω =>
    mul_nonneg (mul_nonneg hq0 (hx0 t ω)) (by linarith [hg0 ω])
  have hw : ∀ t ω, (Y t ω - c t ω) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun t ω =>
    ⟨sq_nonneg _, by nlinarith [(hY t ω).1, (hY t ω).2, (hc t ω).1, (hc t ω).2]⟩
  have hexp : ∀ t ω, x t ω * (Y t ω - c t ω) ^ 2 -
      q * x t ω * (1 + β ω / (2 * (1 - β ω / 3))) ≤ 3 := by
    intro t ω
    have h1 : x t ω * (Y t ω - c t ω) ^ 2 ≤ x t ω * 1 :=
      mul_le_mul_of_nonneg_left (hw t ω).2 (hx0 t ω)
    linarith [hxβ t ω, hβ ω, hy0 t ω]
  have hFmeas : ∀ (t : ℕ) (𝒢 : MeasurableSpace Ω), Measurable[𝒢] (Y t) → Measurable[𝒢] (c t) →
      Measurable[𝒢] (x t) → Measurable[𝒢] β → Measurable[𝒢] (F t) := by
    intro t 𝒢 h1 h2 h3 h4
    exact ((h3.mul ((h1.sub h2).pow_const 2)).sub
      ((h3.const_mul q).mul
        ((h4.div (((h4.div_const 3).const_sub 1).const_mul 2)).const_add 1))).exp
  refine condExp_prod_le_one ℱ (C := Real.exp 3)
    (fun t => hFmeas t _ (hYm t) ((hcm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
      ((hxm t).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (hβt (t + 1)))
    (fun t ω => (Real.exp_pos _).le) (fun t ω => Real.exp_le_exp.mpr (hexp t ω)) (fun t => ?_) n
  -- one step
  set y : Ω → ℝ := fun ω => q * x t ω * (1 + β ω / (2 * (1 - β ω / 3))) with hy
  set G : Ω → ℝ := fun ω => Real.exp (x t ω) - 1 with hG
  have hym : Measurable[ℱ t] y :=
    ((hxm t).const_mul q).mul
      (((hβt t).div ((((hβt t).div_const 3).const_sub 1).const_mul 2)).const_add 1)
  have hGm : Measurable[ℱ t] G := (hxm t).exp.sub_const 1
  have hE0m : Measurable[ℱ t] fun ω => Real.exp (-(y ω)) := hym.neg.exp
  have hdm : Measurable[ℱ t] fun ω => m t ω - c t ω := (hmm t).sub (hcm t)
  have hE1 : ∀ ω, Real.exp (-(y ω)) ≤ 1 := fun ω => Real.exp_le_one_iff.mpr (by linarith [hy0 t ω])
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by
    have := Real.one_le_exp (hx0 t ω)
    simp only [hG]
    linarith
  have hG3 : ∀ ω, G ω ≤ Real.exp 3 := fun ω => by
    have : Real.exp (x t ω) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith [hxβ t ω, hβ ω])
    simp only [hG]
    linarith
  have hd1 : ∀ ω, |m t ω - c t ω| ≤ 1 := fun ω =>
    abs_le.mpr ⟨by linarith [(hm t ω).1, (hc t ω).2], by linarith [(hm t ω).2, (hc t ω).1]⟩
  have hdsq : ∀ ω, (m t ω - c t ω) ^ 2 ≤ 1 := fun ω => by
    have := abs_le.mp (hd1 ω)
    nlinarith
  have hE0G : ∀ ω, 0 ≤ Real.exp (-(y ω)) * G ω ∧ Real.exp (-(y ω)) * G ω ≤ Real.exp 3 := fun ω =>
    ⟨mul_nonneg (Real.exp_pos _).le (hG0 ω), by
      calc Real.exp (-(y ω)) * G ω ≤ 1 * Real.exp 3 :=
            mul_le_mul (hE1 ω) (hG3 ω) (hG0 ω) (by norm_num)
        _ = Real.exp 3 := one_mul _⟩
  refine condExp_le_one_of_quad (μ := μ) (ℱ.le t)
    (A := fun ω => Real.exp (-(y ω)) * (1 + G ω * (m t ω - c t ω) ^ 2))
    (B := fun ω => Real.exp (-(y ω)) * G ω * (2 * (m t ω - c t ω)))
    (C := fun ω => Real.exp (-(y ω)) * G ω)
    (CF := Real.exp 3) (CA := 1 + Real.exp 3) (CB := Real.exp 3 * 2) (CC := Real.exp 3)
    (hFmeas t _ ((hYm t).mono (ℱ.le (t + 1)) le_rfl) ((hcm t).mono (ℱ.le t) le_rfl)
      ((hxm t).mono (ℱ.le t) le_rfl) (hβm.mono (ℱ.le 0) le_rfl))
    (fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hexp t ω))
    ((hYm t).mono (ℱ.le (t + 1)) le_rfl) (hY t) (hmm t) (hm t) (hmean t) (hvar t)
    (hE0m.mul ((hGm.mul (hdm.pow_const 2)).const_add 1))
    ((hE0m.mul hGm).mul (hdm.const_mul 2)) (hE0m.mul hGm)
    (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
  · have h1 : 0 ≤ G ω * (m t ω - c t ω) ^ 2 := mul_nonneg (hG0 ω) (sq_nonneg _)
    have h2 : G ω * (m t ω - c t ω) ^ 2 ≤ Real.exp 3 * 1 :=
      mul_le_mul (hG3 ω) (hdsq ω) (sq_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
    calc Real.exp (-(y ω)) * (1 + G ω * (m t ω - c t ω) ^ 2)
        ≤ 1 * (1 + G ω * (m t ω - c t ω) ^ 2) :=
          mul_le_mul_of_nonneg_right (hE1 ω) (by linarith)
      _ ≤ 1 + Real.exp 3 := by linarith
  · rw [abs_mul, abs_of_nonneg (hE0G ω).1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (hE0G ω).2 (by linarith [hd1 ω]) (by positivity) (Real.exp_pos _).le
  · rw [abs_of_nonneg (hE0G ω).1]
    exact (hE0G ω).2
  · exact (hE0G ω).1
  · have h5 := exp_mul_le_affine (hw t ω) (x t ω)
    have e1 : F t ω = Real.exp (-(y ω)) * Real.exp (x t ω * (Y t ω - c t ω) ^ 2) := by
      rw [← Real.exp_add]
      simp only [hF, hy]
      congr 1
      ring
    show F t ω ≤ _
    rw [e1]
    calc Real.exp (-(y ω)) * Real.exp (x t ω * (Y t ω - c t ω) ^ 2)
        ≤ Real.exp (-(y ω)) * (1 - (Y t ω - c t ω) ^ 2 +
            (Y t ω - c t ω) ^ 2 * Real.exp (x t ω)) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = _ := by
          simp only [hG]
          ring
  · -- `A + C s = E₀ (1 + G ((m - c)² + s)) ≤ E₀ (1 + y) ≤ 1`
    have hxlt : x t ω < 3 := lt_of_le_of_lt (hxβ t ω) (hβ ω)
    have h1 := exp_le_bernstein (hx0 t ω) hxlt
    have hdx : 0 < 2 * (1 - x t ω / 3) := by linarith
    have h2 : x t ω / (2 * (1 - x t ω / 3)) ≤ β ω / (2 * (1 - β ω / 3)) :=
      div_le_div₀ (hβ0 ω) (hxβ t ω) (hD ω) (by linarith [hxβ t ω])
    have h3 : x t ω ^ 2 / (2 * (1 - x t ω / 3)) = x t ω * (x t ω / (2 * (1 - x t ω / 3))) := by
      ring
    have h4 : G ω ≤ x t ω * (1 + β ω / (2 * (1 - β ω / 3))) := by
      simp only [hG]
      have := mul_le_mul_of_nonneg_left h2 (hx0 t ω)
      linarith
    have h5 : (m t ω - c t ω) ^ 2 + s ≤ q := by
      have h6 := abs_le.mp (hch t ω)
      have h7 : (m t ω - c t ω) ^ 2 ≤ h ^ 2 := by nlinarith
      rw [hq]
      linarith
    have h7 : G ω * ((m t ω - c t ω) ^ 2 + s) ≤ y ω := by
      have hxg : 0 ≤ x t ω * (1 + β ω / (2 * (1 - β ω / 3))) :=
        mul_nonneg (hx0 t ω) (by linarith [hg0 ω])
      calc G ω * ((m t ω - c t ω) ^ 2 + s)
          ≤ x t ω * (1 + β ω / (2 * (1 - β ω / 3))) * q :=
            mul_le_mul h4 h5 (by positivity) hxg
        _ = y ω := by simp only [hy]; ring
    have h8 := Real.add_one_le_exp (y ω)
    have e : Real.exp (-(y ω)) * (1 + G ω * (m t ω - c t ω) ^ 2) + Real.exp (-(y ω)) * G ω * s =
        Real.exp (-(y ω)) * (1 + G ω * ((m t ω - c t ω) ^ 2 + s)) := by ring
    rw [e]
    calc Real.exp (-(y ω)) * (1 + G ω * ((m t ω - c t ω) ^ 2 + s))
        ≤ Real.exp (-(y ω)) * Real.exp (y ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp

end Kernel

/-! ## `lem:c10-bernstein`: the two conditional Bernstein tails -/

section Tails

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  (ℱ : Filtration ℕ m0) {Y m : ℕ → Ω → ℝ}

/-- Zero conditional variance: the observations equal their conditional means almost surely. -/
lemma ae_eq_of_var_zero
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => (0 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = m t ω := by
  rw [ae_all_iff]
  intro t
  have hWm : Measurable fun ω => (Y t ω - m t ω) ^ 2 :=
    (((hYm t).mono (ℱ.le (t + 1)) le_rfl).sub ((hmm t).mono (ℱ.le t) le_rfl)).pow_const 2
  have hWint : Integrable (fun ω => (Y t ω - m t ω) ^ 2) μ :=
    integrable_of_abs_le hWm (C := 1) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hY t ω).1, (hY t ω).2, (hm t ω).1, (hm t ω).2]
  have h1 : ∫ ω, (Y t ω - m t ω) ^ 2 ∂μ ≤ 0 := by
    rw [← integral_condExp (ℱ.le t)]
    calc ∫ ω, (μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t]) ω ∂μ ≤ ∫ _ω, (0 : ℝ) ∂μ :=
          integral_mono_ae integrable_condExp (integrable_const 0) (hvar t)
      _ = 0 := by simp
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Y t ω - m t ω)) hWint).mp
    (le_antisymm h1 (integral_nonneg fun ω => sq_nonneg _))
  filter_upwards [h2] with ω h
  have h3 : (Y t ω - m t ω) ^ 2 = 0 := h
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)

omit [IsFiniteMeasure μ] in
/-- An almost surely empty event has conditional probability `≤ c` for every `c ≥ 0`. -/
lemma condExp_indicator_le_of_ae_notMem {𝒢 : MeasurableSpace Ω} {E : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∉ E) {c : ℝ} (hc : 0 ≤ c) :
    μ[E.indicator (fun _ => (1 : ℝ)) | 𝒢] ≤ᵐ[μ] fun _ => c := by
  have h0 : E.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [h] with ω hω
    simp [Set.indicator_of_notMem hω]
  filter_upwards [condExp_congr_ae (m := 𝒢) h0] with ω hω
  rw [hω, condExp_zero]
  exact hc

/-- **`lem:c10-bernstein`, `eq:c10-mean-upper`.**  Observations `Y t ∈ [0,1]` with
`E[Y t | ℱ t] = m t` and `Var(Y t | ℱ t) ≤ s` (`eq:c10-variance-contract`); raw signed
coefficients `a t` (predictable, in particular frozen) with `|a t| ≤ b` and `∑ a_t² ≤ v`, where
`b`, `v` are frozen (`ℱ 0`-measurable).  With `V = s v`, for every `u > 0`:
`P(μ̂ - g·θ > √(2 V u) + b u/3 | ℋ) ≤ e^{-u}`. -/
theorem c10_bernstein_mean {a : ℕ → Ω → ℝ} {b v : Ω → ℝ} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (n : ℕ) (hb0 : ∀ ω, 0 ≤ b ω) (hab : ∀ t < n, ∀ ω, |a t ω| ≤ b ω)
    (hav : ∀ ω, ∑ t ∈ range n, a t ω ^ 2 ≤ v ω) :
    μ[{ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
        ∑ t ∈ range n, a t ω * (Y t ω - m t ω)}.indicator (fun _ => (1 : ℝ)) | ℱ 0]
      ≤ᵐ[μ] fun _ => Real.exp (-u) := by
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hb' : Measurable b := hbm.mono (ℱ.le 0) le_rfl
  have hv' : Measurable v := hvm.mono (ℱ.le 0) le_rfl
  have hSm : Measurable fun ω => ∑ t ∈ range n, a t ω * (Y t ω - m t ω) :=
    Finset.measurable_sum _ fun t _ => (ha' t).mul ((hY' t).sub (hm' t))
  have hEm : MeasurableSet {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
      ∑ t ∈ range n, a t ω * (Y t ω - m t ω)} :=
    measurableSet_lt ((((hv'.const_mul s).const_mul 2).mul_const u).sqrt.add
      ((hb'.mul_const u).div_const 3)) hSm
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => (sum_nonneg fun t _ => sq_nonneg (a t ω)).trans (hav ω)
  have hthr0 : ∀ ω, 0 ≤ Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 := fun ω =>
    add_nonneg (Real.sqrt_nonneg _) (by have := hb0 ω; positivity)
  rcases hs.eq_or_lt with hs0 | hspos
  · -- zero variance: the centred sum vanishes almost surely
    subst hs0
    have hae := ae_eq_of_var_zero (μ := μ) ℱ hYm hY hmm hm hvar
    refine condExp_indicator_le_of_ae_notMem ?_ (Real.exp_pos _).le
    filter_upwards [hae] with ω hω hmem
    have hS : ∑ t ∈ range n, a t ω * (Y t ω - m t ω) = 0 :=
      sum_eq_zero fun t _ => by rw [hω t, sub_self, mul_zero]
    have hmem' : Real.sqrt (2 * (0 * v ω) * u) + b ω * u / 3 <
        ∑ t ∈ range n, a t ω * (Y t ω - m t ω) := hmem
    rw [hS] at hmem'
    exact absurd hmem' (not_lt.mpr (hthr0 ω))
  classical
  set lam : Ω → ℝ := fun ω => if 0 < v ω then bernLam (s * v ω) (b ω) u else 0 with hlam
  have hlm : Measurable[ℱ 0] lam := by
    refine Measurable.ite (measurableSet_lt measurable_const hvm) ?_ measurable_const
    unfold bernLam
    have hr : Measurable[ℱ 0] fun ω => Real.sqrt (2 * u / (s * v ω)) :=
      ((hvm.const_mul s).const_div (2 * u)).sqrt
    exact hr.div (((hbm.mul hr).div_const 3).const_add 1)
  have hl0 : ∀ ω, 0 ≤ lam ω := fun ω => by
    simp only [hlam]
    split_ifs
    · exact bernLam_nonneg (hb0 ω)
    · exact le_rfl
  have hlb : ∀ ω, lam ω * b ω < 3 := fun ω => by
    simp only [hlam]
    split_ifs
    · exact bernLam_mul_lt (hb0 ω)
    · norm_num
  set a' : ℕ → Ω → ℝ := fun t ω => if t < n then a t ω else 0 with ha'def
  have ha'm : ∀ t, Measurable[ℱ t] (a' t) := fun t => by
    by_cases ht : t < n
    · simpa [ha'def, ht] using ham t
    · simp [ha'def, ht]
  have ha'b : ∀ t ω, |a' t ω| ≤ b ω := fun t ω => by
    by_cases ht : t < n
    · simpa [ha'def, ht] using hab t ht ω
    · simpa [ha'def, ht] using hb0 ω
  have hlt : ∀ t, Measurable[ℱ t] lam := fun t => hlm.mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hmgf := bernstein_mean_mgf (μ := μ) ℱ (α := fun t ω => lam ω * a' t ω)
    (κ := fun ω => lam ω * b ω) hspos hYm hY hmm hm hmean hvar
    (fun t => (hlt t).mul (ha'm t)) (hlm.mul hbm)
    (fun t ω => by
      rw [abs_mul, abs_of_nonneg (hl0 ω)]
      exact mul_le_mul_of_nonneg_left (ha'b t ω) (hl0 ω)) hlb n
  have hl' : Measurable lam := hlm.mono (ℱ.le 0) le_rfl
  have ha'' : ∀ t, Measurable (a' t) := fun t => (ha'm t).mono (ℱ.le t) le_rfl
  have hfm : Measurable fun ω => ∑ t ∈ range n, lam ω * a' t ω * (Y t ω - m t ω) -
      ∑ t ∈ range n, (lam ω * a' t ω) ^ 2 * s / (2 * (1 - lam ω * b ω / 3)) :=
    (Finset.measurable_sum _ fun t _ => (hl'.mul (ha'' t)).mul ((hY' t).sub (hm' t))).sub
      (Finset.measurable_sum _ fun t _ => (((hl'.mul (ha'' t)).pow_const 2).mul_const s).div
        ((((hl'.mul hb').div_const 3).const_sub 1).const_mul 2))
  have hD : ∀ ω, 0 < 2 * (1 - lam ω * b ω / 3) := fun ω => by linarith [hlb ω]
  have hfC : ∀ ω, ∑ t ∈ range n, lam ω * a' t ω * (Y t ω - m t ω) -
      ∑ t ∈ range n, (lam ω * a' t ω) ^ 2 * s / (2 * (1 - lam ω * b ω / 3)) ≤ n * 3 := by
    intro ω
    have h1 : ∑ t ∈ range n, lam ω * a' t ω * (Y t ω - m t ω) ≤ ∑ _t ∈ range n, (3 : ℝ) := by
      refine sum_le_sum fun t _ => ?_
      have h2 : |lam ω * a' t ω * (Y t ω - m t ω)| ≤ lam ω * b ω * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hl0 ω)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ha'b t ω) (hl0 ω))
          (abs_le.mpr ⟨by linarith [(hY t ω).1, (hm t ω).2], by linarith [(hY t ω).2, (hm t ω).1]⟩)
          (abs_nonneg _) (mul_nonneg (hl0 ω) (hb0 ω))
      linarith [(abs_le.mp h2).2, hlb ω]
    have h2 : 0 ≤ ∑ t ∈ range n, (lam ω * a' t ω) ^ 2 * s / (2 * (1 - lam ω * b ω / 3)) :=
      sum_nonneg fun t _ => div_nonneg (mul_nonneg (sq_nonneg _) hs) (hD ω).le
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    linarith
  refine tail_of_mgf hfm hfC hmgf hEm fun ω hω => ?_
  have hω' : Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
      ∑ t ∈ range n, a t ω * (Y t ω - m t ω) := hω
  have hvpos : 0 < v ω := by
    by_contra hcon
    have hv00 : ∑ t ∈ range n, a t ω ^ 2 = 0 :=
      le_antisymm ((hav ω).trans (not_lt.mp hcon)) (sum_nonneg fun t _ => sq_nonneg _)
    have hz := (sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (a t ω)).mp hv00
    have hS : ∑ t ∈ range n, a t ω * (Y t ω - m t ω) = 0 :=
      sum_eq_zero fun t ht => by
        rw [pow_eq_zero_iff (two_ne_zero)|>.mp (hz t ht), zero_mul]
    rw [hS] at hω'
    exact absurd hω' (not_lt.mpr (hthr0 ω))
  have hlω : lam ω = bernLam (s * v ω) (b ω) u := by simp only [hlam, hvpos, ↓reduceIte]
  have e1 : ∑ t ∈ range n, lam ω * a' t ω * (Y t ω - m t ω) =
      lam ω * ∑ t ∈ range n, a t ω * (Y t ω - m t ω) := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    simp only [ha'def, mem_range.mp ht, ↓reduceIte]
    ring
  have e2 : ∑ t ∈ range n, (lam ω * a' t ω) ^ 2 * s / (2 * (1 - lam ω * b ω / 3)) =
      lam ω ^ 2 * (s * ∑ t ∈ range n, a t ω ^ 2) / (2 * (1 - lam ω * b ω / 3)) := by
    rw [mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun t ht => ?_
    simp only [ha'def, mem_range.mp ht, ↓reduceIte]
    ring
  rw [e1, e2]
  have h3 : lam ω ^ 2 * (s * ∑ t ∈ range n, a t ω ^ 2) / (2 * (1 - lam ω * b ω / 3)) ≤
      lam ω ^ 2 * (s * v ω) / (2 * (1 - lam ω * b ω / 3)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hav ω) hs) (sq_nonneg _)) (hD ω).le
  have h4 := bernLam_exponent (mul_pos hspos hvpos) (hb0 ω) hu hω'.le
  rw [← hlω] at h4
  linarith

/-- **`lem:c10-bernstein`, `eq:c10-Q-upper`.**  Same block; the centres `c t ∈ [0,1]`
(predictable, in particular the frozen pilot) obey `|c t - m t| ≤ h`.  With `W = (s + h²) v`,
for every `u > 0`: `P(Q > W + √(2 b² W u) + b² u/3 | ℋ) ≤ e^{-u}`, where
`Q = ∑ a_t² (Y_t - c_t)²`. -/
theorem c10_bernstein_resid {a c : ℕ → Ω → ℝ} {b v : Ω → ℝ} {s h u : ℝ} (hs : 0 ≤ s)
    (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hch : ∀ t ω, |c t ω - m t ω| ≤ h)
    (n : ℕ) (hb0 : ∀ ω, 0 ≤ b ω) (hab : ∀ t < n, ∀ ω, |a t ω| ≤ b ω)
    (hav : ∀ ω, ∑ t ∈ range n, a t ω ^ 2 ≤ v ω) :
    μ[{ω | (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 <
        ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2}.indicator (fun _ => (1 : ℝ)) | ℱ 0]
      ≤ᵐ[μ] fun _ => Real.exp (-u) := by
  set q : ℝ := s + h ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hc' : ∀ t, Measurable (c t) := fun t => (hcm t).mono (ℱ.le t) le_rfl
  have hb' : Measurable b := hbm.mono (ℱ.le 0) le_rfl
  have hv' : Measurable v := hvm.mono (ℱ.le 0) le_rfl
  have hQm : Measurable fun ω => ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 :=
    Finset.measurable_sum _ fun t _ => ((ha' t).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2)
  have hEm : MeasurableSet {ω | q * v ω + Real.sqrt (2 * (b ω ^ 2 * (q * v ω)) * u) +
      b ω ^ 2 * u / 3 < ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} :=
    measurableSet_lt (((hv'.const_mul q).add
      (((((hb'.pow_const 2).mul (hv'.const_mul q)).const_mul 2).mul_const u).sqrt)).add
      (((hb'.pow_const 2).mul_const u).div_const 3)) hQm
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => (sum_nonneg fun t _ => sq_nonneg (a t ω)).trans (hav ω)
  have hthr0 : ∀ ω, 0 ≤ q * v ω + Real.sqrt (2 * (b ω ^ 2 * (q * v ω)) * u) +
      b ω ^ 2 * u / 3 := fun ω =>
    add_nonneg (add_nonneg (mul_nonneg hq0 (hv0 ω)) (Real.sqrt_nonneg _)) (by positivity)
  rcases hq0.eq_or_lt with hq00 | hqpos
  · -- `s = 0` and `h = 0`: all residuals vanish almost surely
    have hs0 : s = 0 := by nlinarith [sq_nonneg h]
    have hh0 : h ^ 2 = 0 := by nlinarith [sq_nonneg h]
    have hh : h = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hh0
    have hae := ae_eq_of_var_zero (μ := μ) ℱ hYm hY hmm hm (by simpa [hs0] using hvar)
    refine condExp_indicator_le_of_ae_notMem ?_ (Real.exp_pos _).le
    filter_upwards [hae] with ω hω hmem
    have hQ0 : ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 = 0 :=
      sum_eq_zero fun t _ => by
        have h1 := hch t ω
        rw [hh] at h1
        have h2 : c t ω - m t ω = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        have h3 : Y t ω - c t ω = 0 := by rw [hω t]; linarith
        rw [h3]
        ring
    have hmem' : q * v ω + Real.sqrt (2 * (b ω ^ 2 * (q * v ω)) * u) + b ω ^ 2 * u / 3 <
        ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 := hmem
    rw [hQ0] at hmem'
    exact absurd hmem' (not_lt.mpr (hthr0 ω))
  classical
  set lam : Ω → ℝ := fun ω =>
    if 0 < b ω ^ 2 * (q * v ω) then bernLam (b ω ^ 2 * (q * v ω)) (b ω ^ 2) u else 0 with hlam
  have hVm : Measurable[ℱ 0] fun ω => b ω ^ 2 * (q * v ω) :=
    (hbm.pow_const 2).mul (hvm.const_mul q)
  have hlm : Measurable[ℱ 0] lam := by
    refine Measurable.ite (measurableSet_lt measurable_const hVm) ?_ measurable_const
    unfold bernLam
    have hr : Measurable[ℱ 0] fun ω => Real.sqrt (2 * u / (b ω ^ 2 * (q * v ω))) :=
      (hVm.const_div (2 * u)).sqrt
    exact hr.div ((((hbm.pow_const 2).mul hr).div_const 3).const_add 1)
  have hl0 : ∀ ω, 0 ≤ lam ω := fun ω => by
    simp only [hlam]
    split_ifs
    · exact bernLam_nonneg (sq_nonneg _)
    · exact le_rfl
  have hlb : ∀ ω, lam ω * b ω ^ 2 < 3 := fun ω => by
    simp only [hlam]
    split_ifs
    · exact bernLam_mul_lt (sq_nonneg _)
    · norm_num
  set a' : ℕ → Ω → ℝ := fun t ω => if t < n then a t ω else 0 with ha'def
  have ha'm : ∀ t, Measurable[ℱ t] (a' t) := fun t => by
    by_cases ht : t < n
    · simpa [ha'def, ht] using ham t
    · simp [ha'def, ht]
  have ha'b : ∀ t ω, a' t ω ^ 2 ≤ b ω ^ 2 := fun t ω => by
    by_cases ht : t < n
    · have := abs_le.mp (hab t ht ω)
      simp only [ha'def, ht, ↓reduceIte]
      nlinarith
    · simp only [ha'def, ht, ↓reduceIte]
      nlinarith [sq_nonneg (b ω)]
  have hlt : ∀ t, Measurable[ℱ t] lam := fun t => hlm.mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hmgf := bernstein_resid_mgf (μ := μ) ℱ (x := fun t ω => lam ω * a' t ω ^ 2)
    (β := fun ω => lam ω * b ω ^ 2) (h := h) hs hYm hY hmm hm hmean hvar
    (fun t => (hlt t).mul ((ha'm t).pow_const 2)) (hlm.mul (hbm.pow_const 2))
    (fun t ω => mul_nonneg (hl0 ω) (sq_nonneg _))
    (fun t ω => mul_le_mul_of_nonneg_left (ha'b t ω) (hl0 ω)) hlb hcm hc hch n
  have hl' : Measurable lam := hlm.mono (ℱ.le 0) le_rfl
  have ha'' : ∀ t, Measurable (a' t) := fun t => (ha'm t).mono (ℱ.le t) le_rfl
  have hfm : Measurable fun ω => ∑ t ∈ range n, lam ω * a' t ω ^ 2 * (Y t ω - c t ω) ^ 2 -
      ∑ t ∈ range n, (s + h ^ 2) * (lam ω * a' t ω ^ 2) *
        (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) :=
    (Finset.measurable_sum _ fun t _ =>
      (hl'.mul ((ha'' t).pow_const 2)).mul (((hY' t).sub (hc' t)).pow_const 2)).sub
      (Finset.measurable_sum _ fun t _ => ((hl'.mul ((ha'' t).pow_const 2)).const_mul _).mul
        (((hl'.mul (hb'.pow_const 2)).div
          ((((hl'.mul (hb'.pow_const 2)).div_const 3).const_sub 1).const_mul 2)).const_add 1))
  have hD : ∀ ω, 0 < 2 * (1 - lam ω * b ω ^ 2 / 3) := fun ω => by linarith [hlb ω]
  have hg0 : ∀ ω, 0 ≤ lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3)) := fun ω =>
    div_nonneg (mul_nonneg (hl0 ω) (sq_nonneg _)) (hD ω).le
  have hfC : ∀ ω, ∑ t ∈ range n, lam ω * a' t ω ^ 2 * (Y t ω - c t ω) ^ 2 -
      ∑ t ∈ range n, (s + h ^ 2) * (lam ω * a' t ω ^ 2) *
        (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) ≤ n * 3 := by
    intro ω
    have h1 : ∑ t ∈ range n, lam ω * a' t ω ^ 2 * (Y t ω - c t ω) ^ 2 ≤
        ∑ _t ∈ range n, (3 : ℝ) := by
      refine sum_le_sum fun t _ => ?_
      have hw1 : (Y t ω - c t ω) ^ 2 ≤ 1 := by
        nlinarith [(hY t ω).1, (hY t ω).2, (hc t ω).1, (hc t ω).2]
      have h2 : lam ω * a' t ω ^ 2 * (Y t ω - c t ω) ^ 2 ≤ lam ω * b ω ^ 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (ha'b t ω) (hl0 ω)) hw1 (sq_nonneg _)
          (mul_nonneg (hl0 ω) (sq_nonneg _))
      linarith [hlb ω]
    have h2 : 0 ≤ ∑ t ∈ range n, (s + h ^ 2) * (lam ω * a' t ω ^ 2) *
        (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) :=
      sum_nonneg fun t _ => mul_nonneg (mul_nonneg hq0 (mul_nonneg (hl0 ω) (sq_nonneg _)))
        (by linarith [hg0 ω])
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    linarith
  refine tail_of_mgf hfm hfC hmgf hEm fun ω hω => ?_
  have hω' : q * v ω + Real.sqrt (2 * (b ω ^ 2 * (q * v ω)) * u) + b ω ^ 2 * u / 3 <
      ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 := hω
  have hVpos : 0 < b ω ^ 2 * (q * v ω) := by
    by_contra hcon
    have hz : ∀ t ∈ range n, a t ω = 0 := by
      intro t ht
      rcases (hb0 ω).eq_or_lt with hb00 | hbpos
      · have := hab t (mem_range.mp ht) ω
        rw [← hb00] at this
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      · have hv00 : v ω ≤ 0 := by
          by_contra hv1
          exact hcon (by have := not_le.mp hv1; positivity)
        have hsum : ∑ t ∈ range n, a t ω ^ 2 = 0 :=
          le_antisymm ((hav ω).trans hv00) (sum_nonneg fun t _ => sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp
          ((sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (a t ω)).mp hsum t ht)
    have hQ0 : ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 = 0 :=
      sum_eq_zero fun t ht => by rw [hz t ht]; ring
    rw [hQ0] at hω'
    exact absurd hω' (not_lt.mpr (hthr0 ω))
  have hlω : lam ω = bernLam (b ω ^ 2 * (q * v ω)) (b ω ^ 2) u := by
    simp only [hlam, hVpos, ↓reduceIte]
  have e1 : ∑ t ∈ range n, lam ω * a' t ω ^ 2 * (Y t ω - c t ω) ^ 2 =
      lam ω * ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    simp only [ha'def, mem_range.mp ht, ↓reduceIte]
    ring
  have e2 : ∑ t ∈ range n, (s + h ^ 2) * (lam ω * a' t ω ^ 2) *
        (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) =
      q * lam ω * (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) *
        ∑ t ∈ range n, a t ω ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    simp only [ha'def, mem_range.mp ht, ↓reduceIte]
    ring
  rw [e1, e2]
  have h3 : q * lam ω * (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) *
      ∑ t ∈ range n, a t ω ^ 2 ≤
      q * lam ω * (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) * v ω :=
    mul_le_mul_of_nonneg_left (hav ω)
      (mul_nonneg (mul_nonneg hq0 (hl0 ω)) (by linarith [hg0 ω]))
  have h4 := bernLam_exponent (x := ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2 - q * v ω)
    hVpos (sq_nonneg (b ω)) hu (by linarith)
  rw [← hlω] at h4
  have e3 : q * lam ω * (1 + lam ω * b ω ^ 2 / (2 * (1 - lam ω * b ω ^ 2 / 3))) * v ω =
      lam ω * (q * v ω) +
        lam ω ^ 2 * (b ω ^ 2 * (q * v ω)) / (2 * (1 - lam ω * b ω ^ 2 / 3)) := by
    ring
  rw [e3] at h3
  linarith

/-- `√(2 b² W u) ≤ W + b² u/2`, the second inequality of `eq:c10-Q-upper`:
`W + √(2 b² W u) + b² u/3 ≤ 2 W + (5/6) b² u`. -/
lemma c10_Q_upper_second {b W u : ℝ} (hW : 0 ≤ W) (hu : 0 ≤ u) :
    W + Real.sqrt (2 * (b ^ 2 * W) * u) + b ^ 2 * u / 3 ≤ 2 * W + 5 / 6 * b ^ 2 * u := by
  have h1 : Real.sqrt (2 * (b ^ 2 * W) * u) ≤ W + b ^ 2 * u / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (W - b ^ 2 * u / 2)]
  linarith

/-- **Two conditional Bernstein bounds (`lem:c10-bernstein`).**  A fixed block of `n` raw
observations with predictable (in particular frozen) signed coefficients `|a t| ≤ b`,
`∑ a_t² ≤ v`, and centres with `|c t - m t| ≤ h` (`‖c - θ‖_∞ ≤ h`); `V = s v`,
`W = (s + h²) v`.  For every `u > 0`, the event on which `eq:c10-mean-upper` or the first
inequality of `eq:c10-Q-upper` fails has conditional probability at most `2 e^{-u}` given the
planning history; the second inequality of `eq:c10-Q-upper` is the pointwise
`c10_Q_upper_second`.  Independence of the two failure events is not used. -/
theorem c10_bernstein {a c : ℕ → Ω → ℝ} {b v : Ω → ℝ} {s h u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hch : ∀ t ω, |c t ω - m t ω| ≤ h)
    (n : ℕ) (hb0 : ∀ ω, 0 ≤ b ω) (hab : ∀ t < n, ∀ ω, |a t ω| ≤ b ω)
    (hav : ∀ ω, ∑ t ∈ range n, a t ω ^ 2 ≤ v ω) {H : Set Ω} (hH : MeasurableSet[ℱ 0] H) :
    μ.real ({ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range n, a t ω * (Y t ω - m t ω) ∨
        (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} ∩ H) ≤
      2 * Real.exp (-u) * μ.real H := by
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hc' : ∀ t, Measurable (c t) := fun t => (hcm t).mono (ℱ.le t) le_rfl
  have hb' : Measurable b := hbm.mono (ℱ.le 0) le_rfl
  have hv' : Measurable v := hvm.mono (ℱ.le 0) le_rfl
  have hE1 : MeasurableSet {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
      ∑ t ∈ range n, a t ω * (Y t ω - m t ω)} :=
    measurableSet_lt ((((hv'.const_mul s).const_mul 2).mul_const u).sqrt.add
      ((hb'.mul_const u).div_const 3))
      (Finset.measurable_sum _ fun t _ => (ha' t).mul ((hY' t).sub (hm' t)))
  have hE2 : MeasurableSet {ω | (s + h ^ 2) * v ω +
      Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) + b ω ^ 2 * u / 3 <
      ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} :=
    measurableSet_lt (((hv'.const_mul _).add
      (((((hb'.pow_const 2).mul (hv'.const_mul _)).const_mul 2).mul_const u).sqrt)).add
      (((hb'.pow_const 2).mul_const u).div_const 3))
      (Finset.measurable_sum _ fun t _ =>
        ((ha' t).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2))
  have h1 := measureReal_inter_le_of_condExp (ℱ.le 0) hE1
    (c10_bernstein_mean (μ := μ) ℱ hs hu hYm hY hmm hm hmean hvar ham hbm hvm n hb0 hab hav) hH
  have h2 := measureReal_inter_le_of_condExp (ℱ.le 0) hE2
    (c10_bernstein_resid (μ := μ) ℱ hs hu hYm hY hmm hm hmean hvar ham hbm hvm hcm hc hch n hb0
      hab hav) hH
  have hsub : {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range n, a t ω * (Y t ω - m t ω) ∨
        (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} ∩ H ⊆
      ({ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range n, a t ω * (Y t ω - m t ω)} ∩ H) ∪
      ({ω | (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} ∩ H) := by
    rintro ω ⟨h | h, hωH⟩
    · exact Or.inl ⟨h, hωH⟩
    · exact Or.inr ⟨h, hωH⟩
  calc _ ≤ μ.real (_ ∪ _) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-u) * μ.real H + Real.exp (-u) * μ.real H := add_le_add h1 h2
    _ = 2 * Real.exp (-u) * μ.real H := by ring

/-- **`lem:c10-bernstein` on a frozen block of history-dependent length.**  `H ∈ ℋ = ℱ 0` is an
event of the planning history on which the frozen raw coefficients `a t` (block length `len`)
satisfy `|a t| ≤ b`, `∑ a_t² ≤ v` and the frozen centres satisfy `|c t - m t| ≤ h`
(`‖c - θ‖_∞ ≤ h`; e.g. `H` contains the good-pilot event).  Then for every `u > 0` the
probability of `H` and a failure of `eq:c10-mean-upper` or of `eq:c10-Q-upper` is at most
`2 e^{-u} P(H)`. -/
theorem c10_bernstein_block {a c : ℕ → Ω → ℝ} {b v : Ω → ℝ} {len : Ω → ℕ} {H : Set Ω}
    {s h u : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ 0] (a t))
    (hcm : ∀ t, Measurable[ℱ 0] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (hlen : ∀ k, MeasurableSet[ℱ 0] {ω | len ω = k}) (hH : MeasurableSet[ℱ 0] H)
    (hHb : ∀ ω ∈ H, 0 ≤ b ω ∧ ∀ t < len ω, |a t ω| ≤ b ω)
    (hHv : ∀ ω ∈ H, ∑ t ∈ range (len ω), a t ω ^ 2 ≤ v ω)
    (hHc : ∀ ω ∈ H, ∀ t < len ω, |c t ω - m t ω| ≤ h) :
    μ (H ∩ {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range (len ω), a t ω * (Y t ω - m t ω) ∨
        (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2}) ≤
      ENNReal.ofReal (2 * Real.exp (-u)) * μ H := by
  refine measure_inter_le_of_cells (ℱ.le 0 _ hH) (fun k => ℱ.le 0 _ (hlen k)) fun k => ?_
  have hHk : MeasurableSet[ℱ 0] (H ∩ {ω | len ω = k}) := hH.inter (hlen k)
  refine measure_le_of_measureReal_le (by positivity) ?_
  classical
  set Hk : Set Ω := H ∩ {ω | len ω = k} with hHkdef
  set a' : ℕ → Ω → ℝ := fun t ω => if ω ∈ Hk then a t ω else 0 with ha'def
  set b' : Ω → ℝ := fun ω => if ω ∈ Hk then b ω else 0 with hb'def
  set v' : Ω → ℝ := fun ω => if ω ∈ Hk then v ω else 0 with hv'def
  set c' : ℕ → Ω → ℝ := fun t =>
    if t < k then (fun ω => if ω ∈ Hk then c t ω else m t ω) else m t with hc'def
  have ha'm : ∀ t, Measurable[ℱ t] (a' t) := fun t =>
    (Measurable.ite hHk (ham t) measurable_const).mono (ℱ.mono (Nat.zero_le t)) le_rfl
  have hb'm : Measurable[ℱ 0] b' := Measurable.ite hHk hbm measurable_const
  have hv'm : Measurable[ℱ 0] v' := Measurable.ite hHk hvm measurable_const
  have hc'm : ∀ t, Measurable[ℱ t] (c' t) := fun t => by
    by_cases ht : t < k
    · simp only [hc'def, ht, ↓reduceIte]
      exact Measurable.ite (ℱ.mono (Nat.zero_le t) _ hHk)
        ((hcm t).mono (ℱ.mono (Nat.zero_le t)) le_rfl) (hmm t)
    · simp only [hc'def, ht, ↓reduceIte]
      exact hmm t
  have hc'mem : ∀ t ω, c' t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω => by
    by_cases ht : t < k
    · simp only [hc'def, ht, ↓reduceIte]
      split_ifs
      · exact hc t ω
      · exact hm t ω
    · simp only [hc'def, ht, ↓reduceIte]
      exact hm t ω
  have hc'h : ∀ t ω, |c' t ω - m t ω| ≤ h := fun t ω => by
    by_cases ht : t < k
    · simp only [hc'def, ht, ↓reduceIte]
      split_ifs with hω
      · exact hHc ω hω.1 t (by rw [show len ω = k from hω.2]; exact ht)
      · simpa using hh
    · simp only [hc'def, ht, ↓reduceIte]
      simpa using hh
  have hb'0 : ∀ ω, 0 ≤ b' ω := fun ω => by
    simp only [hb'def]
    split_ifs with hω
    · exact (hHb ω hω.1).1
    · exact le_rfl
  have hab' : ∀ t < k, ∀ ω, |a' t ω| ≤ b' ω := fun t ht ω => by
    simp only [ha'def, hb'def]
    split_ifs with hω
    · exact (hHb ω hω.1).2 t (by rw [show len ω = k from hω.2]; exact ht)
    · simp
  have hav' : ∀ ω, ∑ t ∈ range k, a' t ω ^ 2 ≤ v' ω := fun ω => by
    simp only [ha'def, hv'def]
    split_ifs with hω
    · have := hHv ω hω.1
      rwa [show len ω = k from hω.2] at this
    · simp
  have main := c10_bernstein (μ := μ) ℱ (a := a') (c := c') (b := b') (v := v') (h := h) hs hu
    hYm hY hmm hm hmean hvar ha'm hb'm hv'm hc'm hc'mem hc'h k hb'0 hab' hav' hHk
  refine le_trans (measureReal_mono ?_) main
  rintro ω ⟨hωk, hbad⟩
  refine ⟨?_, hωk⟩
  have hlenk : len ω = k := hωk.2
  have ea : ∀ t, a' t ω = a t ω := fun t => by simp only [ha'def, hωk, ↓reduceIte]
  have eb : b' ω = b ω := by simp only [hb'def, hωk, ↓reduceIte]
  have ev : v' ω = v ω := by simp only [hv'def, hωk, ↓reduceIte]
  have ec : ∀ t ∈ range k, c' t ω = c t ω := fun t ht => by
    simp only [hc'def, mem_range.mp ht, hωk, ↓reduceIte]
  have hbad' : Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
        ∑ t ∈ range (len ω), a t ω * (Y t ω - m t ω) ∨
      (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
        b ω ^ 2 * u / 3 < ∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2 := hbad
  rw [hlenk] at hbad'
  show Real.sqrt (2 * (s * v' ω) * u) + b' ω * u / 3 <
        ∑ t ∈ range k, a' t ω * (Y t ω - m t ω) ∨
      (s + h ^ 2) * v' ω + Real.sqrt (2 * (b' ω ^ 2 * ((s + h ^ 2) * v' ω)) * u) +
        b' ω ^ 2 * u / 3 < ∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c' t ω) ^ 2
  rw [eb, ev, sum_congr rfl (fun t _ => by rw [ea t] :
      ∀ t ∈ range k, a' t ω * (Y t ω - m t ω) = a t ω * (Y t ω - m t ω)),
    sum_congr rfl (fun t ht => by rw [ea t, ec t ht] :
      ∀ t ∈ range k, a' t ω ^ 2 * (Y t ω - c' t ω) ^ 2 = a t ω ^ 2 * (Y t ω - c t ω) ^ 2)]
  exact hbad'

/-- `c10_bernstein_mean` on events of the conditioning history. -/
theorem c10_bernstein_mean_measure {a : ℕ → Ω → ℝ} {b v : Ω → ℝ} {s u : ℝ} (hs : 0 ≤ s)
    (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (n : ℕ) (hb0 : ∀ ω, 0 ≤ b ω) (hab : ∀ t < n, ∀ ω, |a t ω| ≤ b ω)
    (hav : ∀ ω, ∑ t ∈ range n, a t ω ^ 2 ≤ v ω) {H : Set Ω} (hH : MeasurableSet[ℱ 0] H) :
    μ.real ({ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range n, a t ω * (Y t ω - m t ω)} ∩ H) ≤ Real.exp (-u) * μ.real H := by
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hm' : ∀ t, Measurable (m t) := fun t => (hmm t).mono (ℱ.le t) le_rfl
  have hb' : Measurable b := hbm.mono (ℱ.le 0) le_rfl
  have hv' : Measurable v := hvm.mono (ℱ.le 0) le_rfl
  have hE1 : MeasurableSet {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
      ∑ t ∈ range n, a t ω * (Y t ω - m t ω)} :=
    measurableSet_lt ((((hv'.const_mul s).const_mul 2).mul_const u).sqrt.add
      ((hb'.mul_const u).div_const 3))
      (Finset.measurable_sum _ fun t _ => (ha' t).mul ((hY' t).sub (hm' t)))
  exact measureReal_inter_le_of_condExp (ℱ.le 0) hE1
    (c10_bernstein_mean (μ := μ) ℱ hs hu hYm hY hmm hm hmean hvar ham hbm hvm n hb0 hab hav) hH

/-- `c10_bernstein_resid` on events of the conditioning history. -/
theorem c10_bernstein_resid_measure {a c : ℕ → Ω → ℝ} {b v : Ω → ℝ} {s h u : ℝ} (hs : 0 ≤ s)
    (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ t] (a t)) (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (hcm : ∀ t, Measurable[ℱ t] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hch : ∀ t ω, |c t ω - m t ω| ≤ h)
    (n : ℕ) (hb0 : ∀ ω, 0 ≤ b ω) (hab : ∀ t < n, ∀ ω, |a t ω| ≤ b ω)
    (hav : ∀ ω, ∑ t ∈ range n, a t ω ^ 2 ≤ v ω) {H : Set Ω} (hH : MeasurableSet[ℱ 0] H) :
    μ.real ({ω | (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} ∩ H) ≤
      Real.exp (-u) * μ.real H := by
  have hY' : ∀ t, Measurable (Y t) := fun t => (hYm t).mono (ℱ.le (t + 1)) le_rfl
  have ha' : ∀ t, Measurable (a t) := fun t => (ham t).mono (ℱ.le t) le_rfl
  have hc' : ∀ t, Measurable (c t) := fun t => (hcm t).mono (ℱ.le t) le_rfl
  have hb' : Measurable b := hbm.mono (ℱ.le 0) le_rfl
  have hv' : Measurable v := hvm.mono (ℱ.le 0) le_rfl
  have hE2 : MeasurableSet {ω | (s + h ^ 2) * v ω +
      Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) + b ω ^ 2 * u / 3 <
      ∑ t ∈ range n, a t ω ^ 2 * (Y t ω - c t ω) ^ 2} :=
    measurableSet_lt (((hv'.const_mul _).add
      (((((hb'.pow_const 2).mul (hv'.const_mul _)).const_mul 2).mul_const u).sqrt)).add
      (((hb'.pow_const 2).mul_const u).div_const 3))
      (Finset.measurable_sum _ fun t _ =>
        ((ha' t).pow_const 2).mul (((hY' t).sub (hc' t)).pow_const 2))
  exact measureReal_inter_le_of_condExp (ℱ.le 0) hE2
    (c10_bernstein_resid (μ := μ) ℱ hs hu hYm hY hmm hm hmean hvar ham hbm hvm hcm hc hch n hb0
      hab hav) hH

/-- **`lem:c10-bernstein` on a frozen block of history-dependent length, each tail separately.**
Same setting as `c10_bernstein_block`; each of `eq:c10-mean-upper` and `eq:c10-Q-upper` fails
on `H` with probability at most `e^{-u} P(H)`. -/
theorem c10_bernstein_block_each {a c : ℕ → Ω → ℝ} {b v : Ω → ℝ} {len : Ω → ℕ} {H : Set Ω}
    {s h u : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hu : 0 < u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ 0] (a t))
    (hcm : ∀ t, Measurable[ℱ 0] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hbm : Measurable[ℱ 0] b) (hvm : Measurable[ℱ 0] v)
    (hlen : ∀ k, MeasurableSet[ℱ 0] {ω | len ω = k}) (hH : MeasurableSet[ℱ 0] H)
    (hHb : ∀ ω ∈ H, 0 ≤ b ω ∧ ∀ t < len ω, |a t ω| ≤ b ω)
    (hHv : ∀ ω ∈ H, ∑ t ∈ range (len ω), a t ω ^ 2 ≤ v ω)
    (hHc : ∀ ω ∈ H, ∀ t < len ω, |c t ω - m t ω| ≤ h) :
    μ (H ∩ {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range (len ω), a t ω * (Y t ω - m t ω)}) ≤
      ENNReal.ofReal (Real.exp (-u)) * μ H ∧
    μ (H ∩ {ω | (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2}) ≤
      ENNReal.ofReal (Real.exp (-u)) * μ H := by
  have loc : ∀ k : ℕ,
      μ ((H ∩ {ω | len ω = k}) ∩ {ω | Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range (len ω), a t ω * (Y t ω - m t ω)}) ≤
        ENNReal.ofReal (Real.exp (-u)) * μ (H ∩ {ω | len ω = k}) ∧
      μ ((H ∩ {ω | len ω = k}) ∩ {ω | (s + h ^ 2) * v ω +
          Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) + b ω ^ 2 * u / 3 <
          ∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2}) ≤
        ENNReal.ofReal (Real.exp (-u)) * μ (H ∩ {ω | len ω = k}) := by
    intro k
    have hHk : MeasurableSet[ℱ 0] (H ∩ {ω | len ω = k}) := hH.inter (hlen k)
    classical
    set Hk : Set Ω := H ∩ {ω | len ω = k} with hHkdef
    set a' : ℕ → Ω → ℝ := fun t ω => if ω ∈ Hk then a t ω else 0 with ha'def
    set b' : Ω → ℝ := fun ω => if ω ∈ Hk then b ω else 0 with hb'def
    set v' : Ω → ℝ := fun ω => if ω ∈ Hk then v ω else 0 with hv'def
    set c' : ℕ → Ω → ℝ := fun t =>
      if t < k then (fun ω => if ω ∈ Hk then c t ω else m t ω) else m t with hc'def
    have ha'm : ∀ t, Measurable[ℱ t] (a' t) := fun t =>
      (Measurable.ite hHk (ham t) measurable_const).mono (ℱ.mono (Nat.zero_le t)) le_rfl
    have hb'm : Measurable[ℱ 0] b' := Measurable.ite hHk hbm measurable_const
    have hv'm : Measurable[ℱ 0] v' := Measurable.ite hHk hvm measurable_const
    have hc'm : ∀ t, Measurable[ℱ t] (c' t) := fun t => by
      by_cases ht : t < k
      · simp only [hc'def, ht, ↓reduceIte]
        exact Measurable.ite (ℱ.mono (Nat.zero_le t) _ hHk)
          ((hcm t).mono (ℱ.mono (Nat.zero_le t)) le_rfl) (hmm t)
      · simp only [hc'def, ht, ↓reduceIte]
        exact hmm t
    have hc'mem : ∀ t ω, c' t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω => by
      by_cases ht : t < k
      · simp only [hc'def, ht, ↓reduceIte]
        split_ifs
        · exact hc t ω
        · exact hm t ω
      · simp only [hc'def, ht, ↓reduceIte]
        exact hm t ω
    have hc'h : ∀ t ω, |c' t ω - m t ω| ≤ h := fun t ω => by
      by_cases ht : t < k
      · simp only [hc'def, ht, ↓reduceIte]
        split_ifs with hω
        · exact hHc ω hω.1 t (by rw [show len ω = k from hω.2]; exact ht)
        · simpa using hh
      · simp only [hc'def, ht, ↓reduceIte]
        simpa using hh
    have hb'0 : ∀ ω, 0 ≤ b' ω := fun ω => by
      simp only [hb'def]
      split_ifs with hω
      · exact (hHb ω hω.1).1
      · exact le_rfl
    have hab' : ∀ t < k, ∀ ω, |a' t ω| ≤ b' ω := fun t ht ω => by
      simp only [ha'def, hb'def]
      split_ifs with hω
      · exact (hHb ω hω.1).2 t (by rw [show len ω = k from hω.2]; exact ht)
      · simp
    have hav' : ∀ ω, ∑ t ∈ range k, a' t ω ^ 2 ≤ v' ω := fun ω => by
      simp only [ha'def, hv'def]
      split_ifs with hω
      · have := hHv ω hω.1
        rwa [show len ω = k from hω.2] at this
      · simp
    have main1 := c10_bernstein_mean_measure (μ := μ) ℱ (a := a') (b := b') (v := v') hs hu
      hYm hY hmm hm hmean hvar ha'm hb'm hv'm k hb'0 hab' hav' hHk
    have main2 := c10_bernstein_resid_measure (μ := μ) ℱ (a := a') (c := c') (b := b') (v := v')
      (h := h) hs hu hYm hY hmm hm hmean hvar ha'm hb'm hv'm hc'm hc'mem hc'h k hb'0 hab' hav' hHk
    have hloc : ∀ ω ∈ Hk, len ω = k ∧ (∀ t, a' t ω = a t ω) ∧ b' ω = b ω ∧ v' ω = v ω ∧
        ∀ t ∈ range k, c' t ω = c t ω := fun ω hωk =>
      ⟨hωk.2, fun t => by simp only [ha'def, hωk, ↓reduceIte],
        by simp only [hb'def, hωk, ↓reduceIte], by simp only [hv'def, hωk, ↓reduceIte],
        fun t ht => by simp only [hc'def, mem_range.mp ht, hωk, ↓reduceIte]⟩
    constructor
    · refine measure_le_of_measureReal_le (Real.exp_pos _).le (le_trans (measureReal_mono ?_) main1)
      rintro ω ⟨hωk, hbad⟩
      refine ⟨?_, hωk⟩
      obtain ⟨hlenk, ea, eb, ev, -⟩ := hloc ω hωk
      have hbad' : Real.sqrt (2 * (s * v ω) * u) + b ω * u / 3 <
          ∑ t ∈ range (len ω), a t ω * (Y t ω - m t ω) := hbad
      rw [hlenk] at hbad'
      show Real.sqrt (2 * (s * v' ω) * u) + b' ω * u / 3 <
          ∑ t ∈ range k, a' t ω * (Y t ω - m t ω)
      rw [eb, ev, sum_congr rfl (fun t _ => by rw [ea t] :
        ∀ t ∈ range k, a' t ω * (Y t ω - m t ω) = a t ω * (Y t ω - m t ω))]
      exact hbad'
    · refine measure_le_of_measureReal_le (Real.exp_pos _).le (le_trans (measureReal_mono ?_) main2)
      rintro ω ⟨hωk, hbad⟩
      refine ⟨?_, hωk⟩
      obtain ⟨hlenk, ea, eb, ev, ec⟩ := hloc ω hωk
      have hbad' : (s + h ^ 2) * v ω + Real.sqrt (2 * (b ω ^ 2 * ((s + h ^ 2) * v ω)) * u) +
          b ω ^ 2 * u / 3 < ∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2 := hbad
      rw [hlenk] at hbad'
      show (s + h ^ 2) * v' ω + Real.sqrt (2 * (b' ω ^ 2 * ((s + h ^ 2) * v' ω)) * u) +
          b' ω ^ 2 * u / 3 < ∑ t ∈ range k, a' t ω ^ 2 * (Y t ω - c' t ω) ^ 2
      rw [eb, ev, sum_congr rfl (fun t ht => by rw [ea t, ec t ht] :
        ∀ t ∈ range k, a' t ω ^ 2 * (Y t ω - c' t ω) ^ 2 = a t ω ^ 2 * (Y t ω - c t ω) ^ 2)]
      exact hbad'
  exact ⟨measure_inter_le_of_cells (ℱ.le 0 _ hH) (fun k => ℱ.le 0 _ (hlen k)) fun k => (loc k).1,
    measure_inter_le_of_cells (ℱ.le 0 _ hH) (fun k => ℱ.le 0 _ (hlen k)) fun k => (loc k).2⟩

/-! ## `lem:c10-power`: the probability clause -/

/-- **A sufficient empirical acceptance margin (`lem:c10-power`, `eq:c10-power-error`).**
`H ∈ ℋ` is an event of the planning history on which the pilot is good,
`|c t - m t| ≤ ε/8` (`‖c - θ‖_∞ ≤ ε/8`), the frozen raw coefficients of one contrast satisfy
`|a t| ≤ b`, `∑ |a t| ≤ 2` (`‖g‖₁ = 2`), and the grid conditions `1/2^j ≤ b ≤ 1` hold; `v = ∑ a_t²`.
For `1 ≤ T_j ≤ u`, the probability of `H` and
`μ̂ - g·θ + R_E(T_j) > 5 √(W u) + 7 b u`, `W = (s_* + ε²/64) v`, is at most `2 e^{-u} P(H)`.
This is `c10_bernstein_block` (`lem:c10-bernstein`) composed with `c10_power_det` (the
deterministic step, using `lem:c10-grid`). -/
theorem c10_power {a c : ℕ → Ω → ℝ} {b : Ω → ℝ} {len : Ω → ℕ} {H : Set Ω}
    {s ε T u : ℝ} (j : ℕ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hT : 1 ≤ T) (hTu : T ≤ u)
    (hYm : ∀ t, Measurable[ℱ (t + 1)] (Y t)) (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmm : ∀ t, Measurable[ℱ t] (m t)) (hm : ∀ t ω, m t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t, μ[Y t | ℱ t] =ᵐ[μ] m t)
    (hvar : ∀ t, μ[fun ω => (Y t ω - m t ω) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (ham : ∀ t, Measurable[ℱ 0] (a t))
    (hcm : ∀ t, Measurable[ℱ 0] (c t)) (hc : ∀ t ω, c t ω ∈ Set.Icc (0 : ℝ) 1)
    (hbm : Measurable[ℱ 0] b)
    (hlen : ∀ k, MeasurableSet[ℱ 0] {ω | len ω = k}) (hH : MeasurableSet[ℱ 0] H)
    (hHb : ∀ ω ∈ H, 0 < b ω ∧ b ω ≤ 1 ∧ 1 / 2 ^ j ≤ b ω ∧ ∀ t < len ω, |a t ω| ≤ b ω)
    (hHa : ∀ ω ∈ H, ∑ t ∈ range (len ω), |a t ω| ≤ 2)
    (hHc : ∀ ω ∈ H, ∀ t < len ω, |c t ω - m t ω| ≤ ε / 8) :
    μ (H ∩ {ω | 5 * Real.sqrt ((s + ε ^ 2 / 64) * (∑ t ∈ range (len ω), a t ω ^ 2) * u) +
          7 * b ω * u <
        ∑ t ∈ range (len ω), a t ω * (Y t ω - m t ω) +
          RE (b ω) (∑ t ∈ range (len ω), a t ω ^ 2 * (Y t ω - c t ω) ^ 2) T j}) ≤
      ENNReal.ofReal (2 * Real.exp (-u)) * μ H := by
  have hu : 0 < u := by linarith
  have hvm : Measurable[ℱ 0] fun ω => ∑ t ∈ range (len ω), a t ω ^ 2 :=
    NewDF.measurable_dep (J := len) (f := fun k ω => ∑ t ∈ range k, a t ω ^ 2) hlen
      fun k => Finset.measurable_sum _ fun t _ => (ham t).pow_const 2
  refine le_trans (measure_mono ?_) (c10_bernstein_block (μ := μ) ℱ (a := a) (c := c) (b := b)
    (v := fun ω => ∑ t ∈ range (len ω), a t ω ^ 2) (len := len) (h := ε / 8) hs (by positivity) hu
    hYm hY hmm hm hmean hvar ham hcm hc hbm hvm hlen hH
    (fun ω hω => ⟨(hHb ω hω).1.le, (hHb ω hω).2.2.2⟩) (fun ω _ => le_rfl) hHc)
  rintro ω ⟨hωH, hω⟩
  refine ⟨hωH, ?_⟩
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨hb0, hb1, hbj, hab⟩ := hHb ω hωH
  obtain ⟨hQ0, hQv, hv2b⟩ := c10_Q_range (n := len ω) (a := fun t => a t ω) (y := fun t => Y t ω)
    (c := fun t => c t ω) hb0.le (fun t ht => hab t (mem_range.mp ht)) (hHa ω hωH)
    (fun t _ => hY t ω) (fun t _ => hc t ω)
  have hv0 : 0 ≤ ∑ t ∈ range (len ω), a t ω ^ 2 := sum_nonneg fun t _ => sq_nonneg _
  have hW0 : 0 ≤ (s + (ε / 8) ^ 2) * ∑ t ∈ range (len ω), a t ω ^ 2 :=
    mul_nonneg (by positivity) hv0
  have h3 := h2.trans (c10_Q_upper_second (b := b ω) hW0 hu.le)
  have e : (s + (ε / 8) ^ 2) = s + ε ^ 2 / 64 := by ring
  rw [e] at h3
  have hdet := c10_power_det (j := j) (T := T) hb0 hb1 hbj hQ0 (hQv.trans hv2b) hT hTu
    (mul_nonneg hs hv0)
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε] : s ≤ s + ε ^ 2 / 64) hv0) h1 h3
  exact absurd hω (not_lt.mpr hdet)

/-- **`lem:c10-power`, the acceptance assertion.**  If the bound of `eq:c10-power-error` holds
with right side at most `m_z/2`, and the true margin is at least `m_z/2`
(`NewDF.c9_margin_true`, `lem:c9-margin`), the empirical test `μ̂ + R_E(T_j) ≤ ε` accepts. -/
lemma c10_power_accept {muhat gθ R rhs mz ε : ℝ} (h : muhat - gθ + R ≤ rhs) (hr : rhs ≤ mz / 2)
    (hmarg : mz / 2 ≤ ε - gθ) : muhat + R ≤ ε := by
  linarith

end Tails

/-! ## `thm:c10-safety` and `thm:c11-safety` for the policy's actions -/

section Policy

open JointRootCert.NewDF

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The range statistic `b = max_{i : g_i ≠ 0} |g_i| / N_i` of `eq:c10-stats` (terms with
`g_i = 0` vanish, and a contrast always has `g_z = 1`). -/
noncomputable def bmax [Nonempty ι] (g : ι → ℝ) (n : ι → ℕ) : ℝ :=
  univ.sup' univ_nonempty fun i => |g i| / (n i : ℝ)

/-- The observed residual sum `Q` of `eq:c10-stats` around the frozen pilot `c`, in raw form:
`Q = ∑_t (g_{I_t}/N_{I_t})² (Y_t - c_{I_t})²` (see `Qres_eq` for the coordinate form). -/
noncomputable def Qres (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (c : ι → ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range N, wgt g I N t ^ 2 * (y t - c (I t)) ^ 2

/-- `Q = ∑_i ∑_{k ≤ N_i} (g_i² / N_i²) (Y_{i,k} - c_i)²`, as displayed in `eq:c10-stats`. -/
lemma Qres_eq (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (c : ι → ℝ) (y : ℕ → ℝ) :
    Qres g I N c y = ∑ i, ∑ t ∈ (range N).filter (fun t => I t = i),
      g i ^ 2 / (cnt I N i : ℝ) ^ 2 * (y t - c i) ^ 2 := by
  have h := sum_block I N (fun i t => (g i / (cnt I N i : ℝ)) ^ 2 * (y t - c i) ^ 2)
  unfold Qres wgt
  rw [h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by rw [div_pow]

lemma abs_wgt_le_bmax [Nonempty ι] (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (t : ℕ) :
    |wgt g I N t| ≤ bmax g (cnt I N) := by
  unfold wgt bmax
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (cnt I N (I t)) : (0 : ℝ) ≤ _)]
  exact le_sup' (fun i => |g i| / (cnt I N i : ℝ)) (mem_univ (I t))

omit [DecidableEq ι] in
lemma bmax_pos [Nonempty ι] {g : ι → ℝ} {n : ι → ℕ} {z : ι} (hg : g z ≠ 0) (hn : 0 < n z) :
    0 < bmax g n := by
  have h1 : 0 < |g z| / (n z : ℝ) := by
    have : (0 : ℝ) < n z := by exact_mod_cast hn
    have := abs_pos.mpr hg
    positivity
  exact lt_of_lt_of_le h1 (le_sup' (fun i => |g i| / (n i : ℝ)) (mem_univ z))

omit [DecidableEq ι] in
lemma measurable_bmax [Nonempty ι] {mΩ : MeasurableSpace Ω} {g : Ω → ι → ℝ} {n : Ω → ι → ℝ}
    (hg : ∀ i, Measurable[mΩ] fun ω => g ω i) (hn : ∀ i, Measurable[mΩ] fun ω => n ω i) :
    Measurable[mΩ] fun ω => univ.sup' univ_nonempty fun i => |g ω i| / n ω i := by
  have e : (fun ω => univ.sup' univ_nonempty fun i => |g ω i| / n ω i) =
      univ.sup' univ_nonempty (fun i ω => |g ω i| / n ω i) := by
    funext ω
    rw [Finset.sup'_apply]
  rw [e]
  exact Finset.measurable_sup' _ fun i _ => ((hg i).max (hg i).neg).div (hn i)

/-- `g·θ = ∑_t a_t θ_{I_t}` for the raw coefficients `a_t = g_{I_t}/N_{I_t}`. -/
lemma sum_wgt_theta (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (θ : ι → ℝ)
    (hpos : ∀ i, g i ≠ 0 → 0 < cnt I N i) :
    ∑ t ∈ range N, wgt g I N t * θ (I t) = ∑ i, g i * θ i := by
  have h1 := muhat_sub g I N (fun _ => 0) θ hpos
  have h2 := muhat_eq g I N (fun _ => 0) hpos
  simp only [mul_zero, sum_const_zero] at h2
  rw [h2] at h1
  have h3 : ∑ t ∈ range N, wgt g I N t * ((0 : ℝ) - θ (I t)) =
      -∑ t ∈ range N, wgt g I N t * θ (I t) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h3] at h1
  linarith

/-- The combined test `eq:c10-test` of a frozen portfolio at threshold `T` and epoch `j`:
`μ̂_z + min {R_{H,z}(T), R_{E,z}(T)} ≤ ε` for every outsider `z`. -/
def Accept10 [Nonempty ι] {A : Type*} (supp : A → Finset ι) (ε T : ℝ) (j : ℕ) (a : A)
    (p : ι → ι → ℝ) (c : ι → ℝ) (I : ℕ → ι) (N : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ z, z ∉ supp a →
    muhat (NewDF.contrast (p z) z) I N y +
      min (RH (vproxy (NewDF.contrast (p z) z) (cnt I N)) T)
        (RE (bmax (NewDF.contrast (p z) z) (cnt I N)) (Qres (NewDF.contrast (p z) z) I N c y) T j) ≤ ε

/-- The Hoeffding test `eq:c9-test` implies the combined test `eq:c10-test`. -/
lemma accept10_of_accept [Nonempty ι] {A : Type*} {supp : A → Finset ι} {ε T : ℝ} {j : ℕ} {a : A}
    {p : ι → ι → ℝ} {c : ι → ℝ} {I : ℕ → ι} {N : ℕ} {y : ℕ → ℝ}
    (h : Accept supp ε T a p I N y) : Accept10 supp ε T j a p c I N y := fun z hz =>
  le_trans (add_le_add le_rfl (min_le_left _ _)) (h z hz)

/-- **Ever-error safety with observed-residual tuning (`thm:c10-safety`), for the policy's
actions, supports and mixtures.**

Attempted validation blocks `j = 0, 1, …` as in `NewDF.c9_safety`: block `j` has its filtration
`ℱ j` (`ℱ j 0` the complete planning history), satisfies the observation contract `eq:c9-model`
for the fixed `θ ∈ [0,1]^K`, and freezes, as arbitrary functions of that history, a proposed
action `act j`, one mixture `p j · z ∈ Δ(S_a)` per outsider, the pilot centre `c j ∈ [0,1]^K`, and
a sampling plan with positive counts on the active coordinates.  `reach j` is the event that
block `j` is attempted, `T_j ≥ log ((j+2)/α_j)` (`eq:c10-budget`), and the block returns its
action iff the combined test `eq:c10-test` (`Accept10`) passes for every outsider.

Conclusion: the probability of ever returning an incorrect action is at most `δ`.

This closes the action layer left abstract in `NewC10.c10_safety`: the offending outsider of a
wrong action is selected measurably through `NewC10.offending_contrast` (which discharges the
hypothesis `hWε` there with the strict inequality `g·θ > ε`), and the passage from `(g, N, I)`
to the raw coefficients `a_t = g_{I_t}/N_{I_t}` is `muhat_eq`, `sum_wgt_sq`, `sum_wgt_theta`,
`abs_wgt_le_bmax`.  No error is allocated over outsiders, mixtures or candidate actions. -/
theorem c10_safety_policy [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z))
    (hcnt : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      0 < cnt (I j ω) (N j ω) i)
    (c : ℕ → Ω → ι → ℝ) (hcm : ∀ j i, Measurable[ℱ j 0] fun ω => c j ω i)
    (hc : ∀ j ω i, c j ω i ∈ Set.Icc (0 : ℝ) 1)
    (reach : ℕ → Set Ω) (hreach : ∀ j, MeasurableSet[ℱ j 0] (reach j))
    (T : ℕ → ℝ) (hT : ∀ j : ℕ, Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) ≤ T j) :
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        Accept10 supp ε (T j) j (act j ω) (p j ω) (c j ω) (I j ω) (N j ω) (fun t => Y j t ω)})
      ≤ ENNReal.ofReal δ := by
  classical
  -- the offending outsider of a wrong action
  have hoff : ∀ a : A, Incorrect θ ε (supp a) →
      ∃ z ∉ supp a, ∀ q : ι → ℝ, (∀ y, 0 ≤ q y) → (∀ y ∉ supp a, q y = 0) → ∑ y, q y = 1 →
        ε < θ z - ∑ y, q y * θ y := fun a h =>
    offending_contrast hε (by
      rintro hall
      obtain ⟨z, hz⟩ := h
      obtain ⟨y, hy, hle⟩ := hall z
      linarith [hz y hy])
  set G : ℕ → Ω → ι → ℝ := fun j ω i =>
    if h : Incorrect θ ε (supp (act j ω)) then
      NewDF.contrast (p j ω (Classical.choose (hoff _ h))) (Classical.choose (hoff _ h)) i else 0
    with hGdef
  have hgm : ∀ j i, Measurable[ℱ j 0] fun ω => G j ω i := by
    intro j i
    refine measurable_dep (J := act j) (f := fun a ω =>
      if h : Incorrect θ ε (supp a) then
        NewDF.contrast (p j ω (Classical.choose (hoff a h))) (Classical.choose (hoff a h)) i else 0)
      (hact j) fun a => ?_
    by_cases h : Incorrect θ ε (supp a)
    · simp only [dite_eq_left h]
      unfold NewDF.contrast
      exact measurable_const.sub (hp j _ i)
    · simp only [dite_eq_right h]
      exact measurable_const
  have hgω : ∀ j ω (h : Incorrect θ ε (supp (act j ω))),
      G j ω = NewDF.contrast (p j ω (Classical.choose (hoff _ h))) (Classical.choose (hoff _ h)) := by
    intro j ω h
    funext i
    simp only [hGdef, dite_eq_left h]
  have hpos : ∀ j ω i, G j ω i ≠ 0 → 0 < cnt (I j ω) (N j ω) i := by
    intro j ω i hi
    by_cases h : Incorrect θ ε (supp (act j ω))
    · rw [hgω j ω h] at hi
      exact hcnt j ω _ (Classical.choose_spec (hoff _ h)).1 i hi
    · exfalso
      apply hi
      simp only [hGdef, dite_eq_right h]
  set B : ℕ → Set Ω := fun j => reach j ∩ {ω | Incorrect θ ε (supp (act j ω))} with hBdef
  have hBm : ∀ j, MeasurableSet[ℱ j 0] (B j) := fun j =>
    (hreach j).inter (measurableSet_dep (hact j) fun a => Incorrect θ ε (supp a))
  have hz1 : ∀ j, ∀ ω ∈ B j, ∃ z, G j ω z = 1 ∧ 0 < cnt (I j ω) (N j ω) z := by
    intro j ω hω
    have h : Incorrect θ ε (supp (act j ω)) := hω.2
    have hz := (Classical.choose_spec (hoff _ h)).1
    have h1 : G j ω (Classical.choose (hoff _ h)) = 1 := by
      rw [hgω j ω h]
      exact contrast_self (hmix j ω _ hz) hz
    exact ⟨_, h1, hpos j ω _ (by rw [h1]; exact one_ne_zero)⟩
  have key := c10_safety (μ := μ) ℱ (Y := Y) (m := fun j t ω => θ (I j ω t))
    (a := fun j t ω => wgt (G j ω) (I j ω) (N j ω) t) (c := fun j t ω => c j ω (I j ω t))
    (b := fun j ω => bmax (G j ω) (cnt (I j ω) (N j ω))) (len := N) (W := B) (ε := ε) (δ := δ)
    (T := T) hδ0 hδ1 hT (fun j => (hC j).meas) (fun j => (hC j).mem)
    (fun j t => ((hC j).meas_theta t).mono ((ℱ j).mono (Nat.zero_le t)) le_rfl)
    (fun j t ω => hθ _) (fun j => (hC j).mean) (fun j => (hC j).meas_wgt (hgm j))
    (fun j t => (hC j).meas_idx (f := fun i ω => c j ω i) (hcm j) t) (fun j t ω => hc j ω _)
    (fun j => measurable_bmax (hgm j) fun i => (hC j).meas_cnt i) (fun j => (hC j).len) hBm
    (fun j ω hω => by
      obtain ⟨z, hz1, hzc⟩ := hz1 j ω hω
      exact ⟨bmax_pos (by rw [hz1]; exact one_ne_zero) hzc, fun t _ => abs_wgt_le_bmax _ _ _ t⟩)
    (fun j ω hω => by
      obtain ⟨z, hz1, hzc⟩ := hz1 j ω hω
      rw [sum_wgt_sq]
      exact vproxy_pos (z := z) (by rw [hz1]; exact one_ne_zero) hzc)
    (fun j ω hω => by
      have h : Incorrect θ ε (supp (act j ω)) := hω.2
      obtain ⟨hz, hstrict⟩ := Classical.choose_spec (hoff _ h)
      have hm := hmix j ω _ hz
      have h2 := hstrict _ hm.nonneg hm.supp hm.sum_univ
      rw [sum_wgt_theta _ _ _ _ (hpos j ω), hgω j ω h]
      have e : ∑ i, NewDF.contrast (p j ω (Classical.choose (hoff _ h))) (Classical.choose (hoff _ h)) i
          * θ i = θ (Classical.choose (hoff _ h)) -
            ∑ y, p j ω (Classical.choose (hoff _ h)) y * θ y := by
        simp only [NewDF.contrast, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
          sum_ite_eq', mem_univ, ite_true]
      rw [e]
      exact h2)
  refine le_trans (measure_mono (Set.iUnion_mono fun j => ?_)) key
  rintro ω ⟨hωr, h, hacc⟩
  refine ⟨⟨hωr, h⟩, ?_⟩
  have hz := (Classical.choose_spec (hoff _ h)).1
  have hacc' := hacc _ hz
  show ∑ t ∈ range (N j ω), wgt (G j ω) (I j ω) (N j ω) t * Y j t ω +
      min (RH (∑ t ∈ range (N j ω), wgt (G j ω) (I j ω) (N j ω) t ^ 2) (T j))
        (RE (bmax (G j ω) (cnt (I j ω) (N j ω)))
          (∑ t ∈ range (N j ω), wgt (G j ω) (I j ω) (N j ω) t ^ 2 *
            (Y j t ω - c j ω (I j ω t)) ^ 2) (T j) j) ≤ ε
  rw [← muhat_eq (G j ω) (I j ω) (N j ω) (fun t => Y j t ω) (hpos j ω), sum_wgt_sq, hgω j ω h]
  exact hacc'

/-- **Safety with adaptive coordinate counts and witness selection (`thm:c11-safety`), with the
coverage of each precision call derived from `lem:c11-single-safety`.**

Attempt `j` has a planning history `plan j`, in which the reach event, the frozen action
`act j` and the frozen retained set `Uset j ⊆ S_a` are measurable.  For every coordinate `i` the
fresh call `Estimate(i, r, η_{j,i})` of attempt `j` has stage filtrations `ℱc j i ℓ` whose entry
σ-fields `ℱc j i ℓ 0` contain the planning history (and any observations of preceding calls and
the stage's calibration block), fresh evaluation observations `Yc j i ℓ t ∈ [0,1]` of conditional
mean `θ_i`, calibration means `cal j i ℓ`, and thresholds `T j a V i ℓ ≥ log (2(ℓ+2)/η_ℓ)` for
the confidence levels of `eq:c11-validation-budgets`,
`η_{j,z} = min {α_j/2, 1/(16K)}` for outsiders and `η_{j,y} = min {α_j/(2|U|), 1/(16K)}` on `U`.
The call returns at stage `stop j i`, where `R_stop ≤ r`, with centre
`c_i = stageMean …` and interval `[max 0 (c_i - r), min 1 (c_i + r)]`.  The action is returned iff
`U_z ≤ ε + max_{y ∈ U} L_y` for every outsider `z` (`eq:c11-coordinate-test`).

Conclusion: the ever-error probability is at most `δ`.  The hypotheses `hcovU`, `hcovL` of
`NewC10.c11_safety` are discharged by `NewC10.c11_single_safety` and `NewC10.c11_interval` on the
cells `{act = a, U = V}` of the planning history (no budget is spent on the cells), with the
least offending outsider a measurable function of the action. -/
theorem c11_safety_policy [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {ε δ r : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (plan : ℕ → MeasurableSpace Ω)
    (ℱc : ℕ → ι → ℕ → Filtration ℕ m0) (Yc : ℕ → ι → ℕ → ℕ → Ω → ℝ) (cal : ℕ → ι → ℕ → Ω → ℝ)
    (hplan : ∀ j i ℓ, plan j ≤ ℱc j i ℓ 0)
    (hYm : ∀ j i ℓ t, Measurable[ℱc j i ℓ (t + 1)] (Yc j i ℓ t))
    (hY : ∀ j i ℓ t ω, Yc j i ℓ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ j i ℓ t, μ[Yc j i ℓ t | ℱc j i ℓ t] =ᵐ[μ] fun _ => θ i)
    (hcalm : ∀ j i ℓ, Measurable[ℱc j i ℓ 0] (cal j i ℓ))
    (hcal : ∀ j i ℓ ω, cal j i ℓ ω ∈ Set.Icc (0 : ℝ) 1)
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[plan j] {ω | act j ω = a})
    (Uset : ℕ → Ω → Finset ι) (hUm : ∀ j V, MeasurableSet[plan j] {ω | Uset j ω = V})
    (hUsub : ∀ j ω, Uset j ω ⊆ supp (act j ω))
    (reach : ℕ → Set Ω) (hreach : ∀ j, MeasurableSet[plan j] (reach j))
    (T : ℕ → A → Finset ι → ι → ℕ → ℝ)
    (hTU : ∀ (j : ℕ) (a : A) (V : Finset ι) (z : ι), z ∉ supp a → ∀ ℓ : ℕ,
      Real.log (2 * (ℓ + 2) / (min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / 2)
        (1 / (16 * (Fintype.card ι : ℝ))) / ((ℓ + 1) * (ℓ + 2)))) ≤ T j a V z ℓ)
    (hTL : ∀ (j : ℕ) (a : A) (V : Finset ι) (y : ι), V ⊆ supp a → y ∈ V → ∀ ℓ : ℕ,
      Real.log (2 * (ℓ + 2) / (min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 * (V.card : ℝ)))
        (1 / (16 * (Fintype.card ι : ℝ))) / ((ℓ + 1) * (ℓ + 2)))) ≤ T j a V y ℓ)
    (stop : ℕ → ι → Ω → ℕ)
    (hstop : ∀ j i, ∀ ω ∈ reach j, stageR (Yc j i (stop j i ω)) (cal j i (stop j i ω))
      (T j (act j ω) (Uset j ω) i (stop j i ω)) (stop j i ω) ω ≤ r) :
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        ∀ z, z ∉ supp (act j ω) → ∃ y ∈ Uset j ω,
          min 1 (stageMean (Yc j z (stop j z ω)) (stop j z ω) ω + r) ≤
            ε + max 0 (stageMean (Yc j y (stop j y ω)) (stop j y ω) ω - r)})
      ≤ ENNReal.ofReal δ := by
  classical
  have hK : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hplan0 : ∀ j, plan j ≤ m0 := fun j =>
    (hplan j (Classical.arbitrary ι) 0).trans ((ℱc j (Classical.arbitrary ι) 0).le 0)
  set cen : ℕ → ι → Ω → ℝ := fun j i ω => stageMean (Yc j i (stop j i ω)) (stop j i ω) ω
    with hcen
  set zf : A → ι := fun a =>
    if h : Incorrect θ ε (supp a) then Classical.choose h else Classical.arbitrary ι with hzf
  set W : ℕ → Set Ω := fun j => reach j ∩ {ω | Incorrect θ ε (supp (act j ω))} with hWdef
  have hWp : ∀ j, MeasurableSet[plan j] (W j) := fun j =>
    (hreach j).inter (measurableSet_dep (hact j) fun a => Incorrect θ ε (supp a))
  have hzp : ∀ j z, MeasurableSet[plan j] {ω | zf (act j ω) = z} := fun j z =>
    measurableSet_dep (hact j) fun a => zf a = z
  have hzW : ∀ j, ∀ ω ∈ W j, zf (act j ω) ∉ supp (act j ω) ∧
      ∀ y ∈ supp (act j ω), θ y + ε < θ (zf (act j ω)) := by
    intro j ω hω
    have h : Incorrect θ ε (supp (act j ω)) := hω.2
    have e : zf (act j ω) = Classical.choose h := by simp only [hzf, dite_eq_left h]
    rw [e]
    exact ⟨Incorrect.not_mem hε (Classical.choose_spec h), Classical.choose_spec h⟩
  -- one call, on an event of the planning history
  have single : ∀ (j : ℕ) (i : ι) (η : ℝ), 0 < η → η ≤ 1 → ∀ Tf : ℕ → ℝ,
      (∀ ℓ : ℕ, Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) ≤ Tf ℓ) →
      ∀ Hc : Set Ω, MeasurableSet[plan j] Hc →
      (∀ ω ∈ Hc, stageR (Yc j i (stop j i ω)) (cal j i (stop j i ω)) (Tf (stop j i ω))
        (stop j i ω) ω ≤ r) →
      μ (Hc ∩ {ω | r < |cen j i ω - θ i|}) ≤ ENNReal.ofReal η * μ Hc :=
    fun j i η hη hη1 Tf hTf Hc hHc hst =>
      c11_single_safety (μ := μ) (ℱc j i) hη hη1 hTf (hYm j i) (hY j i) (hθ i) (hmean j i)
        (hcalm j i) (hcal j i) (fun ℓ => hplan j i ℓ _ hHc) hst
  have hα : ∀ j : ℕ, 0 < δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := fun j => by positivity
  have hK16 : 0 < 1 / (16 * (Fintype.card ι : ℝ)) := by positivity
  have hK161 : 1 / (16 * (Fintype.card ι : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have key := c11_safety (μ := μ) (θ := θ) (ε := ε) hδ0 (W := W)
    (zst := fun j ω => zf (act j ω)) (Uset := Uset)
    (U := fun j z ω => min 1 (cen j z ω + r)) (L := fun j y ω => max 0 (cen j y ω - r))
    (fun j => hplan0 j _ (hWp j)) (fun j z => hplan0 j _ (hzp j z))
    (fun j V => hplan0 j _ (hUm j V))
    (fun j ω hω y hy => (hzW j ω hω).2 y (hUsub j ω hy)) ?_ ?_
  · refine le_trans (measure_mono (Set.iUnion_mono fun j => ?_)) key
    rintro ω ⟨hωr, h, hacc⟩
    exact ⟨⟨hωr, h⟩, hacc _ (hzW j ω ⟨hωr, h⟩).1⟩
  · -- the offending outsider's upper endpoint
    intro j z
    have hWz : MeasurableSet[plan j] (W j ∩ {ω | zf (act j ω) = z}) := (hWp j).inter (hzp j z)
    refine measure_inter_le_of_cells (hplan0 j _ hWz)
      (len := fun ω => (act j ω, Uset j ω)) (fun k => ?_) fun k => ?_
    · have e : {ω | (act j ω, Uset j ω) = k} = {ω | act j ω = k.1} ∩ {ω | Uset j ω = k.2} := by
        ext ω
        simp [Prod.ext_iff]
      rw [e]
      exact hplan0 j _ ((hact j k.1).inter (hUm j k.2))
    obtain ⟨a, V⟩ := k
    have hcell : MeasurableSet[plan j] ((W j ∩ {ω | zf (act j ω) = z}) ∩
        {ω | (act j ω, Uset j ω) = (a, V)}) := by
      have e : {ω | (act j ω, Uset j ω) = (a, V)} = {ω | act j ω = a} ∩ {ω | Uset j ω = V} := by
        ext ω
        simp
      rw [e]
      exact hWz.inter ((hact j a).inter (hUm j V))
    by_cases hza : z ∈ supp a
    · -- empty cell
      have hempty : ((W j ∩ {ω | zf (act j ω) = z}) ∩ {ω | (act j ω, Uset j ω) = (a, V)}) ∩
          {ω | min 1 (cen j z ω + r) < θ z} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro ω ⟨⟨⟨hωW, hωz⟩, hωk⟩, -⟩
        have h1 := (hzW j ω hωW).1
        have h2 : zf (act j ω) = z := hωz
        have h3 : act j ω = a := (Prod.ext_iff.mp hωk).1
        rw [h2, h3] at h1
        exact h1 hza
      rw [hempty, measure_empty]
      exact zero_le
    · have hη0 : 0 < min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / 2)
          (1 / (16 * (Fintype.card ι : ℝ))) := lt_min (half_pos (hα j)) hK16
      have h1 := single j z _ hη0 ((min_le_right _ _).trans hK161) (T j a V z) (hTU j a V z hza)
        _ hcell (fun ω hω => by
          have h3 : act j ω = a := (Prod.ext_iff.mp hω.2).1
          have h4 : Uset j ω = V := (Prod.ext_iff.mp hω.2).2
          have := hstop j z ω hω.1.1.1
          rwa [h3, h4] at this)
      refine le_trans (measure_mono ?_) (h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (min_le_left _ _)) le_rfl))
      rintro ω ⟨hωc, hω⟩
      refine ⟨hωc, ?_⟩
      by_contra hcon
      have hω' : min 1 (cen j z ω + r) < θ z := hω
      have hle : |cen j z ω - θ z| ≤ r := not_lt.mp hcon
      have := (c11_interval (c := cen j z ω) (hθ z) hle).1.2
      exact absurd hω' (not_lt.mpr this)
  · -- the retained lower endpoints
    intro j V y hy
    have hWV : MeasurableSet[plan j] (W j ∩ {ω | Uset j ω = V}) := (hWp j).inter (hUm j V)
    refine measure_inter_le_of_cells (hplan0 j _ hWV) (len := act j)
      (fun a => hplan0 j _ (hact j a)) fun a => ?_
    have hcell : MeasurableSet[plan j] ((W j ∩ {ω | Uset j ω = V}) ∩ {ω | act j ω = a}) :=
      hWV.inter (hact j a)
    by_cases hVa : V ⊆ supp a
    · have hV0 : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr ⟨y, hy⟩
      have hη0 : 0 < min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 * (V.card : ℝ)))
          (1 / (16 * (Fintype.card ι : ℝ))) := lt_min (div_pos (hα j) (by positivity)) hK16
      have h1 := single j y _ hη0 ((min_le_right _ _).trans hK161) (T j a V y)
        (hTL j a V y hVa hy) _ hcell (fun ω hω => by
          have h3 : act j ω = a := hω.2
          have h4 : Uset j ω = V := hω.1.2
          have := hstop j y ω hω.1.1.1
          rwa [h3, h4] at this)
      refine le_trans (measure_mono ?_) (h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (min_le_left _ _)) le_rfl))
      rintro ω ⟨hωc, hω⟩
      refine ⟨hωc, ?_⟩
      by_contra hcon
      have hω' : θ y < max 0 (cen j y ω - r) := hω
      have hle : |cen j y ω - θ y| ≤ r := not_lt.mp hcon
      have := (c11_interval (c := cen j y ω) (hθ y) hle).1.1
      exact absurd hω' (not_lt.mpr this)
    · have hempty : ((W j ∩ {ω | Uset j ω = V}) ∩ {ω | act j ω = a}) ∩
          {ω | θ y < max 0 (cen j y ω - r)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro ω ⟨⟨⟨-, hωV⟩, hωa⟩, -⟩
        have h3 : act j ω = a := hωa
        have h4 : Uset j ω = V := hωV
        have := hUsub j ω
        rw [h3, h4] at this
        exact hVa this
      rw [hempty, measure_empty]
      exact zero_le

/-- **`thm:c11-safety`, validation-selected mixtures.**  Same policy as `c11_safety_policy`, but
the action is returned iff, for every outsider `z`, some mixture `q` on the frozen set `U`
(chosen after all validation data are observed, possibly depending on `z` and on the data)
has `U_z - ∑_{y ∈ U} q_y L_y ≤ ε`.  The ever-error probability is still at most `δ`
(`NewC10.mixture_test_le` reduces the mixture test to the witness test). -/
theorem c11_safety_policy_mixture [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) {ε δ r : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (plan : ℕ → MeasurableSpace Ω)
    (ℱc : ℕ → ι → ℕ → Filtration ℕ m0) (Yc : ℕ → ι → ℕ → ℕ → Ω → ℝ) (cal : ℕ → ι → ℕ → Ω → ℝ)
    (hplan : ∀ j i ℓ, plan j ≤ ℱc j i ℓ 0)
    (hYm : ∀ j i ℓ t, Measurable[ℱc j i ℓ (t + 1)] (Yc j i ℓ t))
    (hY : ∀ j i ℓ t ω, Yc j i ℓ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ j i ℓ t, μ[Yc j i ℓ t | ℱc j i ℓ t] =ᵐ[μ] fun _ => θ i)
    (hcalm : ∀ j i ℓ, Measurable[ℱc j i ℓ 0] (cal j i ℓ))
    (hcal : ∀ j i ℓ ω, cal j i ℓ ω ∈ Set.Icc (0 : ℝ) 1)
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[plan j] {ω | act j ω = a})
    (Uset : ℕ → Ω → Finset ι) (hUm : ∀ j V, MeasurableSet[plan j] {ω | Uset j ω = V})
    (hUsub : ∀ j ω, Uset j ω ⊆ supp (act j ω))
    (reach : ℕ → Set Ω) (hreach : ∀ j, MeasurableSet[plan j] (reach j))
    (T : ℕ → A → Finset ι → ι → ℕ → ℝ)
    (hTU : ∀ (j : ℕ) (a : A) (V : Finset ι) (z : ι), z ∉ supp a → ∀ ℓ : ℕ,
      Real.log (2 * (ℓ + 2) / (min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / 2)
        (1 / (16 * (Fintype.card ι : ℝ))) / ((ℓ + 1) * (ℓ + 2)))) ≤ T j a V z ℓ)
    (hTL : ∀ (j : ℕ) (a : A) (V : Finset ι) (y : ι), V ⊆ supp a → y ∈ V → ∀ ℓ : ℕ,
      Real.log (2 * (ℓ + 2) / (min (δ / (((j : ℝ) + 1) * ((j : ℝ) + 2)) / (2 * (V.card : ℝ)))
        (1 / (16 * (Fintype.card ι : ℝ))) / ((ℓ + 1) * (ℓ + 2)))) ≤ T j a V y ℓ)
    (stop : ℕ → ι → Ω → ℕ)
    (hstop : ∀ j i, ∀ ω ∈ reach j, stageR (Yc j i (stop j i ω)) (cal j i (stop j i ω))
      (T j (act j ω) (Uset j ω) i (stop j i ω)) (stop j i ω) ω ≤ r) :
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        ∀ z, z ∉ supp (act j ω) → ∃ q : ι → ℝ, (∀ y ∈ Uset j ω, 0 ≤ q y) ∧
          ∑ y ∈ Uset j ω, q y = 1 ∧
          min 1 (stageMean (Yc j z (stop j z ω)) (stop j z ω) ω + r) -
            ∑ y ∈ Uset j ω, q y *
              max 0 (stageMean (Yc j y (stop j y ω)) (stop j y ω) ω - r) ≤ ε})
      ≤ ENNReal.ofReal δ := by
  refine le_trans (measure_mono (Set.iUnion_mono fun j => ?_))
    (c11_safety_policy (μ := μ) supp hθ hε hδ0 plan ℱc Yc cal hplan hYm hY hmean hcalm hcal act
      hact Uset hUm hUsub reach hreach T hTU hTL stop hstop)
  rintro ω ⟨hωr, h, hacc⟩
  refine ⟨hωr, h, fun z hz => ?_⟩
  obtain ⟨q, hq0, hq1, hq⟩ := hacc z hz
  exact mixture_test_le (Lw := fun y => max 0 (stageMean (Yc j y (stop j y ω)) (stop j y ω) ω - r))
    hq0 hq1 hq

end Policy

/-! ## `thm:c10-completion` -/

section Completion

open JointRootCert.NewDF

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Both conditions of `eq:c10-j0` (and of `eq:c11-single-threshold`) persist after `j_0`:
doubling dominates the increment `3 log 2`. -/
lemma c10_j0_persist {D A0 L : ℝ} (hD : 0 ≤ D) (hA0 : 0 ≤ A0) {j0 : ℕ} (h1 : 1 ≤ j0)
    (h : D * max (A0 + 3 * j0 * Real.log 2) L ≤ 2 ^ j0) :
    ∀ j, j0 ≤ j → D * max (A0 + 3 * j * Real.log 2) L ≤ 2 ^ j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1.trans hj
    have hstep : max (A0 + 3 * ((j + 1 : ℕ) : ℝ) * Real.log 2) L
        ≤ 2 * max (A0 + 3 * j * Real.log 2) L := by
      refine max_le ?_ ?_
      · have := le_max_left (A0 + 3 * j * Real.log 2) L
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hj1 hlog2.le]
      · have h2 := le_max_right (A0 + 3 * j * Real.log 2) L
        have h3 := le_max_left (A0 + 3 * j * Real.log 2) L
        nlinarith [mul_le_mul_of_nonneg_right hj1 hlog2.le]
    calc D * max (A0 + 3 * ((j + 1 : ℕ) : ℝ) * Real.log 2) L
        ≤ D * (2 * max (A0 + 3 * j * Real.log 2) L) := mul_le_mul_of_nonneg_left hstep hD
      _ = 2 * (D * max (A0 + 3 * j * Real.log 2) L) := by ring
      _ ≤ 2 * 2 ^ j := by linarith
      _ = 2 ^ (j + 1) := by rw [pow_succ]; ring

/-- Absorbing the constant factor of a failure bound: `C e^{-x/D} ≤ e^{-x/(2D)}` once
`x ≥ 2 D log C`. -/
lemma absorb_factor {Cf D x : ℝ} (hC : 0 < Cf) (hD : 0 < D) (h : D * (2 * Real.log Cf) ≤ x) :
    Cf * Real.exp (-(x / D)) ≤ Real.exp (-(1 / (2 * D) * x)) := by
  have h4 : Real.log Cf ≤ x / (2 * D) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc Cf * Real.exp (-(x / D)) = Real.exp (Real.log Cf) * Real.exp (-(x / D)) := by
        rw [Real.exp_log hC]
    _ = Real.exp (Real.log Cf - x / D) := by
        rw [← Real.exp_add]
        congr 1
    _ ≤ Real.exp (-(1 / (2 * D) * x)) := by
        refine Real.exp_le_exp.mpr ?_
        have e3 : x / D = 2 * (x / (2 * D)) := by field_simp
        have e4 : 1 / (2 * D) * x = x / (2 * D) := by ring
        rw [e3, e4]
        linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **From stage/epoch failure bounds to reach bounds** (proofs of `thm:c10-completion` and
`thm:c11-single-cost`): if `T_j ≤ A_0 + 3 j log 2`, a failure bound `C e^{-2^j/D}` holds whenever
`2^j ≥ D T_j`, and `j_0 ≥ 1` satisfies `2^{j_0} ≥ D max {A_0 + 3 j_0 log 2, 2 log C}`, then
`P(reach j+1) ≤ e^{-γ 2^j}` for all `j ≥ j_0`, `γ = 1/(2D)`. -/
theorem reach_of_fail {reach : ℕ → Set Ω} {Cf D A0 : ℝ} (hCf : 0 < Cf) (hD : 0 < D)
    (hA0 : 0 ≤ A0) {T : ℕ → ℝ} (hTlin : ∀ j : ℕ, T j ≤ A0 + 3 * j * Real.log 2)
    (hfail : ∀ j : ℕ, D * T j ≤ 2 ^ j →
      μ (reach (j + 1)) ≤ ENNReal.ofReal (Cf * Real.exp (-((2 : ℝ) ^ j / D))))
    {j0 : ℕ} (hj0 : 1 ≤ j0)
    (hj0' : D * max (A0 + 3 * j0 * Real.log 2) (2 * Real.log Cf) ≤ 2 ^ j0) :
    ∀ j, j0 ≤ j → μ (reach (j + 1)) ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) := by
  intro j hj
  have hper := c10_j0_persist hD.le hA0 hj0 hj0' j hj
  have h1 : D * (A0 + 3 * j * Real.log 2) ≤ 2 ^ j :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le).trans hper
  have h2 : D * (2 * Real.log Cf) ≤ 2 ^ j :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le).trans hper
  exact (hfail j ((mul_le_mul_of_nonneg_left (hTlin j) hD.le).trans h1)).trans
    (ENNReal.ofReal_le_ofReal (absorb_factor hCf hD h2))

/-- **`thm:c10-completion` from an epoch-failure bound.**  The combined policy with frozen pilot
centres `c j`, combined test `Accept10`, budgets `eq:c10-budget`, and per-epoch cost at most
`2·2^j + 2K`.  If for some scale `D > 0` the epoch-failure bound `eq:c10-failure`,
`P(epoch j fails | reached) ≤ 4K e^{-n_j/D}` whenever `n_j ≥ D T_j`, holds, then with
`γ = 1/(2D)`, `A_0 = log (4/δ) + 1` and any `j_0 ≥ 1` satisfying `eq:c10-j0`:
(1) the policy is `δ`-safe (`c10_safety_policy`); (2) it returns almost surely;
(3) `eq:c10-epochs`; (4) `eq:c10-total`; (5) `eq:c10-tail`.  The threshold persists after `j_0`
(`c10_j0_persist`), `T_j ≤ A_0 + 3 j log 2` is `NewC10.c10_T_linear`, and the three displays
follow from the dyadic sums through `NewDF.c9_cost_of_reach`. -/
theorem c10_completion_of_fail [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
    (act : ℕ → Ω → A) (hact : ∀ j a, MeasurableSet[ℱ j 0] {ω | act j ω = a})
    (p : ℕ → Ω → ι → ι → ℝ) (hp : ∀ j z y, Measurable[ℱ j 0] fun ω => p j ω z y)
    (hmix : ∀ j ω z, z ∉ supp (act j ω) → IsMix (supp (act j ω)) (p j ω z))
    (hcnt : ∀ j ω z, z ∉ supp (act j ω) → ∀ i, NewDF.contrast (p j ω z) z i ≠ 0 →
      0 < cnt (I j ω) (N j ω) i)
    (c : ℕ → Ω → ι → ℝ) (hcm : ∀ j i, Measurable[ℱ j 0] fun ω => c j ω i)
    (hc : ∀ j ω i, c j ω i ∈ Set.Icc (0 : ℝ) 1)
    (reach : ℕ → Set Ω) (hreach : ∀ j, MeasurableSet[ℱ j 0] (reach j))
    (T : ℕ → ℝ)
    (hT1 : ∀ j : ℕ, Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) ≤ T j)
    (hT2 : ∀ j : ℕ, T j ≤ Real.log ((j + 2) / (δ / ((j + 1) * (j + 2)))) + 1)
    (hfail : ∀ j, reach (j + 1) ⊆ reach j ∩
      {ω | ¬ Accept10 supp ε (T j) j (act j ω) (p j ω) (c j ω) (I j ω) (N j ω) (fun t => Y j t ω)})
    {K D : ℝ} (hK : 1 ≤ K) (hD : 0 < D)
    (hepoch : ∀ j : ℕ, D * T j ≤ 2 ^ j →
      μ (reach j ∩ {ω | ¬ Accept10 supp ε (T j) j (act j ω) (p j ω) (c j ω) (I j ω) (N j ω)
          (fun t => Y j t ω)}) ≤
        ENNReal.ofReal (4 * K * Real.exp (-((2 : ℝ) ^ j / D))) * μ (reach j))
    (cost : ℕ → Ω → ℝ) (hcost : ∀ j ω, cost j ω ≤ 2 * 2 ^ j + 2 * K)
    {Ninit : ℝ} (hNinit : 0 ≤ Ninit) {j0 : ℕ} (hj0 : 1 ≤ j0)
    (hj0' : D * max (Real.log (4 / δ) + 1 + 3 * j0 * Real.log 2) (2 * Real.log (4 * K))
      ≤ 2 ^ j0) :
    μ (⋃ j, reach j ∩ {ω | Incorrect θ ε (supp (act j ω)) ∧
        Accept10 supp ε (T j) j (act j ω) (p j ω) (c j ω) (I j ω) (N j ω) (fun t => Y j t ω)})
      ≤ ENNReal.ofReal δ ∧
    μ (⋂ j, reach j) = 0 ∧
    ∫⁻ ω, ∑' j, (reach j).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      ≤ ENNReal.ofReal (j0 + 1 + 2 * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))
          / (1 / (2 * D) * 2 ^ j0)) ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal (cost j ω)) ω) ∂μ
      ≤ ENNReal.ofReal (Ninit + 4 * 2 ^ j0 + 2 * K * (j0 + 1)
          + (8 / (1 / (2 * D)) + 4 * K / (1 / (2 * D) * 2 ^ j0))
            * Real.exp (-(1 / (2 * D) * 2 ^ j0 / 2))) ∧
    ∀ j, j0 ≤ j →
      μ {ω | ENNReal.ofReal (Ninit + 4 * 2 ^ j + 2 * K * (j + 1))
          < ENNReal.ofReal Ninit + ∑' i, (reach i).indicator
              (fun ω => ENNReal.ofReal (cost i ω)) ω}
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) := by
  have hsafe := c10_safety_policy (μ := μ) supp hθ hε hδ0 hδ1 ℱ Y I N hC act hact p hp hmix hcnt
    c hcm hc reach hreach T hT1
  have hA0 : 0 ≤ Real.log (4 / δ) + 1 := by
    have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    linarith
  have hq := reach_of_fail (μ := μ) (reach := reach) (Cf := 4 * K) (by linarith) hD hA0
    (fun j => c10_T_linear hδ0 j (hT2 j))
    (fun j hj => (measure_mono (hfail j)).trans ((hepoch j hj).trans
      (by
        calc ENNReal.ofReal (4 * K * Real.exp (-((2 : ℝ) ^ j / D))) * μ (reach j)
            ≤ ENNReal.ofReal (4 * K * Real.exp (-((2 : ℝ) ^ j / D))) * 1 :=
              mul_le_mul' le_rfl prob_le_one
          _ = _ := mul_one _))) hj0 hj0'
  have hrm : ∀ j, MeasurableSet[m0] (reach j) := fun j => (ℱ j).le 0 _ (hreach j)
  have hanti : ∀ j, reach (j + 1) ⊆ reach j := fun j ω hω => (hfail j hω).1
  have hτ : ∀ ω, ENNReal.ofReal Ninit + ∑' j, (reach j).indicator
        (fun ω => ENNReal.ofReal (cost j ω)) ω
      ≤ ENNReal.ofReal Ninit +
        ∑' j, (reach j).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ j + 2 * K)) ω := by
    intro ω
    refine add_le_add le_rfl (tsum_le_tsum fun j => ?_)
    by_cases hω : ω ∈ reach j
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact ENNReal.ofReal_le_ofReal (hcost j ω)
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  obtain ⟨hret, hH, hcostb, htail⟩ :=
    c9_cost_of_reach (μ := μ) hrm hanti (γ := 1 / (2 * D)) (by positivity) (by linarith : 0 ≤ K)
      hNinit hq hτ
  exact ⟨hsafe, hret, hH, hcostb, htail⟩

omit [Fintype ι] in
lemma ybar_mem (I : ℕ → ι) (N : ℕ) {y : ℕ → ℝ} (hy : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ybar I N y i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ybar
  have h0 : 0 ≤ ∑ t ∈ (range N).filter (fun t => I t = i), y t :=
    sum_nonneg fun t _ => (hy t).1
  have h1 : ∑ t ∈ (range N).filter (fun t => I t = i), y t ≤ (cnt I N i : ℝ) := by
    calc ∑ t ∈ (range N).filter (fun t => I t = i), y t
        ≤ ∑ _t ∈ (range N).filter (fun t => I t = i), (1 : ℝ) := sum_le_sum fun t _ => (hy t).2
      _ = (cnt I N i : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]; rfl
  exact ⟨div_nonneg h0 (Nat.cast_nonneg _), div_le_one_of_le₀ h1 (Nat.cast_nonneg _)⟩

/-- **Variance-sensitive completion with a Hoeffding fallback (`thm:c10-completion`), Hoeffding
branch `D = D_H = 32K/ε²`.**

The complete policy of `NewDF.c9_completion` (fresh pilot block sampling every terminal at least
`n_j/K` times, pilot means `c_j`, frozen candidate passing the gate with rounded validation
counts and score cap `2K/ε²`, per-epoch cost `≤ 2·2^j + 2K`), with the final test replaced by the
combined test `eq:c10-test` (`Accept10`, centred at the pilot means) and the budgets
`eq:c10-budget`.  With `D = 32K/ε²`, `γ = 1/(2D)`, `A_0 = log (4/δ) + 1` and any `j_0 ≥ 1`
satisfying `eq:c10-j0` for this `D`: safety, almost-sure return, `eq:c10-epochs`, `eq:c10-total`
and `eq:c10-tail`.

The epoch-failure bound `4K e^{-n_j/D_H}` is `NewDF.c9_epoch_fail` (`3K e^{-n_j/D_H}` for the
Hoeffding test) together with `accept10_of_accept`: Hoeffding acceptance implies combined
acceptance.  Since `D = min {D_H, D_E} ≤ D_H`, this is the statement of the theorem for the
proof scale `D_H`; the scale `D_E` is `c10_completion` below. -/
theorem c10_completion_hoeffding [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (Pf : ℕ → Filtration ℕ m0) (Yp : ℕ → ℕ → Ω → ℝ) (Ip : ℕ → Ω → ℕ → ι) (Np : ℕ → Ω → ℕ)
    (hCp : ∀ j, Contract μ (Pf j) (Yp j) θ (Ip j) (Np j))
    (hNp : ∀ j ω i, (2 : ℝ) ^ j / (Fintype.card ι : ℝ) ≤ (cnt (Ip j ω) (Np j ω) i : ℝ))
    (ℱ : ℕ → Filtration ℕ m0) (Y : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℕ → ι) (N : ℕ → Ω → ℕ)
    (hC : ∀ j, Contract μ (ℱ j) (Y j) θ (I j) (N j))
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
    (hDdef : D = 32 * (Fintype.card ι : ℝ) / ε ^ 2)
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
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) := by
  have hK1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : 0 < D := by rw [hDdef]; positivity
  have hT0 : ∀ j : ℕ, 0 ≤ T j := by
    intro j
    refine le_trans (Real.log_nonneg ?_) (hT1 j)
    rw [le_div_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) * (j + 2) := by nlinarith
    have h2 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
    exact hδ1.trans (one_le_mul_of_one_le_of_one_le h2 h1)
  refine c10_completion_of_fail (μ := μ) supp hθ hε.le hδ0 hδ1 ℱ Y I N hC act hact p hp hmix
    (fun j ω z hz i hi => by
      obtain ⟨h1, h2⟩ := hw j ω z hz i hi
      have : (0 : ℝ) < (cnt (I j ω) (N j ω) i : ℝ) :=
        lt_of_lt_of_le (mul_pos (by positivity) h1) h2
      exact_mod_cast this)
    (fun j ω => ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) hpil
    (fun j ω i => ybar_mem _ _ (fun t => (hCp j).mem t ω) i) reach hreachv T hT1 hT2 hfail hK1 hD
    (fun j hj => ?_) (fun j ω => (Np j ω : ℝ) + (N j ω : ℝ)) hcost hNinit hj0 hj0'
  have hep := c9_epoch_fail (μ := μ) supp hθ hε (n := 2 ^ j) (by positivity) (hT0 j)
    (by rw [← hDdef]; exact hj) (hCp j) (hNp j) (hC j) (hpil j)
    (hact j) (hp j) (hmix j) (hgate j) (hw j) (hscore j) (hreachp j) (hreachv j)
  refine le_trans (measure_mono ?_) (hep.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
  · rintro ω ⟨hωr, hna⟩
    exact ⟨hωr, fun hacc => hna (accept10_of_accept hacc)⟩
  · have e1 : (2 : ℝ) ^ j * ε ^ 2 / (32 * (Fintype.card ι : ℝ)) = 2 ^ j / D := by
      rw [hDdef]
      field_simp
    rw [e1]
    have := Real.exp_pos (-((2 : ℝ) ^ j / D))
    nlinarith

end Completion

/-! ## `thm:c10-completion`: the variance-sensitive branch `D_E` -/

section EpochE

open JointRootCert.NewDF

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With `n ≥ D_E u`, `D_E = K (800 s_*/ε² + 32/ε)`: `ε² n ≥ 800 K s_* u + 32 K u ε`. -/
lemma DE_expand {s ε K n u : ℝ} (hε : 0 < ε) (hnu : K * (800 * s / ε ^ 2 + 32 / ε) * u ≤ n) :
    800 * K * s * u + 32 * K * u * ε ≤ ε ^ 2 * n := by
  have h := mul_le_mul_of_nonneg_left hnu (sq_nonneg ε)
  have e : ε ^ 2 * (K * (800 * s / ε ^ 2 + 32 / ε) * u) = 800 * K * s * u + 32 * K * u * ε := by
    field_simp
  linarith

/-- The pilot Bernstein radius is at most `ε/8` at `u = n/D_E`
(proof of `thm:c10-completion`): `√(2 K s_* u/n) + K u/(3n) ≤ ε/8`. -/
lemma pilot_thr_le {s ε K n u : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hK : 0 < K) (hn : 0 < n)
    (hu : 0 ≤ u) (hnu : K * (800 * s / ε ^ 2 + 32 / ε) * u ≤ n) :
    Real.sqrt (2 * (s * (K / n)) * u) + K / n * u / 3 ≤ ε / 8 := by
  have h1 := DE_expand hε hnu
  have hn1 : 0 ≤ K * s * u := by positivity
  have hn2 : 0 ≤ K * u * ε := by positivity
  have h2 : 32 * K * u ≤ ε * n := by
    have : ε * (32 * K * u) ≤ ε * (ε * n) := by nlinarith
    exact le_of_mul_le_mul_left this hε
  have hA : Real.sqrt (2 * (s * (K / n)) * u) ≤ ε / 16 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [show 2 * (s * (K / n)) * u = 2 * s * K * u / n by ring, div_le_iff₀ hn]
    nlinarith
  have hB : K / n * u / 3 ≤ ε / 16 := by
    rw [show K / n * u / 3 = K * u / 3 / n by ring, div_le_iff₀ hn]
    nlinarith
  linarith

/-- The right side of `eq:c10-power-error` is at most `m_z/2` under the two design caps
`v ≤ (2K/ε²) m_z²/n`, `b ≤ (K/ε) m_z/n` (`eq:c10-rounded` with `𝓡 ≤ 2K/ε²`, `𝓛 ≤ K/ε`) once
`n ≥ D_E u`: `400 (s_* + ε²/64) 𝓡 ≤ D_E` and `28 𝓛 ≤ D_E`. -/
lemma power_rhs_le {s ε K n u v b mz : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 < K)
    (hn : 0 < n) (hu : 0 ≤ u) (hm : 0 ≤ mz) (hnu : K * (800 * s / ε ^ 2 + 32 / ε) * u ≤ n)
    (hv : v ≤ 2 * K / ε ^ 2 * mz ^ 2 / n) (hb : b ≤ K / ε * mz / n) :
    5 * Real.sqrt ((s + ε ^ 2 / 64) * v * u) + 7 * b * u ≤ mz / 2 := by
  have h1 := DE_expand hε hnu
  have hn1 : 0 ≤ K * s * u := by positivity
  have hn2 : 0 ≤ K * u * ε := by positivity
  have h2 : 32 * K * u ≤ ε * n := by
    have : ε * (32 * K * u) ≤ ε * (ε * n) := by nlinarith
    exact le_of_mul_le_mul_left this hε
  have hX : (s + ε ^ 2 / 64) * v * u ≤ mz ^ 2 / 400 := by
    have hx1 : (s + ε ^ 2 / 64) * v * u ≤ (s + ε ^ 2 / 64) * (2 * K / ε ^ 2 * mz ^ 2 / n) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hu
    have e : (s + ε ^ 2 / 64) * (2 * K / ε ^ 2 * mz ^ 2 / n) * u =
        mz ^ 2 / 400 * ((800 * K * s * u + 25 / 2 * K * u * ε ^ 2) / (ε ^ 2 * n)) := by
      field_simp
      ring
    have hfrac : (800 * K * s * u + 25 / 2 * K * u * ε ^ 2) / (ε ^ 2 * n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg hn2 (sub_nonneg.mpr hε1)]
    calc (s + ε ^ 2 / 64) * v * u ≤ _ := hx1
      _ = mz ^ 2 / 400 * ((800 * K * s * u + 25 / 2 * K * u * ε ^ 2) / (ε ^ 2 * n)) := e
      _ ≤ mz ^ 2 / 400 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = mz ^ 2 / 400 := mul_one _
  have hA : Real.sqrt ((s + ε ^ 2 / 64) * v * u) ≤ mz / 20 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc (s + ε ^ 2 / 64) * v * u ≤ mz ^ 2 / 400 := hX
      _ = (mz / 20) ^ 2 := by ring
  have hB : 7 * b * u ≤ mz / 4 := by
    have hb1 : 7 * b * u ≤ 7 * (K / ε * mz / n) * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu
    have e : 7 * (K / ε * mz / n) * u = mz / 4 * (28 * K * u / (ε * n)) := by
      field_simp
      ring
    have hfrac : 28 * K * u / (ε * n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg hK.le hu]
    calc 7 * b * u ≤ _ := hb1
      _ = mz / 4 * (28 * K * u / (ε * n)) := e
      _ ≤ mz / 4 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = mz / 4 := mul_one _
  linarith

omit [DecidableEq ι] in
/-- `b ≤ 𝓛 m/n` (`eq:c10-rounded`): with counts `≥ n w` on the used coordinates and range score
`|g_i| / (w_i m) ≤ cap`. -/
lemma bmax_le_cap [Nonempty ι] {g w : ι → ℝ} {cntv : ι → ℕ} {n mz cap : ℝ} (hn : 0 < n)
    (hm : 0 < mz) (hcap : 0 ≤ cap)
    (hw : ∀ i, g i ≠ 0 → 0 < w i ∧ n * w i ≤ (cntv i : ℝ))
    (hr : ∀ i, g i ≠ 0 → |g i| / (w i * mz) ≤ cap) : bmax g cntv ≤ cap * mz / n := by
  unfold bmax
  refine sup'_le _ _ fun i _ => ?_
  by_cases hg : g i = 0
  · rw [hg, abs_zero, zero_div]
    positivity
  · obtain ⟨hwi, hci⟩ := hw i hg
    calc |g i| / (cntv i : ℝ) ≤ |g i| / (n * w i) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hn hwi) hci
      _ = |g i| / (w i * mz) * mz / n := by
          field_simp
      _ ≤ cap * mz / n := by
          have := hr i hg
          gcongr

omit [Fintype ι] in
lemma abs_contrast_le_one {S : Finset ι} {p : ι → ℝ} (hp : IsMix S p) {z : ι} (hz : z ∉ S)
    (i : ι) : |NewDF.contrast p z i| ≤ 1 := by
  unfold NewDF.contrast
  by_cases hi : i = z
  · rw [hi, hp.supp z hz]
    simp
  · have hp1 : p i ≤ 1 := by
      by_cases hiS : i ∈ S
      · rw [← hp.sum]
        exact single_le_sum (f := p) (fun x _ => hp.nonneg x) hiS
      · rw [hp.supp i hiS]
        norm_num
    simp only [hi, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (hp.nonneg i)]
    exact hp1

/-- `∑_t |a_t| = ∑_i |g_i|` for the raw coefficients (`= 2` for a contrast). -/
lemma sum_abs_wgt (g : ι → ℝ) (I : ℕ → ι) (N : ℕ) (hpos : ∀ i, g i ≠ 0 → 0 < cnt I N i) :
    ∑ t ∈ range N, |wgt g I N t| = ∑ i, |g i| := by
  have h := sum_wgt_theta (fun i => |g i|) I N (fun _ => 1)
    (fun i hi => hpos i (abs_ne_zero.mp hi))
  simp only [mul_one] at h
  rw [← h]
  refine sum_congr rfl fun t _ => ?_
  unfold wgt
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (cnt I N (I t)) : (0 : ℝ) ≤ _)]

omit [Fintype ι] in
lemma abs_wgt_single_le (i : ι) (I : ℕ → ι) (N : ℕ) (t : ℕ) :
    |wgt (fun x => if x = i then (1 : ℝ) else 0) I N t| ≤ 1 / (cnt I N i : ℝ) := by
  unfold wgt
  by_cases h : I t = i
  · simp [h]
  · simp only [h, ↓reduceIte, zero_div, abs_zero]
    positivity

/-- **The variance-sensitive epoch-failure bound `4K e^{-n_j/D_E}`** (proof of
`thm:c10-completion`).  One epoch with a pilot block (`Pf`) sampling every terminal at least
`n/K` times and a validation block (`ℱ`), both under the variance contract
`eq:c10-variance-contract` with bound `s_*`; the frozen candidate passes the gate, has counts
`≥ n w` on its used coordinates, at most `2^j` on each outsider, score `𝓡 ≤ 2K/ε²` and range
score `𝓛 ≤ K/ε` (`eq:c10-design-geometry`).  If `n ≥ D_E T` with
`D_E = K (800 s_*/ε² + 32/ε)` and `T ≥ 1`, then on every event `R` in the history of both
blocks, `P(R ∩ {the combined test fails}) ≤ 4K e^{-n/D_E} P(R)`.

Pilot: `c10_bernstein_block_each` in both directions for each coordinate (`2K e^{-u}`,
`pilot_thr_le`); validation: `c10_power` for each outsider on the good-pilot event (`2K e^{-u}`),
then `power_rhs_le` and `NewDF.c9_margin_true`. -/
theorem c10_epoch_fail_E [IsFiniteMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε s n T : ℝ} {j : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) (hn : 0 < n) (hT : 1 ≤ T)
    (hnT : (Fintype.card ι : ℝ) * (800 * s / ε ^ 2 + 32 / ε) * T ≤ n)
    {Pf : Filtration ℕ m0} {Yp : ℕ → Ω → ℝ} {Ip : Ω → ℕ → ι} {Np : Ω → ℕ}
    (hCp : Contract μ Pf Yp θ Ip Np)
    (hvarp : ∀ t, μ[fun ω => (Yp t ω - θ (Ip ω t)) ^ 2 | Pf t] ≤ᵐ[μ] fun _ => s)
    (hNp : ∀ ω i, n / (Fintype.card ι : ℝ) ≤ (cnt (Ip ω) (Np ω) i : ℝ))
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {I : Ω → ℕ → ι} {N : Ω → ℕ}
    (hC : Contract μ ℱ Y θ I N)
    (hvar : ∀ t, μ[fun ω => (Y t ω - θ (I ω t)) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    (hpil : ∀ i, Measurable[ℱ 0] fun ω => ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
    {act : Ω → A} (hact : ∀ a, MeasurableSet[ℱ 0] {ω | act ω = a})
    {p : Ω → ι → ι → ℝ} (hp : ∀ z y, Measurable[ℱ 0] fun ω => p ω z y)
    (hmix : ∀ ω z, z ∉ supp (act ω) → IsMix (supp (act ω)) (p ω z))
    {w : Ω → ι → ℝ}
    (hgate : ∀ ω z, z ∉ supp (act ω) → ε / 2 ≤ ε - ∑ i, NewDF.contrast (p ω z) z i
      * ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
    (hw : ∀ ω z, z ∉ supp (act ω) → ∀ i, NewDF.contrast (p ω z) z i ≠ 0 →
      0 < w ω i ∧ n * w ω i ≤ (cnt (I ω) (N ω) i : ℝ))
    (hscore : ∀ ω z, z ∉ supp (act ω) → cscore (NewDF.contrast (p ω z) z) (w ω)
      (ε - ∑ i, NewDF.contrast (p ω z) z i * ybar (Ip ω) (Np ω) (fun t => Yp t ω) i)
        ≤ 2 * (Fintype.card ι : ℝ) / ε ^ 2)
    (hrange : ∀ ω z, z ∉ supp (act ω) → ∀ i, NewDF.contrast (p ω z) z i ≠ 0 →
      |NewDF.contrast (p ω z) z i| / (w ω i *
        (ε - ∑ x, NewDF.contrast (p ω z) z x * ybar (Ip ω) (Np ω) (fun t => Yp t ω) x))
        ≤ (Fintype.card ι : ℝ) / ε)
    (hNz : ∀ ω z, z ∉ supp (act ω) → (cnt (I ω) (N ω) z : ℝ) ≤ 2 ^ j)
    {R : Set Ω} (hRp : MeasurableSet[Pf 0] R) (hRv : MeasurableSet[ℱ 0] R) :
    μ (R ∩ {ω | ¬ Accept10 supp ε T j (act ω) (p ω)
        (ybar (Ip ω) (Np ω) (fun t => Yp t ω)) (I ω) (N ω) (fun t => Y t ω)})
      ≤ ENNReal.ofReal (4 * (Fintype.card ι : ℝ) * Real.exp (-(n /
          ((Fintype.card ι : ℝ) * (800 * s / ε ^ 2 + 32 / ε))))) * μ R := by
  classical
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hnT hNp hscore hrange ⊢
  have hK : 0 < K := by rw [hKdef]; exact_mod_cast Fintype.card_pos
  have hDE : 0 < K * (800 * s / ε ^ 2 + 32 / ε) := by positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = n / (K * (800 * s / ε ^ 2 + 32 / ε)) := ⟨_, rfl⟩
  have hTu : T ≤ u := by rw [hudef, le_div_iff₀ hDE]; linarith
  have hu : 0 < u := by linarith
  have hnu : K * (800 * s / ε ^ 2 + 32 / ε) * u ≤ n := by
    rw [hudef, mul_div_cancel₀ _ hDE.ne']
  rw [← hudef]
  obtain ⟨c, hcdef⟩ : ∃ c : Ω → ι → ℝ,
      c = fun ω i => ybar (Ip ω) (Np ω) (fun t => Yp t ω) i := ⟨_, rfl⟩
  have hcm : ∀ i, Measurable[ℱ 0] fun ω => c ω i := fun i => by rw [hcdef]; exact hpil i
  have hc01 : ∀ ω i, c ω i ∈ Set.Icc (0 : ℝ) 1 := fun ω i => by
    rw [hcdef]
    exact ybar_mem _ _ (fun t => hCp.mem t ω) i
  have hceq : ∀ ω, ybar (Ip ω) (Np ω) (fun t => Yp t ω) = c ω := fun ω => by rw [hcdef]
  simp only [hceq] at hgate hscore hrange ⊢
  -- pilot deviations, one coordinate and one direction at a time
  have hcpos : ∀ ω i, (0 : ℝ) < (cnt (Ip ω) (Np ω) i : ℝ) := fun ω i =>
    lt_of_lt_of_le (div_pos hn hK) (hNp ω i)
  have hcinv : ∀ ω i, 1 / (cnt (Ip ω) (Np ω) i : ℝ) ≤ K / n := fun ω i => by
    have := one_div_le_one_div_of_le (div_pos hn hK) (hNp ω i)
    rwa [one_div_div] at this
  have hpd : ∀ (i : ι) (σ : ℝ), |σ| = 1 →
      μ (R ∩ {ω | ε / 8 < σ * (c ω i - θ i)}) ≤ ENNReal.ofReal (Real.exp (-u)) * μ R := by
    intro i σ hσ
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
    have hposi : ∀ ω x, (if x = i then (1 : ℝ) else 0) ≠ 0 → 0 < cnt (Ip ω) (Np ω) x := by
      intro ω x hx
      exact_mod_cast hcpos ω x
    have hb := (c10_bernstein_block_each (μ := μ) Pf (Y := Yp) (m := fun t ω => θ (Ip ω t))
      (a := fun t ω => σ * wgt (fun x => if x = i then (1 : ℝ) else 0) (Ip ω) (Np ω) t)
      (c := fun t ω => θ (Ip ω t)) (b := fun _ => K / n) (v := fun _ => K / n) (len := Np)
      (H := R) (s := s) (h := 0) (u := u) hs le_rfl hu hCp.meas hCp.mem
      (fun t => (hCp.meas_theta t).mono (Pf.mono (Nat.zero_le t)) le_rfl) (fun t ω => hθ _)
      hCp.mean hvarp
      (fun t => (hCp.meas_wgt (g := fun _ x => if x = i then (1 : ℝ) else 0)
        (fun _ => measurable_const) t).const_mul σ)
      (fun t => hCp.meas_theta t) (fun t ω => hθ _) measurable_const measurable_const hCp.len hRp
      (fun ω _ => ⟨by positivity, fun t _ => by
        rw [abs_mul, hσ, one_mul]
        exact (abs_wgt_single_le i _ _ t).trans (hcinv ω i)⟩)
      (fun ω _ => by
        have e : ∑ t ∈ range (Np ω),
            (σ * wgt (fun x => if x = i then (1 : ℝ) else 0) (Ip ω) (Np ω) t) ^ 2 =
            ∑ t ∈ range (Np ω), wgt (fun x => if x = i then (1 : ℝ) else 0) (Ip ω) (Np ω) t ^ 2 :=
          sum_congr rfl fun t _ => by rw [mul_pow, hσ2, one_mul]
        rw [e, sum_wgt_sq, vproxy_single]
        exact hcinv ω i)
      (fun ω _ t _ => by simp)).1
    refine le_trans (measure_mono ?_) hb
    rintro ω ⟨hωR, hω⟩
    refine ⟨hωR, ?_⟩
    have hω' : ε / 8 < σ * (c ω i - θ i) := hω
    have hthr := pilot_thr_le hs hε hK hn hu.le hnu
    have hsum : ∑ t ∈ range (Np ω),
        σ * wgt (fun x => if x = i then (1 : ℝ) else 0) (Ip ω) (Np ω) t *
          (Yp t ω - θ (Ip ω t)) = σ * (c ω i - θ i) := by
      have h1 := muhat_sub (fun x => if x = i then (1 : ℝ) else 0) (Ip ω) (Np ω)
        (fun t => Yp t ω) θ (hposi ω)
      rw [muhat_single] at h1
      have h2 : ∑ x, (if x = i then (1 : ℝ) else 0) * θ x = θ i := by simp
      rw [h2] at h1
      rw [hcdef]
      simp only
      rw [h1, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    have hgoal : Real.sqrt (2 * (s * (K / n)) * u) + K / n * u / 3 <
        ∑ t ∈ range (Np ω),
          σ * wgt (fun x => if x = i then (1 : ℝ) else 0) (Ip ω) (Np ω) t *
            (Yp t ω - θ (Ip ω t)) := by
      rw [hsum]
      linarith
    exact hgoal
  -- validation, one frozen contrast per terminal `z`
  obtain ⟨g, hgdef⟩ : ∃ g : ι → Ω → ι → ℝ, g = fun z ω x =>
      if z ∈ supp (act ω) then 0 else NewDF.contrast (p ω z) z x := ⟨_, rfl⟩
  have hgm : ∀ z x, Measurable[ℱ 0] fun ω => g z ω x := by
    intro z x
    rw [hgdef]
    refine measurable_dep (J := act) (f := fun a ω =>
      if z ∈ supp a then 0 else NewDF.contrast (p ω z) z x) hact fun a => ?_
    by_cases h : z ∈ supp a
    · simp only [ite_eq_left h]; exact measurable_const
    · simp only [ite_eq_right h]
      unfold NewDF.contrast
      exact measurable_const.sub (hp z x)
  have hgω : ∀ z ω, z ∉ supp (act ω) → g z ω = NewDF.contrast (p ω z) z := by
    intro z ω h
    rw [hgdef]
    funext x
    simp only [ite_eq_right h]
  have hgpos : ∀ z ω, z ∉ supp (act ω) → ∀ x, NewDF.contrast (p ω z) z x ≠ 0 →
      0 < cnt (I ω) (N ω) x := by
    intro z ω h x hx
    obtain ⟨h1, h2⟩ := hw ω z h x hx
    have : (0 : ℝ) < (cnt (I ω) (N ω) x : ℝ) := lt_of_lt_of_le (mul_pos hn h1) h2
    exact_mod_cast this
  obtain ⟨Az, hAz⟩ : ∃ Az : ι → Set Ω, Az = fun z =>
      (R ∩ {ω | ∀ i, |c ω i - θ i| ≤ ε / 8}) ∩ {ω | z ∉ supp (act ω)} := ⟨_, rfl⟩
  have hGm : MeasurableSet[ℱ 0] {ω | ∀ i, |c ω i - θ i| ≤ ε / 8} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp ((hcm i).sub_const (θ i))) measurable_const
  have hAzm : ∀ z, MeasurableSet[ℱ 0] (Az z) := fun z => by
    rw [hAz]
    exact (hRv.inter hGm).inter (measurableSet_dep hact fun a => z ∉ supp a)
  have hvd : ∀ z, μ (Az z ∩ {ω |
      5 * Real.sqrt ((s + ε ^ 2 / 64) *
          (∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t ^ 2) * u) +
        7 * bmax (g z ω) (cnt (I ω) (N ω)) * u <
      ∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t * (Y t ω - θ (I ω t)) +
        RE (bmax (g z ω) (cnt (I ω) (N ω)))
          (∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t ^ 2 * (Y t ω - c ω (I ω t)) ^ 2) T j})
      ≤ ENNReal.ofReal (2 * Real.exp (-u)) * μ R := by
    intro z
    have h := c10_power (μ := μ) ℱ (Y := Y) (m := fun t ω => θ (I ω t))
      (a := fun t ω => wgt (g z ω) (I ω) (N ω) t) (c := fun t ω => c ω (I ω t))
      (b := fun ω => bmax (g z ω) (cnt (I ω) (N ω))) (len := N) (H := Az z) (s := s) (ε := ε)
      (T := T) (u := u) j hs hε.le hT hTu hC.meas hC.mem
      (fun t => (hC.meas_theta t).mono (ℱ.mono (Nat.zero_le t)) le_rfl) (fun t ω => hθ _)
      hC.mean hvar (fun t => hC.meas_wgt (hgm z) t)
      (fun t => hC.meas_idx (f := fun i ω => c ω i) hcm t) (fun t ω => hc01 ω _)
      (measurable_bmax (hgm z) fun i => hC.meas_cnt i) hC.len (hAzm z)
      (fun ω hω => by
        rw [hAz] at hω
        have hz : z ∉ supp (act ω) := hω.2
        have hmz := hmix ω z hz
        have h1 : NewDF.contrast (p ω z) z z = 1 := contrast_self hmz hz
        have hcz : 0 < cnt (I ω) (N ω) z := hgpos z ω hz z (by rw [h1]; exact one_ne_zero)
        have hczR : (0 : ℝ) < (cnt (I ω) (N ω) z : ℝ) := by exact_mod_cast hcz
        rw [hgω z ω hz]
        refine ⟨bmax_pos (by rw [h1]; exact one_ne_zero) hcz, ?_, ?_,
          fun t _ => abs_wgt_le_bmax _ _ _ t⟩
        · unfold bmax
          refine sup'_le _ _ fun i _ => ?_
          by_cases hgi : NewDF.contrast (p ω z) z i = 0
          · rw [hgi, abs_zero, zero_div]
            norm_num
          · have hci : (1 : ℝ) ≤ (cnt (I ω) (N ω) i : ℝ) := by
              exact_mod_cast hgpos z ω hz i hgi
            rw [div_le_one (by linarith)]
            exact (abs_contrast_le_one hmz hz i).trans hci
        · calc (1 : ℝ) / 2 ^ j ≤ 1 / (cnt (I ω) (N ω) z : ℝ) :=
                one_div_le_one_div_of_le hczR (hNz ω z hz)
            _ = |NewDF.contrast (p ω z) z z| / (cnt (I ω) (N ω) z : ℝ) := by
                rw [h1, abs_one]
            _ ≤ bmax (NewDF.contrast (p ω z) z) (cnt (I ω) (N ω)) :=
                le_sup' (fun i => |NewDF.contrast (p ω z) z i| / (cnt (I ω) (N ω) i : ℝ))
                  (mem_univ z))
      (fun ω hω => by
        rw [hAz] at hω
        have hz : z ∉ supp (act ω) := hω.2
        rw [hgω z ω hz, sum_abs_wgt _ _ _ (hgpos z ω hz), NewDF.contrast_l1 (hmix ω z hz) hz])
      (fun ω hω t _ => by
        rw [hAz] at hω
        exact hω.1.2 (I ω t))
    refine h.trans (mul_le_mul' le_rfl (measure_mono ?_))
    rw [hAz]
    exact fun ω hω => hω.1.1
  -- the failure event is covered by the deviation events
  have hcover : R ∩ {ω | ¬ Accept10 supp ε T j (act ω) (p ω) (c ω) (I ω) (N ω) (fun t => Y t ω)}
      ⊆ (⋃ i ∈ (univ : Finset ι), (R ∩ {ω | ε / 8 < (1 : ℝ) * (c ω i - θ i)})
            ∪ (R ∩ {ω | ε / 8 < (-1 : ℝ) * (c ω i - θ i)}))
        ∪ ⋃ z ∈ (univ : Finset ι), Az z ∩ {ω |
          5 * Real.sqrt ((s + ε ^ 2 / 64) *
              (∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t ^ 2) * u) +
            7 * bmax (g z ω) (cnt (I ω) (N ω)) * u <
          ∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t * (Y t ω - θ (I ω t)) +
            RE (bmax (g z ω) (cnt (I ω) (N ω)))
              (∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t ^ 2 *
                (Y t ω - c ω (I ω t)) ^ 2) T j} := by
    rintro ω ⟨hωR, hfail⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hG : ∀ i, |c ω i - θ i| ≤ ε / 8 := by
      intro i
      rw [abs_le]
      constructor
      · by_contra h
        rw [not_le] at h
        exact hn1 (Set.mem_biUnion (mem_univ i) (Or.inr ⟨hωR, by
          show ε / 8 < (-1 : ℝ) * (c ω i - θ i)
          linarith⟩))
      · by_contra h
        rw [not_le] at h
        exact hn1 (Set.mem_biUnion (mem_univ i) (Or.inl ⟨hωR, by
          show ε / 8 < (1 : ℝ) * (c ω i - θ i)
          linarith⟩))
    apply hfail
    intro z hz
    have hωA : ω ∈ Az z := by rw [hAz]; exact ⟨⟨hωR, hG⟩, hz⟩
    have hdev : ¬ (5 * Real.sqrt ((s + ε ^ 2 / 64) *
          (∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t ^ 2) * u) +
        7 * bmax (g z ω) (cnt (I ω) (N ω)) * u <
      ∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t * (Y t ω - θ (I ω t)) +
        RE (bmax (g z ω) (cnt (I ω) (N ω)))
          (∑ t ∈ range (N ω), wgt (g z ω) (I ω) (N ω) t ^ 2 *
            (Y t ω - c ω (I ω t)) ^ 2) T j) :=
      fun h => hn2 (Set.mem_biUnion (mem_univ z) ⟨hωA, h⟩)
    rw [not_lt, hgω z ω hz, sum_wgt_sq,
      ← muhat_sub _ _ _ (fun t => Y t ω) θ (hgpos z ω hz)] at hdev
    have hmz := hmix ω z hz
    have hg := hgate ω z hz
    obtain ⟨mz, hmzdef⟩ : ∃ mz : ℝ, mz = ε - ∑ x, NewDF.contrast (p ω z) z x * c ω x := ⟨_, rfl⟩
    have hsc := hscore ω z hz
    have hrg := hrange ω z hz
    rw [← hmzdef] at hg hsc hrg
    have hm0 : 0 < mz := by linarith
    have hv := vproxy_le_cap hn hm0 (hw ω z hz) hsc
    have hb := bmax_le_cap hn hm0 (by positivity) (hw ω z hz) hrg
    have hrhs := power_rhs_le hs hε hε1 hK hn hu.le hm0.le hnu hv hb
    have hmarg := c9_margin_true hmz hz hG (by rw [← hmzdef]; exact hg)
    rw [← hmzdef] at hmarg
    have hQ : Qres (NewDF.contrast (p ω z) z) (I ω) (N ω) (c ω) (fun t => Y t ω) =
        ∑ t ∈ range (N ω), wgt (NewDF.contrast (p ω z) z) (I ω) (N ω) t ^ 2 *
          (Y t ω - c ω (I ω t)) ^ 2 := rfl
    rw [hQ]
    have := min_le_right (RH (vproxy (NewDF.contrast (p ω z) z) (cnt (I ω) (N ω))) T)
      (RE (bmax (NewDF.contrast (p ω z) z) (cnt (I ω) (N ω)))
        (∑ t ∈ range (N ω), wgt (NewDF.contrast (p ω z) z) (I ω) (N ω) t ^ 2 *
          (Y t ω - c ω (I ω t)) ^ 2) T j)
    linarith
  have hpd' : ∀ i, μ ((R ∩ {ω | ε / 8 < (1 : ℝ) * (c ω i - θ i)})
      ∪ (R ∩ {ω | ε / 8 < (-1 : ℝ) * (c ω i - θ i)}))
      ≤ ENNReal.ofReal (2 * Real.exp (-u)) * μ R := by
    intro i
    refine (measure_union_le _ _).trans ((add_le_add (hpd i 1 (by norm_num))
      (hpd i (-1) (by norm_num))).trans (le_of_eq ?_))
    rw [← add_mul, ← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
  calc μ (R ∩ {ω | ¬ Accept10 supp ε T j (act ω) (p ω) (c ω) (I ω) (N ω) (fun t => Y t ω)})
      ≤ _ := measure_mono hcover
    _ ≤ ∑ _i ∈ (univ : Finset ι), ENNReal.ofReal (2 * Real.exp (-u)) * μ R
          + ∑ _z ∈ (univ : Finset ι), ENNReal.ofReal (2 * Real.exp (-u)) * μ R := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · exact (measure_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => hpd' i)
        · exact (measure_biUnion_finset_le _ _).trans (sum_le_sum fun z _ => hvd z)
    _ = ENNReal.ofReal (4 * K * Real.exp (-u)) * μ R := by
        rw [sum_const, card_univ, nsmul_eq_mul,
          show 4 * K * Real.exp (-u) = K * (2 * Real.exp (-u)) + K * (2 * Real.exp (-u)) by ring,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hK.le, hKdef,
          ENNReal.ofReal_natCast]
        ring

/-- **Variance-sensitive completion with a Hoeffding fallback (`thm:c10-completion`), with
`D = min {D_H, D_E}`** (`eq:c10-D`): `D_H = 32K/ε²`, `D_E = K (800 s_*/ε² + 32/ε)`.

The complete combined policy as in `c10_completion_hoeffding`, under `eq:c9-model` and the
variance contract `eq:c10-variance-contract` (bound `s_*` on the conditional variance of every
pilot and validation assay); the selected rounded design obeys both caps of
`eq:c10-design-geometry`, `𝓡 ≤ 2K/ε²` (`hscore`) and `𝓛 ≤ K/ε` (`hrange`), and gives each
outsider at most `n_j` validation observations (`hNz`, so that `1/n_j ≤ b`).  With
`γ = 1/(2D)`, `A_0 = log (4/δ) + 1` and any `j_0 ≥ 1` satisfying `eq:c10-j0`:
safety, almost-sure return, `eq:c10-epochs`, `eq:c10-total`, `eq:c10-tail`.

The epoch-failure bound `eq:c10-failure` is `NewDF.c9_epoch_fail` on the branch `D = D_H` and
`c10_epoch_fail_E` on the branch `D = D_E`.  Hypothesis used beyond the theorem's text:
`ε ≤ 1` (needed for `400 (s_* + ε²/64) 𝓡 ≤ D_E`; it is implicit in the model `θ ∈ [0,1]^K`). -/
theorem c10_completion [IsProbabilityMeasure μ] [Nonempty ι] {A : Type*} [Countable A]
    (supp : A → Finset ι) {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {ε δ s : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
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
        ≤ ENNReal.ofReal (Real.exp (-(1 / (2 * D) * 2 ^ j))) := by
  rcases le_total (32 * (Fintype.card ι : ℝ) / ε ^ 2)
    ((Fintype.card ι : ℝ) * (800 * s / ε ^ 2 + 32 / ε)) with hle | hle
  · exact c10_completion_hoeffding (μ := μ) supp hθ hε hδ0 hδ1 Pf Yp Ip Np hCp hNp ℱ Y I N hC hpil
      act hact p hp hmix w hgate hw hscore reach hreachp hreachv T hT1 hT2 hfail hcost hNinit hj0
      (hDdef.trans (min_eq_left hle)) hj0'
  · have hDE : D = (Fintype.card ι : ℝ) * (800 * s / ε ^ 2 + 32 / ε) :=
      hDdef.trans (min_eq_right hle)
    have hK1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hD : 0 < D := by rw [hDE]; positivity
    have hTge : ∀ j : ℕ, 1 ≤ T j := by
      intro j
      refine le_trans ?_ (hT1 j)
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h4 : (4 : ℝ) ≤ ((j : ℝ) + 2) / (δ / ((j + 1) * (j + 2))) := by
        rw [le_div_iff₀ (by positivity)]
        have h5 : 4 * (δ / (((j : ℝ) + 1) * (j + 2))) ≤ 4 * (1 / (1 * 2)) := by
          gcongr <;> linarith
        linarith
      linarith [Real.exp_one_lt_d9]
    refine c10_completion_of_fail (μ := μ) supp hθ hε.le hδ0 hδ1 ℱ Y I N hC act hact p hp hmix
      (fun j ω z hz i hi => by
        obtain ⟨h1, h2⟩ := hw j ω z hz i hi
        have : (0 : ℝ) < (cnt (I j ω) (N j ω) i : ℝ) :=
          lt_of_lt_of_le (mul_pos (by positivity) h1) h2
        exact_mod_cast this)
      (fun j ω => ybar (Ip j ω) (Np j ω) (fun t => Yp j t ω)) hpil
      (fun j ω i => ybar_mem _ _ (fun t => (hCp j).mem t ω) i) reach hreachv T hT1 hT2 hfail hK1
      hD (fun j hj => ?_) (fun j ω => (Np j ω : ℝ) + (N j ω : ℝ)) hcost hNinit hj0 hj0'
    have hep := c10_epoch_fail_E (μ := μ) supp hθ (n := 2 ^ j) (j := j) hε hε1 hs (by positivity)
      (hTge j) (by rw [← hDE]; exact hj) (hCp j) (hvarp j) (hNp j) (hC j) (hvar j) (hpil j)
      (hact j) (hp j) (hmix j) (hgate j) (hw j) (hscore j) (hrange j) (hNz j) (hreachp j)
      (hreachv j)
    rw [← hDE] at hep
    exact hep

end EpochE

/-! ## `thm:c11-single-cost` -/

section C11Cost

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- `D_i = min {1/(2r²), 128 (s_i/r² + 1/r)}` of `eq:c11-D`. -/
noncomputable def Dr (s r : ℝ) : ℝ := min (1 / (2 * r ^ 2)) (128 * (s / r ^ 2 + 1 / r))

/-- `B_i(η) = 128 D_i Q_i(η) + 16 D_i`, `Q_i(η) = A(η) + 2 log 3 + 3 log (32 D_i) + 6`,
`A(η) = log (8/η) + 1` (`eq:c11-B`). -/
noncomputable def Br (η s r : ℝ) : ℝ :=
  128 * Dr s r * (Real.log (8 / η) + 1 + 2 * Real.log 3 + 3 * Real.log (32 * Dr s r) + 6) +
    16 * Dr s r

lemma Dr_ge {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr16 : r ≤ 1 / 16) : 128 ≤ Dr s r := by
  have hr2 : r ^ 2 ≤ 1 / 256 := by nlinarith
  refine le_min ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have h1 : 16 ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      linarith
    have h2 : 0 ≤ s / r ^ 2 := by positivity
    nlinarith

lemma stageMean_mem {Y : ℕ → Ω → ℝ} (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) (ℓ : ℕ) (ω : Ω) :
    stageMean Y ℓ ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold stageMean
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h0 : 0 ≤ ∑ k ∈ range (2 ^ ℓ), Y k ω := sum_nonneg fun k _ => (hY k ω).1
  have h1 : ∑ k ∈ range (2 ^ ℓ), Y k ω ≤ 2 ^ ℓ := by
    calc ∑ k ∈ range (2 ^ ℓ), Y k ω ≤ ∑ _k ∈ range (2 ^ ℓ), (1 : ℝ) :=
          sum_le_sum fun k _ => (hY k ω).2
      _ = 2 ^ ℓ := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
  exact ⟨div_nonneg h0 h2.le, (div_le_one h2).mpr h1⟩

/-- The calibration Bernstein radius is at most `r` at `u = n/D_E`, `D_E = 128 (s/r² + 1/r)`. -/
lemma cal_thr_le {s r n u : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hn : 0 < n) (hu : 0 ≤ u)
    (hnu : 128 * (s / r ^ 2 + 1 / r) * u ≤ n) :
    Real.sqrt (2 * (s * (1 / n)) * u) + 1 / n * u / 3 ≤ r := by
  have h1 : 128 * s * u + 128 * r * u ≤ r ^ 2 * n := by
    have h := mul_le_mul_of_nonneg_left hnu (sq_nonneg r)
    have e : r ^ 2 * (128 * (s / r ^ 2 + 1 / r) * u) = 128 * s * u + 128 * r * u := by
      field_simp
    linarith
  have hn1 : 0 ≤ s * u := by positivity
  have hn2 : 0 ≤ r * u := by positivity
  have h2 : 128 * u ≤ r * n := by
    have : r * (128 * u) ≤ r * (r * n) := by nlinarith
    exact le_of_mul_le_mul_left this hr
  have hA : Real.sqrt (2 * (s * (1 / n)) * u) ≤ r / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [show 2 * (s * (1 / n)) * u = 2 * s * u / n by ring, div_le_iff₀ hn]
    nlinarith
  have hB : 1 / n * u / 3 ≤ r / 2 := by
    rw [show 1 / n * u / 3 = u / 3 / n by ring, div_le_iff₀ hn]
    nlinarith
  linarith

/-- On the calibration-good and residual-good events the empirical radius is at most `r`. -/
lemma stage_radius_le {s r n u Q : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr16 : r ≤ 1 / 16) (hn : 0 < n)
    (hu : 0 ≤ u) (hnu : 128 * (s / r ^ 2 + 1 / r) * u ≤ n)
    (hQ : Q ≤ 2 * ((s + r ^ 2) * (1 / n)) + 5 / 6 * (1 / n) ^ 2 * u) :
    5 / 2 * Real.sqrt (Q * u) + 4 * (1 / n) * u ≤ r := by
  have h1 : 128 * s * u + 128 * r * u ≤ r ^ 2 * n := by
    have h := mul_le_mul_of_nonneg_left hnu (sq_nonneg r)
    have e : r ^ 2 * (128 * (s / r ^ 2 + 1 / r) * u) = 128 * s * u + 128 * r * u := by
      field_simp
    linarith
  have hn1 : 0 ≤ s * u := by positivity
  have hn2 : 0 ≤ r * u := by positivity
  have h2 : 128 * u ≤ r * n := by
    have : r * (128 * u) ≤ r * (r * n) := by nlinarith
    exact le_of_mul_le_mul_left this hr
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = u / n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx : x ≤ r / 128 := by
    rw [hxdef, div_le_iff₀ hn]
    linarith
  have hy : (s + r ^ 2) * x ≤ r ^ 2 / 64 := by
    rw [hxdef, ← mul_div_assoc, div_le_iff₀ hn]
    nlinarith [mul_nonneg hn2 (sub_nonneg.mpr hr16)]
  have hQu : Q * u ≤ 2 * ((s + r ^ 2) * x) + 5 / 6 * x ^ 2 := by
    have := mul_le_mul_of_nonneg_right hQ hu
    have e : (2 * ((s + r ^ 2) * (1 / n)) + 5 / 6 * (1 / n) ^ 2 * u) * u =
        2 * ((s + r ^ 2) * x) + 5 / 6 * x ^ 2 := by
      rw [hxdef]
      field_simp
    linarith
  have hx2 : x ^ 2 ≤ (r / 128) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hA : Real.sqrt (Q * u) ≤ r / 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg r]
  have hB : 4 * (1 / n) * u = 4 * x := by rw [hxdef]; ring
  rw [hB]
  linarith

/-- **Stage-failure bound `3 e^{-n_ℓ/D_E}`** (proof of `thm:c11-single-cost`),
`D_E = 128 (s_i/r² + 1/r)`.  Stage `ℓ` has `2^ℓ` calibration observations (filtration `𝒞`) and
`2^ℓ` evaluation observations (filtration `ℱ`, `ℱ 0` containing the calibration block), all of
conditional mean `θ` and conditional variance at most `s`.  If `n_ℓ ≥ D_E T_ℓ`, `T_ℓ ≥ 1`, then on
every event `H` of the entry history the stage fails to stop (`R_ℓ > r`) with probability at
most `3 e^{-n_ℓ/D_E} P(H)`: calibration mean within `r` except `2 e^{-u}` (`c10_bernstein`,
both directions), residual sum except `e^{-u}`, then `lem:c10-grid`. -/
theorem c11_stage_fail_E [IsFiniteMeasure μ] (𝒞 ℱ : Filtration ℕ m0) {Yc Ye : ℕ → Ω → ℝ}
    {θ s r T : ℝ} (ℓ : ℕ) (hr : 0 < r) (hr16 : r ≤ 1 / 16) (hs : 0 ≤ s)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hT : 1 ≤ T)
    (hnT : 128 * (s / r ^ 2 + 1 / r) * T ≤ 2 ^ ℓ)
    (hYcm : ∀ t, Measurable[𝒞 (t + 1)] (Yc t)) (hYc : ∀ t ω, Yc t ω ∈ Set.Icc (0 : ℝ) 1)
    (hcmean : ∀ t, μ[Yc t | 𝒞 t] =ᵐ[μ] fun _ => θ)
    (hcvar : ∀ t, μ[fun ω => (Yc t ω - θ) ^ 2 | 𝒞 t] ≤ᵐ[μ] fun _ => s)
    (hle : ∀ t, 𝒞 t ≤ ℱ 0)
    (hYem : ∀ t, Measurable[ℱ (t + 1)] (Ye t)) (hYe : ∀ t ω, Ye t ω ∈ Set.Icc (0 : ℝ) 1)
    (hemean : ∀ t, μ[Ye t | ℱ t] =ᵐ[μ] fun _ => θ)
    (hevar : ∀ t, μ[fun ω => (Ye t ω - θ) ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => s)
    {H : Set Ω} (hH : MeasurableSet[𝒞 0] H) :
    μ (H ∩ {ω | r < stageR Ye (stageMean Yc ℓ) T ℓ ω}) ≤
      ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / (128 * (s / r ^ 2 + 1 / r))))) * μ H := by
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hDE : 0 < 128 * (s / r ^ 2 + 1 / r) := by positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 2 ^ ℓ / (128 * (s / r ^ 2 + 1 / r)) := ⟨_, rfl⟩
  have hTu : T ≤ u := by rw [hudef, le_div_iff₀ hDE]; linarith
  have hu : 0 < u := by linarith
  have hnu : 128 * (s / r ^ 2 + 1 / r) * u ≤ 2 ^ ℓ := by
    rw [hudef, mul_div_cancel₀ _ hDE.ne']
  rw [← hudef]
  obtain ⟨cal, hcaldef⟩ : ∃ cal : Ω → ℝ, cal = stageMean Yc ℓ := ⟨_, rfl⟩
  rw [← hcaldef]
  have hcal01 : ∀ ω, cal ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => by
    rw [hcaldef]; exact stageMean_mem hYc ℓ ω
  have hcalm : Measurable[ℱ 0] cal := by
    rw [hcaldef]
    show Measurable[ℱ 0] fun ω => (∑ k ∈ range (2 ^ ℓ), Yc k ω) / 2 ^ ℓ
    exact (Finset.measurable_sum _ fun k _ => (hYcm k).mono (hle (k + 1)) le_rfl).div_const _
  -- calibration, one direction at a time
  have hpd : ∀ σ : ℝ, |σ| = 1 →
      μ (H ∩ {ω | r < σ * (cal ω - θ)}) ≤ ENNReal.ofReal (Real.exp (-u)) * μ H := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
    have hb := (c10_bernstein_block_each (μ := μ) 𝒞 (Y := Yc) (m := fun _ _ => θ)
      (a := fun _ _ => σ / 2 ^ ℓ) (c := fun _ _ => θ) (b := fun _ => 1 / 2 ^ ℓ)
      (v := fun _ => 1 / 2 ^ ℓ) (len := fun _ => 2 ^ ℓ) (H := H) (s := s) (h := 0) (u := u)
      hs le_rfl hu hYcm hYc (fun _ => measurable_const) (fun _ _ => hθ) hcmean hcvar
      (fun _ => measurable_const) (fun _ => measurable_const) (fun _ _ => hθ) measurable_const
      measurable_const (fun k => MeasurableSet.const _) hH
      (fun ω _ => ⟨by positivity, fun t _ => by rw [abs_div, hσ, abs_of_pos h2]⟩)
      (fun ω _ => le_of_eq (stage_sums Yc (fun _ => 0) ℓ ω θ hσ2).1)
      (fun ω _ t _ => by simp)).1
    refine le_trans (measure_mono ?_) hb
    rintro ω ⟨hωH, hω⟩
    refine ⟨hωH, ?_⟩
    have hω' : r < σ * (cal ω - θ) := hω
    have hthr := cal_thr_le (n := 2 ^ ℓ) hs hr h2 hu.le hnu
    have hsum : ∑ t ∈ range (2 ^ ℓ), σ / 2 ^ ℓ * (Yc t ω - θ) = σ * (cal ω - θ) := by
      have h3 := (stage_sums Yc (fun _ => 0) ℓ ω θ hσ2).2.2
      have e : ∑ t ∈ range (2 ^ ℓ), σ / 2 ^ ℓ * (Yc t ω - θ) =
          -∑ t ∈ range (2 ^ ℓ), σ / 2 ^ ℓ * (θ - Yc t ω) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun t _ => by ring
      rw [e, h3, hcaldef]
      ring
    have hgoal : Real.sqrt (2 * (s * (1 / 2 ^ ℓ)) * u) + 1 / 2 ^ ℓ * u / 3 <
        ∑ t ∈ range (2 ^ ℓ), σ / 2 ^ ℓ * (Yc t ω - θ) := by
      rw [hsum]
      linarith
    exact hgoal
  -- the residual sum on the calibration-good event
  have hGm : MeasurableSet[ℱ 0] {ω | |cal ω - θ| ≤ r} :=
    measurableSet_le (continuous_abs.measurable.comp (hcalm.sub_const θ)) measurable_const
  have hH' : MeasurableSet[ℱ 0] (H ∩ {ω | |cal ω - θ| ≤ r}) := (hle 0 _ hH).inter hGm
  have hq := (c10_bernstein_block_each (μ := μ) ℱ (Y := Ye) (m := fun _ _ => θ)
    (a := fun _ _ => (1 : ℝ) / 2 ^ ℓ) (c := fun _ => cal) (b := fun _ => 1 / 2 ^ ℓ)
    (v := fun _ => 1 / 2 ^ ℓ) (len := fun _ => 2 ^ ℓ) (H := H ∩ {ω | |cal ω - θ| ≤ r}) (s := s)
    (h := r) (u := u) hs hr.le hu hYem hYe (fun _ => measurable_const) (fun _ _ => hθ) hemean
    hevar (fun _ => measurable_const) (fun _ => hcalm) (fun _ => hcal01) measurable_const
    measurable_const (fun k => MeasurableSet.const _) hH'
    (fun ω _ => ⟨by positivity, fun t _ => by rw [abs_of_pos (by positivity)]⟩)
    (fun ω _ => le_of_eq (stage_sums Ye cal ℓ ω θ (by norm_num : (1 : ℝ) ^ 2 = 1)).1)
    (fun ω hω t _ => hω.2)).2
  have hcover : H ∩ {ω | r < stageR Ye cal T ℓ ω} ⊆
      ((H ∩ {ω | r < (1 : ℝ) * (cal ω - θ)}) ∪ (H ∩ {ω | r < (-1 : ℝ) * (cal ω - θ)})) ∪
      ((H ∩ {ω | |cal ω - θ| ≤ r}) ∩ {ω | (s + r ^ 2) * (1 / 2 ^ ℓ) +
        Real.sqrt (2 * ((1 / 2 ^ ℓ) ^ 2 * ((s + r ^ 2) * (1 / 2 ^ ℓ))) * u) +
          (1 / 2 ^ ℓ) ^ 2 * u / 3 <
        ∑ t ∈ range (2 ^ ℓ), ((1 : ℝ) / 2 ^ ℓ) ^ 2 * (Ye t ω - cal ω) ^ 2}) := by
    rintro ω ⟨hωH, hω⟩
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_union, not_or] at hnot
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hnot
    have hG : |cal ω - θ| ≤ r := by
      rw [abs_le]
      constructor
      · by_contra h
        rw [not_le] at h
        exact hn2 ⟨hωH, by
          show r < (-1 : ℝ) * (cal ω - θ)
          linarith⟩
      · by_contra h
        rw [not_le] at h
        exact hn1 ⟨hωH, by
          show r < (1 : ℝ) * (cal ω - θ)
          linarith⟩
    have hQg : ¬ ((s + r ^ 2) * (1 / 2 ^ ℓ) +
        Real.sqrt (2 * ((1 / 2 ^ ℓ) ^ 2 * ((s + r ^ 2) * (1 / 2 ^ ℓ))) * u) +
          (1 / 2 ^ ℓ) ^ 2 * u / 3 <
        ∑ t ∈ range (2 ^ ℓ), ((1 : ℝ) / 2 ^ ℓ) ^ 2 * (Ye t ω - cal ω) ^ 2) :=
      fun h => hn3 ⟨⟨hωH, hG⟩, h⟩
    rw [not_lt, (stage_sums Ye cal ℓ ω θ (by norm_num : (1 : ℝ) ^ 2 = 1)).2.1] at hQg
    have hW0 : 0 ≤ (s + r ^ 2) * ((1 : ℝ) / 2 ^ ℓ) := by positivity
    have hQ2 := hQg.trans (c10_Q_upper_second (b := (1 : ℝ) / 2 ^ ℓ) hW0 hu.le)
    obtain ⟨hQ0, hQv, hv2b⟩ := c10_Q_range (n := 2 ^ ℓ) (a := fun _ => (1 : ℝ) / 2 ^ ℓ)
      (y := fun t => Ye t ω) (c := fun _ => cal ω) (b := (1 : ℝ) / 2 ^ ℓ) (by positivity)
      (fun t _ => by rw [abs_of_pos (by positivity)])
      (by
        rw [sum_const, card_range, nsmul_eq_mul, abs_of_pos (by positivity)]
        push_cast
        rw [mul_one_div_cancel h2.ne']
        norm_num)
      (fun t _ => hYe t ω) (fun _ _ => hcal01 ω)
    rw [(stage_sums Ye cal ℓ ω θ (by norm_num : (1 : ℝ) ^ 2 = 1)).2.1] at hQ0 hQv
    have hb1 : (1 : ℝ) / 2 ^ ℓ ≤ 1 := by
      rw [div_le_one h2]
      exact one_le_pow₀ (by norm_num)
    have hgrid := c10_grid (b := (1 : ℝ) / 2 ^ ℓ) (Q := stageQ Ye cal ℓ ω) (T := u) (j := ℓ)
      (by positivity) hb1 le_rfl hQ0 (hQv.trans hv2b) (hT.trans hTu)
    have hmono := RE_mono (b := (1 : ℝ) / 2 ^ ℓ) (by positivity) (stageQ Ye cal ℓ ω) hTu ℓ
    have hrad := stage_radius_le (n := 2 ^ ℓ) hs hr hr16 h2 hu.le hnu hQ2
    have hω' : r < stageR Ye cal T ℓ ω := hω
    have hmin : stageR Ye cal T ℓ ω ≤ RE (1 / 2 ^ ℓ) (stageQ Ye cal ℓ ω) T ℓ := min_le_right _ _
    linarith
  calc μ (H ∩ {ω | r < stageR Ye cal T ℓ ω}) ≤ _ := measure_mono hcover
    _ ≤ (ENNReal.ofReal (Real.exp (-u)) * μ H + ENNReal.ofReal (Real.exp (-u)) * μ H) +
        ENNReal.ofReal (Real.exp (-u)) * μ H := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (hpd 1 (by norm_num)) (hpd (-1) (by norm_num)))) ?_)
        exact hq.trans (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left))
    _ = ENNReal.ofReal (3 * Real.exp (-u)) * μ H := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
        ring

/-- The closed threshold of `thm:c11-single-cost` (and of the paragraph after
`thm:c10-completion`): with `Q = A + 2 log 3 + 3 log (32 D) + 6`, some `h ≥ 1` (namely
`h̄ = ⌈log₂ (16 D Q)⌉`) satisfies `2^h ≥ D max {A + 3 h log 2, 2 log 3}` and `2^h ≤ 32 D Q`. -/
lemma closed_threshold {D A0 : ℝ} (hD : 1 ≤ D) (hA0 : 0 ≤ A0) :
    ∃ j0 : ℕ, 1 ≤ j0 ∧ D * max (A0 + 3 * j0 * Real.log 2) (2 * Real.log 3) ≤ 2 ^ j0 ∧
      (2 : ℝ) ^ j0 ≤ 32 * D * (A0 + 2 * Real.log 3 + 3 * Real.log (32 * D) + 6) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = A0 + 2 * Real.log 3 + 3 * Real.log (32 * D) + 6 := ⟨_, rfl⟩
  rw [← hQdef]
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogD : 0 ≤ Real.log (32 * D) := Real.log_nonneg (by linarith)
  have hQ6 : 6 ≤ Q := by rw [hQdef]; linarith
  have hx : 1 < 16 * D * Q := by nlinarith
  have hex : ∃ j : ℕ, 16 * D * Q ≤ 2 ^ j :=
    (pow_unbounded_of_one_lt (16 * D * Q) one_lt_two).imp fun _ h => h.le
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j : ℕ, 16 * D * Q ≤ 2 ^ j ∧ ∀ k < j, ¬ 16 * D * Q ≤ 2 ^ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hj
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hprev := not_le.mp (hmin k (Nat.lt_succ_self k))
  have hup : (2 : ℝ) ^ (k + 1) ≤ 32 * D * Q := by
    rw [pow_succ]
    linarith
  refine ⟨k + 1, by omega, ?_, hup⟩
  have hjlog : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (32 * D) + Real.log Q := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hup
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlogQ : Real.log Q ≤ Q / 4 - 1 + Real.log 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Q / 4)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    linarith
  have hl2 := Real.log_two_lt_d9
  have hmax : max (A0 + 3 * ((k + 1 : ℕ) : ℝ) * Real.log 2) (2 * Real.log 3) ≤ 2 * Q := by
    refine max_le ?_ ?_
    · have : A0 + 3 * Real.log (32 * D) ≤ Q := by rw [hQdef]; linarith
      nlinarith
    · rw [hQdef]; linarith
  calc D * max (A0 + 3 * ((k + 1 : ℕ) : ℝ) * Real.log 2) (2 * Real.log 3)
      ≤ D * (2 * Q) := mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ 16 * D * Q := by nlinarith
    _ ≤ 2 ^ (k + 1) := hj

/-- **Cost of adaptive coordinate precision (`thm:c11-single-cost`).**

One call of `Estimate(i, r, η)`, `0 < r ≤ 1/16`, `0 < η < 1`.  Stage `ℓ` has `2^ℓ` calibration
observations `Yc ℓ t` (filtration `𝒞 ℓ`) and `2^ℓ` evaluation observations `Ye ℓ t` (filtration
`ℱ ℓ`, whose time `0` contains the calibration block); all observations lie in `[0,1]`, with
conditional mean `θ` and conditional variance at most `s` (`eq:c11-variances`).  `T` are
admissible stage budgets (`eq:c11-stage-budget`), `stop` is the first stage with `R_ℓ ≤ r`, and
`H` is any event of the entry history.  Then `N = ∑_{ℓ ≤ stop} 2·2^ℓ` satisfies
`E[N; H] ≤ B_i(η) P(H)` (`eq:c11-single-cost`, `eq:c11-B`).

This is, verbatim, the body of the proposition `CloseC12.C11SingleCost` (with `Dr`, `Br` defined
identically here).  Proof: stage-failure bound `3 e^{-n_ℓ/D_i}` when `n_ℓ ≥ D_i T_ℓ`
(`c11_stage_fail_E` on the branch `D_i = 128 (s/r² + 1/r)`; the Hoeffding radius is
deterministically `≤ r` on the branch `D_i = 1/(2r²)`), `reach_of_fail`
(persistence of `eq:c11-single-threshold`, `NewC10.c11_T_linear`), `NewC10.reach_cost_bound`
under the conditional law given `H` (`4 t_i + (8/γ_i) e_i`), and `closed_threshold`
(`t_i ≤ 32 D_i Q_i`, `(8/γ_i) e_i ≤ 16 D_i`). -/
theorem c11_single_cost [IsProbabilityMeasure μ]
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
    ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (Br η s r) * μ H := by
  have hHm : MeasurableSet[m0] H := (𝒞 0).le 0 _ (hH 0)
  by_cases hμH : μ H = 0
  · rw [setLIntegral_measure_zero _ _ hμH, hμH, mul_zero]
  have hD128 := Dr_ge hs hr hr16
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Dr s r := ⟨_, rfl⟩
  have hBr : Br η s r = 128 * D * (Real.log (8 / η) + 1 + 2 * Real.log 3 +
      3 * Real.log (32 * D) + 6) + 16 * D := by rw [hDdef]; rfl
  rw [← hDdef] at hD128
  have hD : 0 < D := by linarith
  have hA0 : 0 ≤ Real.log (8 / η) + 1 := by
    have : 0 ≤ Real.log (8 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    linarith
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
  -- stage failure at scale `D`
  have hstage : ∀ ℓ : ℕ, D * T ℓ ≤ 2 ^ ℓ →
      μ (H ∩ {ω | r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω}) ≤
        ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) * μ H := by
    intro ℓ hℓ
    rcases le_total (1 / (2 * r ^ 2)) (128 * (s / r ^ 2 + 1 / r)) with hcase | hcase
    · -- Hoeffding branch: the stage stops deterministically
      have hDH : D = 1 / (2 * r ^ 2) := hDdef.trans (min_eq_left hcase)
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
  -- the conditional law given `H`
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ H) :=
    ProbabilityTheory.cond_isProbabilityMeasure hμH
  obtain ⟨P, hPdef⟩ : ∃ P : Measure Ω, P = ProbabilityTheory.cond μ H := ⟨_, rfl⟩
  have : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  have hμtop : μ H ≠ ∞ := measure_ne_top μ H
  obtain ⟨Rr, hRdef⟩ : ∃ Rr : ℕ → Set Ω, Rr = fun ℓ => toMeasurable P {ω | ℓ ≤ stop ω} :=
    ⟨_, rfl⟩
  have hRm : ∀ ℓ, MeasurableSet (Rr ℓ) := fun ℓ => by
    rw [hRdef]; exact measurableSet_toMeasurable _ _
  have hfailP : ∀ ℓ : ℕ, D * T ℓ ≤ 2 ^ ℓ →
      P (Rr (ℓ + 1)) ≤ ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) := by
    intro ℓ hℓ
    have h1 : P (Rr (ℓ + 1)) = P {ω | ℓ + 1 ≤ stop ω} := by
      rw [hRdef]; exact measure_toMeasurable _
    have h2 : P {ω | ℓ + 1 ≤ stop ω} ≤
        P {ω | r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω} :=
      measure_mono fun ω hω => hstop.2 ω ℓ (Nat.lt_of_succ_le hω)
    rw [h1]
    refine h2.trans ?_
    rw [hPdef, ProbabilityTheory.cond_apply hHm]
    calc (μ H)⁻¹ * μ (H ∩ {ω | r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω})
        ≤ (μ H)⁻¹ * (ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) * μ H) :=
          mul_le_mul' le_rfl (hstage ℓ hℓ)
      _ = ENNReal.ofReal (3 * Real.exp (-((2 : ℝ) ^ ℓ / D))) := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hμH hμtop, mul_one]
  obtain ⟨j0, hj01, hthr, hup⟩ := closed_threshold (D := D) (A0 := Real.log (8 / η) + 1)
    (by linarith) hA0
  have hq := reach_of_fail (μ := P) (reach := Rr) (Cf := 3) (by norm_num) hD hA0
    (fun ℓ => c11_T_linear hη ℓ (hT ℓ).2) hfailP hj01 hthr
  have hτ : ∀ ω, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ≤
      ∑' ℓ : ℕ, (Rr ℓ).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ ℓ + 0)) ω := by
    intro ω
    have e : ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) =
        ∑ ℓ ∈ range (stop ω + 1), (Rr ℓ).indicator (fun _ => ENNReal.ofReal (2 * 2 ^ ℓ + 0)) ω := by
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
  have hcost := reach_cost_bound P Rr hRm j0 (γ := 1 / (2 * D)) (A := 2) (C := 0)
    (by positivity) (by norm_num) le_rfl
    (fun j hj => hq j hj) (fun ω => ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞)) hτ
  have hbound : 2 * 2 * 2 ^ j0 + 0 * ((j0 : ℝ) + 1) +
      (4 * 2 / (1 / (2 * D)) + 2 * 0 / (1 / (2 * D) * 2 ^ j0)) *
        Real.exp (-(1 / (2 * D) * 2 ^ j0) / 2) ≤ Br η s r := by
    have he : Real.exp (-(1 / (2 * D) * 2 ^ j0) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 1 / (2 * D) * (2 : ℝ) ^ j0 := by positivity
      linarith
    have e1 : 4 * 2 / (1 / (2 * D)) = 16 * D := by field_simp; ring
    have e2 : 2 * 0 / (1 / (2 * D) * (2 : ℝ) ^ j0) = 0 := by simp
    have hE0 := Real.exp_pos (-(1 / (2 * D) * 2 ^ j0) / 2)
    have h16 : 16 * D * Real.exp (-(1 / (2 * D) * 2 ^ j0) / 2) ≤ 16 * D * 1 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    rw [hBr, e1, e2, add_zero, zero_mul, add_zero]
    linarith
  have hint : ∫⁻ ω, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂P =
      (μ H)⁻¹ * ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ := by
    rw [hPdef, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  rw [hint] at hcost
  have hfin := hcost.trans (ENNReal.ofReal_le_ofReal hbound)
  calc ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ
      = μ H * ((μ H)⁻¹ * ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hμH hμtop, one_mul]
    _ ≤ μ H * ENNReal.ofReal (Br η s r) := mul_le_mul' le_rfl hfin
    _ = ENNReal.ofReal (Br η s r) * μ H := mul_comm _ _

end C11Cost

end JointRootCert.CloseC10
