/-
Section "Adaptive Contrast Acquisition and Mixture Complexity" (`app:margin-aware`).

* Part 1 (runs).  A weighted version of the potential argument of `thm:t4-finite-sample`
  (`weighted_cost`), from which
  - `thm:ma-safe-termination` (`ma_safe_prefix`, `ma_safe_termination`,
    `ma_safe_unit_cost`), and
  - `thm:adaptive-smooth-cd`(b), the `1/γ` bound for the hard and the credit gate
    (`credit_gate_prefix`, `credit_gate_termination`, `hard_gate_termination`)
  follow.  This is the `1/γ` clause of `thm:t4-finite-sample`.
* Part 2.  `lem:ma-equivalence` (`ma_equivalence`, `ma_equivalence_regret`).
* Part 3.  Gaussian one-step fantasy calculus (`E[(ξ-u)_+] = φ(u) - u Φ̄(u)`):
  `prop:ma-jensen-drag` (`jensen_drag_tied`, `jensen_drag_expansion`,
  `neg_margin_repulsion`, `option_value_nonneg`), `thm:lma-properties`
  (`cap_drag_single`, `cap_drag_negative`, `lma_tied`, `lma_decomposition`, `lma_lower`,
  `lma_pos`, `lma_cd_reduction`, `lma_nonstall`, `lma_pos_forces_info`, `logdet_gain`),
  `thm:adaptive-smooth-cd`(a) (`lse_bracket`, `lse_hasDerivAt`, `lse_contDiff`; the
  second-order Taylor expansion `eq:smooth-lse-taylor` is NOT formalised).
* Part 4.  `thm:mixture-sparsity` (`mixture_sparsity_upper`, `mixture_sparsity_tight`).
* `retained_progress_termination`: the `1/γ` clause of `thm:t4-finite-sample` as worded
  in the main text.
-/
import JointRootCert.LiteralF1

set_option linter.unusedSectionVars false

namespace JointRootCert.NewMA

open Finset Matrix MeasureTheory Filter
open scoped ENNReal
open JointRootCert.LiteralABC2 JointRootCert.LiteralABC3 JointRootCert.LiteralF1

/-! ## Part 1: weighted potential argument, periodic safeguard and progress gates -/

section Engine

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [Fintype X]

lemma cdScore_nonneg {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) (hcost : ∀ x, 0 < cost x) (g : n → ℝ) (x : X) :
    0 ≤ cdScore V φ cost g x := by
  unfold cdScore
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (hcost x).le (by linarith [hV.qinv_nonneg hlam (φ x)]))

/-- **Some dictionary query has a large contrast score** (`α_max^CD ≥ ‖g‖⁴ / (4 c_max
(1 + L²/λ))`): the lower half of the width argument of `thm:t4-finite-sample`. -/
lemma exists_score_ge {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq)
    (g : n → ℝ) (a : X → ℝ) (hg : g = ∑ x, a x • φ x) (ha : ∑ x, |a x| ≤ 2) (x0 : X) :
    ∃ xt, qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam)) ≤ cdScore V φ cost g xt := by
  have hQ : 0 ≤ qinv V g := hV.qinv_nonneg hlam g
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  have hK : 0 < 1 + Lsq / lam := by positivity
  have hWg : V⁻¹ *ᵥ g = ∑ x, a x • (V⁻¹ *ᵥ φ x) := by
    conv_lhs => rw [hg]
    rw [mulVec_sum]
    exact sum_congr rfl (fun x _ => mulVec_smul _ _ _)
  have hQsum : qinv V g = ∑ x, a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x) := by
    unfold qinv
    rw [hWg, dotProduct_sum]
    exact sum_congr rfl (fun x _ => by rw [dotProduct_smul, smul_eq_mul])
  have hne : (univ : Finset X).Nonempty := ⟨x0, mem_univ _⟩
  obtain ⟨xt, -, hxt⟩ := exists_mem_eq_sup' hne (fun x => |g ⬝ᵥ V⁻¹ *ᵥ φ x|)
  have hmax : ∀ x, |g ⬝ᵥ V⁻¹ *ᵥ φ x| ≤ |g ⬝ᵥ V⁻¹ *ᵥ φ xt| := fun x =>
    hxt ▸ le_sup' (fun x => |g ⬝ᵥ V⁻¹ *ᵥ φ x|) (mem_univ x)
  have hQle : qinv V g ≤ 2 * |g ⬝ᵥ V⁻¹ *ᵥ φ xt| := by
    rw [hQsum]
    calc ∑ x, a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x)
        ≤ ∑ x, |a x| * |g ⬝ᵥ V⁻¹ *ᵥ φ xt| := sum_le_sum (fun x _ => by
          calc a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x) ≤ |a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x)| := le_abs_self _
            _ = |a x| * |g ⬝ᵥ V⁻¹ *ᵥ φ x| := abs_mul _ _
            _ ≤ |a x| * |g ⬝ᵥ V⁻¹ *ᵥ φ xt| :=
                mul_le_mul_of_nonneg_left (hmax x) (abs_nonneg _))
      _ = (∑ x, |a x|) * |g ⬝ᵥ V⁻¹ *ᵥ φ xt| := by rw [sum_mul]
      _ ≤ 2 * |g ⬝ᵥ V⁻¹ *ᵥ φ xt| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hB : qinv V g ^ 2 ≤ 4 * (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2 := by
    have := pow_le_pow_left₀ hQ hQle 2
    rw [mul_pow, sq_abs] at this
    linarith
  have hPt : 0 ≤ qinv V (φ xt) := hV.qinv_nonneg hlam _
  have hden : cost xt * (1 + qinv V (φ xt)) ≤ cmax * (1 + Lsq / lam) := by
    have h1 : qinv V (φ xt) ≤ Lsq / lam :=
      (hV.qinv_le hlam _).trans (div_le_div_of_nonneg_right (hφ xt) hlam.le)
    exact mul_le_mul (hcost xt).2 (by linarith) (by linarith) hcmax.le
  have hdenpos : 0 < cost xt * (1 + qinv V (φ xt)) := mul_pos (hcost xt).1 (by linarith)
  refine ⟨xt, ?_⟩
  unfold cdScore
  rw [div_le_div_iff₀ (by positivity) hdenpos]
  calc qinv V g ^ 2 * (cost xt * (1 + qinv V (φ xt)))
      ≤ qinv V g ^ 2 * (cmax * (1 + Lsq / lam)) :=
        mul_le_mul_of_nonneg_left hden (sq_nonneg _)
    _ ≤ (4 * (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2) * (cmax * (1 + Lsq / lam)) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2 * (4 * cmax * (1 + Lsq / lam)) := by ring

/-- **One step of the weighted potential argument.**  If the query `xs` retains a fraction
`ρ` of the best contrast score (`ρ · α^CD(y) ≤ α^CD(xs)` for all `y`, i.e. `ρ_t(xs) ≥ ρ`),
its normalised predictive variance is at least `ρ · cost · ‖g‖² / (4 c_max (1 + L²/λ))`. -/
theorem gate_step {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq)
    (g : n → ℝ) (a : X → ℝ) (hg : g = ∑ x, a x • φ x) (ha : ∑ x, |a x| ≤ 2)
    (hQ : 0 < qinv V g) (xs : X) {ρ : ℝ}
    (hsel : ∀ y, ρ * cdScore V φ cost g y ≤ cdScore V φ cost g xs) :
    cost xs * ρ * qinv V g / (4 * cmax * (1 + Lsq / lam)) ≤
      qinv V (φ xs) / (1 + qinv V (φ xs)) := by
  have hP : 0 ≤ qinv V (φ xs) := hV.qinv_nonneg hlam _
  have hcmax : 0 < cmax := (hcost xs).1.trans_le (hcost xs).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ xs)).trans (hφ xs)
  have hK : 0 < 1 + Lsq / lam := by positivity
  obtain ⟨xt, hlow⟩ := exists_score_ge hV hlam φ cost hcost hφ g a hg ha xs
  have hup : cdScore V φ cost g xs ≤
      qinv V g * qinv V (φ xs) / (cost xs * (1 + qinv V (φ xs))) := by
    unfold cdScore
    exact div_le_div_of_nonneg_right (hV.cauchy_schwarz_inv hlam g (φ xs))
      (mul_pos (hcost xs).1 (by linarith)).le
  have hc := (hcost xs).1
  have h1P : 0 < 1 + qinv V (φ xs) := by linarith
  have hD : 0 < 4 * cmax * (1 + Lsq / lam) := by positivity
  by_cases hρ : ρ ≤ 0
  · have : cost xs * ρ * qinv V g / (4 * cmax * (1 + Lsq / lam)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le hρ) hQ.le) hD.le
    exact this.trans (div_nonneg hP h1P.le)
  push Not at hρ
  have h : ρ * (qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam))) ≤
      qinv V g * qinv V (φ xs) / (cost xs * (1 + qinv V (φ xs))) :=
    ((mul_le_mul_of_nonneg_left hlow hρ.le).trans (hsel xt)).trans hup
  rw [← mul_div_assoc, div_le_div_iff₀ hD (mul_pos hc h1P)] at h
  rw [div_le_div_iff₀ hD h1P]
  have h2 : qinv V g * (cost xs * ρ * qinv V g * (1 + qinv V (φ xs))) ≤
      qinv V g * (qinv V (φ xs) * (4 * cmax * (1 + Lsq / lam))) := by nlinarith
  exact le_of_mul_le_mul_left h2 hQ

/-- Each query raises `log det V_t` by `log (1 + ‖φ‖²_{V⁻¹}) ≥ ‖φ‖²/(1 + ‖φ‖²) ≥ 0`. -/
lemma log_det_step {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (x : ℕ → X) (t : ℕ) :
    qinv (design lam φ x t) (φ (x t)) / (1 + qinv (design lam φ x t) (φ (x t))) ≤
      Real.log (design lam φ x (t + 1)).det - Real.log (design lam φ x t).det := by
  have hP : 0 ≤ qinv (design lam φ x t) (φ (x t)) :=
    (design_coercive lam φ x t).qinv_nonneg hlam _
  have h3 : Real.log (design lam φ x (t + 1)).det - Real.log (design lam φ x t).det =
      Real.log (1 + qinv (design lam φ x t) (φ (x t))) := by
    rw [design_det_succ hlam, Real.log_mul (design_det_pos hlam φ x t).ne' (by linarith)]
    ring
  rw [h3]
  have h := Real.one_sub_inv_le_log_of_pos
    (show 0 < 1 + qinv (design lam φ x t) (φ (x t)) by linarith)
  have he : qinv (design lam φ x t) (φ (x t)) / (1 + qinv (design lam φ x t) (φ (x t))) =
      1 - (1 + qinv (design lam φ x t) (φ (x t)))⁻¹ := by
    field_simp
    ring
  rw [he]
  exact h

/-- **Weighted finite-sample potential bound.**  Over `τ` steps, suppose at each step either
the weight `ρ t` is nonpositive (nothing is asked of the query), or there is a contrast
`g` with `ε²/(4 β_t²) ≤ ‖g‖²_{V_t⁻¹}` (width lemma `eq:cd-width-lemma`), in the dictionary
span with `ℓ¹` weight at most `2`, of whose best score the query retains the fraction
`ρ t`.  Then
`∑_{t<τ} c_{x_t} ρ_t ≤ 16 c_max (1 + L²/λ) B² / ε² · log (det V_τ / λ^d)`.
(`ρ ≡ 1` is `cd_joint_cost`.) -/
theorem weighted_cost {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax Lsq ε B : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hcmax : 0 < cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hLsq : 0 ≤ Lsq) (hε : 0 < ε) (hB : 0 < B)
    (τ : ℕ) (x : ℕ → X) (β : ℕ → ℝ) (ρ : ℕ → ℝ)
    (hβ : ∀ t < τ, 0 < β t ∧ β t ≤ B)
    (hstep : ∀ t < τ, ρ t ≤ 0 ∨ ∃ (g : n → ℝ) (a : X → ℝ),
      ε ^ 2 / (4 * β t ^ 2) ≤ qinv (design lam φ x t) g ∧
      g = ∑ y, a y • φ y ∧ ∑ y, |a y| ≤ 2 ∧
      ∀ y, ρ t * cdScore (design lam φ x t) φ cost g y ≤
        cdScore (design lam φ x t) φ cost g (x t)) :
    ∑ t ∈ range τ, cost (x t) * ρ t ≤
      16 * cmax * (1 + Lsq / lam) * B ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) := by
  have hK : 0 < 1 + Lsq / lam := by positivity
  set κ := ε ^ 2 / (16 * cmax * (1 + Lsq / lam) * B ^ 2) with hκ
  have hκpos : 0 < κ := by positivity
  have hstep' : ∀ t ∈ range τ, cost (x t) * ρ t * κ ≤
      Real.log (design lam φ x (t + 1)).det - Real.log (design lam φ x t).det := by
    intro t ht
    have ht' : t < τ := mem_range.mp ht
    have hVt := design_coercive lam φ x t
    have hP : 0 ≤ qinv (design lam φ x t) (φ (x t)) := hVt.qinv_nonneg hlam _
    have h2 := log_det_step hlam φ x t
    have h0 : 0 ≤ qinv (design lam φ x t) (φ (x t)) /
        (1 + qinv (design lam φ x t) (φ (x t))) := div_nonneg hP (by linarith)
    rcases hstep t ht' with hρ | ⟨g, a, hw, hga, ha, hsel⟩
    · have : cost (x t) * ρ t * κ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hcost (x t)).1.le hρ) hκpos.le
      linarith
    · by_cases hρ : ρ t ≤ 0
      · have : cost (x t) * ρ t * κ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (hcost (x t)).1.le hρ) hκpos.le
        linarith
      push Not at hρ
      have hβt := hβ t ht'
      have hQpos : 0 < qinv (design lam φ x t) g :=
        lt_of_lt_of_le (by have := hβt.1; positivity) hw
      have h1 := gate_step hVt hlam φ cost hcost hφ g a hga ha hQpos (x t) hsel
      have h4 : κ ≤ qinv (design lam φ x t) g / (4 * cmax * (1 + Lsq / lam)) := by
        have h5 : ε ^ 2 / (4 * B ^ 2) ≤ ε ^ 2 / (4 * β t ^ 2) := by
          have hb : β t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hβt.1.le hβt.2 2
          have hbpos : 0 < 4 * β t ^ 2 := by have := hβt.1; positivity
          exact div_le_div_of_nonneg_left (by positivity) hbpos (by linarith)
        have h6 : κ = ε ^ 2 / (4 * B ^ 2) / (4 * cmax * (1 + Lsq / lam)) := by
          rw [hκ, div_div]
          congr 1
          ring
        rw [h6]
        exact div_le_div_of_nonneg_right (h5.trans hw) (by positivity)
      have h7 : cost (x t) * ρ t * κ ≤
          cost (x t) * ρ t * qinv (design lam φ x t) g / (4 * cmax * (1 + Lsq / lam)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (hcost (x t)).1.le hρ.le)
      exact (h7.trans h1).trans h2
  have hsum : (∑ t ∈ range τ, cost (x t) * ρ t) * κ ≤
      Real.log (design lam φ x τ).det - Real.log (design lam φ x 0).det := by
    rw [sum_mul, ← sum_range_sub (fun t => Real.log (design lam φ x t).det) τ]
    exact sum_le_sum hstep'
  have hlog : Real.log (design lam φ x τ).det - Real.log (design lam φ x 0).det =
      Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) := by
    rw [design_det_zero, Real.log_div (design_det_pos hlam φ x τ).ne' (by positivity)]
  rw [hlog] at hsum
  have hfin : ∑ t ∈ range τ, cost (x t) * ρ t ≤
      Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) / κ :=
    (le_div_iff₀ hκpos).mpr hsum
  refine hfin.trans (le_of_eq ?_)
  rw [hκ]
  field_simp

end Engine

/-! ### Counting and growth lemmas -/

lemma le_mul_card_dvd (q : ℕ) (hq : 1 ≤ q) :
    ∀ T : ℕ, T ≤ q * ((range T).filter (fun t => q ∣ t)).card
  | 0 => by simp
  | T + 1 => by
    have ih := le_mul_card_dvd q hq T
    rw [range_add_one, filter_insert]
    by_cases hd : q ∣ T
    · simp only [hd, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), Nat.mul_succ]
      omega
    · simp only [hd, ↓reduceIte]
      have hne : T ≠ q * ((range T).filter (fun t => q ∣ t)).card := fun h =>
        hd (h ▸ Dvd.intro _ rfl)
      omega

/-- Among the first `T` steps, the steps not divisible by `q` are at most `q - 1` times as
many as those divisible by `q` (every block of `q` steps starts with a multiple). -/
lemma card_not_dvd_le (q : ℕ) (hq : 1 ≤ q) (T : ℕ) :
    (((range T).filter (fun t => ¬ q ∣ t)).card : ℝ) ≤
      ((q : ℝ) - 1) * ((range T).filter (fun t => q ∣ t)).card := by
  have h1 := le_mul_card_dvd q hq T
  have h2 := card_filter_add_card_filter_not (s := range T) (fun t => q ∣ t)
  rw [card_range] at h2
  have h3 : ((T : ℕ) : ℝ) ≤ (q : ℝ) * ((range T).filter (fun t => q ∣ t)).card := by
    exact_mod_cast h1
  have h4 : (((range T).filter (fun t => q ∣ t)).card : ℝ) +
      ((range T).filter (fun t => ¬ q ∣ t)).card = T := by exact_mod_cast h2
  linarith

/-- If `liminf β_t² log t / t = 0` (frequently form), then for every additive constant
`C0` and all `K, d, c ≥ 0`, `c_min > 0`, the termination inequality
`C0 + K β_{T-1}² · d log (1 + T c) < c_min T` holds for some `T`. -/
lemma growth_large {β : ℕ → ℝ} {K d c cmin : ℝ} (C0 : ℝ) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hcmin : 0 < cmin)
    (h : ∀ C : ℝ, 0 < C → ∃ᶠ t : ℕ in atTop, β t ^ 2 * Real.log t / t < C) :
    ∃ T : ℕ, C0 + K * β (T - 1) ^ 2 * (d * Real.log (1 + T * c)) < cmin * T := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1c : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.log (1 + c) / Real.log 2 + 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; have := div_nonneg hl1c hl2.le; linarith
  have hM : 0 ≤ K * d * κ := mul_nonneg (mul_nonneg hK hd) hκ0
  have hC : 0 < cmin / (2 * (K * d * κ + 1)) := by positivity
  obtain ⟨t, ht, ht2, htN⟩ := ((h _ hC).and_eventually
    ((eventually_ge_atTop 2).and (eventually_ge_atTop ⌈2 * C0 / cmin⌉₊))).exists
  refine ⟨t + 1, ?_⟩
  rw [Nat.add_sub_cancel]
  push_cast
  have ht2' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have htpos : (0 : ℝ) < t := by linarith
  have hC0 : C0 ≤ cmin * t / 2 := by
    have h1 : 2 * C0 / cmin ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast htN)
    rw [div_le_iff₀ hcmin] at h1
    linarith
  have hlog2 : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) ht2'
  have hlt : 0 < Real.log (t : ℝ) := hl2.trans_le hlog2
  have hA : Real.log (1 + ((t : ℝ) + 1) * c) ≤ κ * Real.log (t : ℝ) := by
    have h0 : 0 < 1 + ((t : ℝ) + 1) * c := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ t + 1) hc; linarith
    have h1 : Real.log (1 + ((t : ℝ) + 1) * c) ≤ Real.log ((1 + c) * (t : ℝ) ^ 2) :=
      Real.log_le_log h0 (by nlinarith)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
    have h2 : Real.log (1 + c) ≤ Real.log (1 + c) / Real.log 2 * Real.log (t : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlog2 hl1c
    rw [hκ]
    push_cast at h1
    nlinarith
  have hQ : 0 ≤ β t ^ 2 := sq_nonneg _
  rw [div_lt_iff₀ htpos] at ht
  have h5 : K * β t ^ 2 * (d * Real.log (1 + ((t : ℝ) + 1) * c)) ≤
      K * d * κ * (β t ^ 2 * Real.log (t : ℝ)) := by
    calc K * β t ^ 2 * (d * Real.log (1 + ((t : ℝ) + 1) * c))
        ≤ K * β t ^ 2 * (d * (κ * Real.log (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hd) (mul_nonneg hK hQ)
      _ = K * d * κ * (β t ^ 2 * Real.log (t : ℝ)) := by ring
  have h6 : K * d * κ * (β t ^ 2 * Real.log (t : ℝ)) ≤
      K * d * κ * (cmin / (2 * (K * d * κ + 1)) * t) :=
    mul_le_mul_of_nonneg_left ht.le hM
  have h7 : K * d * κ * (cmin / (2 * (K * d * κ + 1)) * t) ≤ cmin * t / 2 := by
    have e : K * d * κ * (cmin / (2 * (K * d * κ + 1)) * t) =
        cmin * t / 2 * (K * d * κ / (K * d * κ + 1)) := by
      field_simp
    rw [e]
    have h8 : K * d * κ / (K * d * κ + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h9 : 0 ≤ cmin * t / 2 := by positivity
    nlinarith
  nlinarith

/-! ### Runs: reference contrast, periodic safeguard, progress gates -/

section Runs

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [Fintype X] [DecidableEq X]
  {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] {A : Type*}

/-- **The safeguarded active contrast `g_t` of Algorithm `alg:cd-joint`** (`eq:safeguard`)
at one step, without any requirement on the query: there are a globally optimistic
terminal `yopt`, a root `b` retaining it, the worst outside challenger `z` and its
minimising inside mixture `p`, and `g` is the dual contrast `g_{z,p}` while
`g_{z,p}ᵀ m ≤ ε/2` and the direct contrast `φ_z - φ_yopt` otherwise. -/
def CDRef (V : Matrix n n ℝ) (m : n → ℝ) (β ε : ℝ) (φ : X → n → ℝ)
    (ι : Z → X) (supp : A → Finset Z) (g : n → ℝ) : Prop :=
  ∃ (yopt : Z) (b : A) (z : Z) (p : supp b → ℝ),
    (∀ y, φ (ι y) ⬝ᵥ m + β * Real.sqrt (qinv V (φ (ι y))) ≤
      φ (ι yopt) ⬝ᵥ m + β * Real.sqrt (qinv V (φ (ι yopt)))) ∧
    yopt ∈ supp b ∧ z ∉ supp b ∧ p ∈ simplex (supp b) ∧
    (∀ q ∈ simplex (supp b), cdObj V (fun z => φ (ι z)) m β (supp b) z p ≤
      cdObj V (fun z => φ (ι z)) m β (supp b) z q) ∧
    (∀ z', z' ∉ supp b → ∃ q ∈ simplex (supp b),
      cdObj V (fun z => φ (ι z)) m β (supp b) z' q ≤
        cdObj V (fun z => φ (ι z)) m β (supp b) z p) ∧
    g = cdSafeguard ε m (cdContrast (fun z => φ (ι z)) (supp b) z p)
      (φ (ι z) - φ (ι yopt))

omit [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Nonempty Z] in
/-- A `CDStep` is a reference contrast together with maximisation of its score. -/
lemma cdStep_iff [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) (m : n → ℝ) (β ε : ℝ)
    (φ : X → n → ℝ) (cost : X → ℝ) (ι : Z → X) (supp : A → Finset Z) (x : X) :
    CDStep V m β ε φ cost ι supp x ↔ ∃ g, CDRef V m β ε φ ι supp g ∧
      ∀ x', cdScore V φ cost g x' ≤ cdScore V φ cost g x := by
  constructor
  · rintro ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨_, ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, rfl⟩, h7⟩
  · rintro ⟨g, ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, rfl⟩, h7⟩
    exact ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, h7⟩

omit [Fintype Z] [Nonempty Z] in
/-- **Width and dictionary representation of the reference contrast** at an uncertified
step (`eq:cd-width-lemma`). -/
theorem cdRef_spec {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    {m : n → ℝ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) (φ : X → n → ℝ)
    (ι : Z → X) (supp : A → Finset Z) {g : n → ℝ}
    (hunc : ∀ a, ¬ cdDualCert V (fun z => φ (ι z)) m β ε (supp a))
    (hstep : CDRef V m β ε φ ι supp g) :
    ε ^ 2 / (4 * β ^ 2) < qinv V g ∧
      ∃ a : X → ℝ, g = ∑ y, a y • φ y ∧ ∑ y, |a y| ≤ 2 := by
  obtain ⟨yopt, b, z, p, hopt, hyb, hzb, hp, hmin, hmax, rfl⟩ := hstep
  have hD : ε < cdObj V (fun z => φ (ι z)) m β (supp b) z p := by
    have h := hunc b
    unfold cdDualCert at h
    push Not at h
    obtain ⟨z', hz', hall⟩ := h hε
    obtain ⟨q, hq, hle⟩ := hmax z' hz'
    exact (hall q hq).trans_le hle
  have hsum1 : ∑ y : supp b, (if (y : Z) = yopt then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_coe_sort (supp b) (fun y => if y = yopt then (1 : ℝ) else 0)]
    simp [hyb]
  have hpv : (fun y : supp b => if (y : Z) = yopt then (1 : ℝ) else 0) ∈ simplex (supp b) :=
    ⟨fun y => by dsimp only; split_ifs <;> norm_num, hsum1⟩
  have hcv : cdContrast (fun z => φ (ι z)) (supp b) z
      (fun y : supp b => if (y : Z) = yopt then (1 : ℝ) else 0) = φ (ι z) - φ (ι yopt) := by
    unfold cdContrast
    congr 1
    rw [Finset.sum_coe_sort (supp b)
      (fun y => (if y = yopt then (1 : ℝ) else 0) • φ (ι y))]
    simp [hyb]
  by_cases hc : cdContrast (fun z => φ (ι z)) (supp b) z p ⬝ᵥ m ≤ ε / 2
  · have e : cdSafeguard ε m (cdContrast (fun z => φ (ι z)) (supp b) z p)
        (φ (ι z) - φ (ι yopt)) = cdContrast (fun z => φ (ι z)) (supp b) z p := by
      simp [cdSafeguard, hc]
    rw [e]
    exact ⟨cd_width hV hlam hε hβ m _ hD (Or.inl hc), contrast_dict φ ι (supp b) z p hp⟩
  · have e : cdSafeguard ε m (cdContrast (fun z => φ (ι z)) (supp b) z p)
        (φ (ι z) - φ (ι yopt)) = φ (ι z) - φ (ι yopt) := by
      simp [cdSafeguard, hc]
    rw [e]
    refine ⟨cd_width hV hlam hε hβ m _ ?_ (Or.inr ⟨φ (ι z), φ (ι yopt), rfl, hopt z⟩), ?_⟩
    · have h := hmin _ hpv
      unfold cdObj at h hD
      rw [hcv] at h
      linarith
    · rw [← hcv]
      exact contrast_dict φ ι (supp b) z _ hpv

/-- The right-hand side of `eq:t4-bound` at horizon `T`:
`16 c_max (1 + L_φ²/λ) β_{T-1}² / ε² · log (det V_T / λ^d)`. -/
noncomputable def t4Bound (lam : ℝ) (φ : X → n → ℝ) (cmax Lsq ε : ℝ) (x : ℕ → X)
    (β : ℕ → ℝ) (T : ℕ) : ℝ :=
  16 * cmax * (1 + Lsq / lam) * β (T - 1) ^ 2 / ε ^ 2 *
    Real.log ((design lam φ x T).det / lam ^ Fintype.card n)

omit [DecidableEq X] in
lemma t4Bound_nonneg {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) {cmax Lsq ε : ℝ}
    (hcmax : 0 ≤ cmax) (hLsq : 0 ≤ Lsq) (x : ℕ → X) (β : ℕ → ℝ) (T : ℕ) :
    0 ≤ t4Bound lam φ cmax Lsq ε x β T := by
  unfold t4Bound
  have h1 : (1 : ℝ) ≤ (design lam φ x T).det / lam ^ Fintype.card n := by
    rw [le_div_iff₀ (pow_pos hlam _), one_mul, ← design_det_zero lam φ x]
    exact design_det_mono hlam φ x (Nat.zero_le T)
  have h2 := Real.log_nonneg h1
  have h3 : 0 ≤ 1 + Lsq / lam := by have := div_nonneg hLsq hlam.le; linarith
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcmax) h3)
    (sq_nonneg _)) (sq_nonneg _)) h2

/-- The relative contrast-information ratio
`ρ_t(x) = α_t^CD(x) / max_{x'} α_t^CD(x')` of Section `app:adaptive-smooth-cd`. -/
noncomputable def cdRho (V : Matrix n n ℝ) (φ : X → n → ℝ) (cost : X → ℝ) (g : n → ℝ)
    (x : X) : ℝ :=
  cdScore V φ cost g x / ⨆ y, cdScore V φ cost g y

omit [DecidableEq X] in
lemma cdRho_mul_le {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) (hcost : ∀ x, 0 < cost x) (g : n → ℝ) (x y : X) :
    cdRho V φ cost g x * cdScore V φ cost g y ≤ cdScore V φ cost g x := by
  have hy : cdScore V φ cost g y ≤ ⨆ y, cdScore V φ cost g y :=
    le_ciSup (Finite.bddAbove_range _) y
  have hy0 := cdScore_nonneg hV hlam φ cost hcost g y
  have hx0 := cdScore_nonneg hV hlam φ cost hcost g x
  unfold cdRho
  rcases (hy0.trans hy).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, zero_mul]; exact hx0
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left hy hx0

/-- **Prefix bound for the periodic safeguard (`thm:ma-safe-termination`,
`eq:ma-safe-bound`).**  If no step before `T` is certified and every step `t < T` with
`q ∣ t` is a safeguarded CD-Joint step (`CDStep`), the other queries being arbitrary, then
`∑_{t<T} c_{x_t} ≤ (1 + (q - 1) c_max / c_min) · 16 c_max (1 + L²/λ) β_{T-1}² / ε² ·
log (det V_T / λ^d)`. -/
theorem ma_safe_prefix {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax cmin Lsq ε : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hcmin : 0 < cmin)
    (hcminle : ∀ x, cmin ≤ cost x)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (ι : Z → X) (supp : A → Finset Z)
    (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ) (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (q : ℕ) (hq : 1 ≤ q) (T : ℕ)
    (hunc : ∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t)
    (hrun : ∀ t < T, q ∣ t →
      CDStep (design lam φ x t) (m t) (β t) ε φ cost ι supp (x t)) :
    ∑ t ∈ range T, cost (x t) ≤
      (1 + ((q : ℝ) - 1) * cmax / cmin) * t4Bound lam φ cmax Lsq ε x β T := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  -- the mandatory steps
  have hW : ∑ t ∈ range T, cost (x t) * (if q ∣ t then (1 : ℝ) else 0) ≤
      t4Bound lam φ cmax Lsq ε x β T := by
    refine weighted_cost hlam φ cost hcost hcmax hφ hLsq hε (hβpos (T - 1)) T x β _
      (fun t ht => ⟨hβpos t, hβmono (by omega)⟩) (fun t ht => ?_)
    by_cases hd : q ∣ t
    · right
      obtain ⟨g, hg, hsel⟩ := (cdStep_iff _ _ _ _ _ _ _ _ _).mp (hrun t ht hd)
      obtain ⟨hw, a, hga, ha⟩ := cdRef_spec (design_coercive lam φ x t) hlam (hβpos t) hε.le
        φ ι supp (fun a ha => hunc t ht ⟨a, ha⟩) hg
      refine ⟨g, a, hw.le, hga, ha, fun y => ?_⟩
      simpa [hd] using hsel y
    · left
      simp [hd]
  have hWeq : ∑ t ∈ range T, cost (x t) * (if q ∣ t then (1 : ℝ) else 0) =
      ∑ t ∈ (range T).filter (fun t => q ∣ t), cost (x t) := by
    rw [sum_filter]
    exact sum_congr rfl (fun t _ => by split_ifs <;> simp)
  rw [hWeq] at hW
  have hsplit := sum_filter_add_sum_filter_not (range T) (fun t => q ∣ t)
    (fun t => cost (x t))
  have hN1 : cmin * ((range T).filter (fun t => q ∣ t)).card ≤
      ∑ t ∈ (range T).filter (fun t => q ∣ t), cost (x t) := by
    have h := Finset.card_nsmul_le_sum ((range T).filter (fun t => q ∣ t))
      (fun t => cost (x t)) cmin (fun t _ => hcminle (x t))
    rw [nsmul_eq_mul] at h
    linarith [mul_comm cmin (((range T).filter (fun t => q ∣ t)).card : ℝ)]
  have hN0 : ∑ t ∈ (range T).filter (fun t => ¬ q ∣ t), cost (x t) ≤
      ((range T).filter (fun t => ¬ q ∣ t)).card * cmax := by
    have h := Finset.sum_le_card_nsmul ((range T).filter (fun t => ¬ q ∣ t))
      (fun t => cost (x t)) cmax (fun t _ => (hcost (x t)).2)
    rwa [nsmul_eq_mul] at h
  have hcnt := card_not_dvd_le q hq T
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1 : ∑ t ∈ (range T).filter (fun t => ¬ q ∣ t), cost (x t) ≤
      ((q : ℝ) - 1) * cmax / cmin *
        ∑ t ∈ (range T).filter (fun t => q ∣ t), cost (x t) := by
    calc ∑ t ∈ (range T).filter (fun t => ¬ q ∣ t), cost (x t)
        ≤ ((range T).filter (fun t => ¬ q ∣ t)).card * cmax := hN0
      _ ≤ ((q : ℝ) - 1) * ((range T).filter (fun t => q ∣ t)).card * cmax :=
          mul_le_mul_of_nonneg_right hcnt hcmax.le
      _ = ((q : ℝ) - 1) * cmax / cmin * (cmin * ((range T).filter (fun t => q ∣ t)).card) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hN1 (by positivity)
  have hfac : 0 ≤ ((q : ℝ) - 1) * cmax / cmin := by positivity
  calc ∑ t ∈ range T, cost (x t)
      = ∑ t ∈ (range T).filter (fun t => q ∣ t), cost (x t) +
          ∑ t ∈ (range T).filter (fun t => ¬ q ∣ t), cost (x t) := hsplit.symm
    _ ≤ (1 + ((q : ℝ) - 1) * cmax / cmin) *
          ∑ t ∈ (range T).filter (fun t => q ∣ t), cost (x t) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (by linarith)

/-- **Prefix bound for the accumulated-progress credit gate (`thm:adaptive-smooth-cd`(b),
`eq:credit-gate-bound`).**  If no step before `T` is certified and at every step `t < T`
the query is admissible for the credit gate `eq:credit-gate` relative to the safeguarded
contrast `g_t` (`CDRef`) — `B_t + c_{x_t} (ρ_t(x_t) - γ) ≥ 0` and
`B_{t+1} = min (B_max, B_t + c_{x_t} (ρ_t(x_t) - γ))` — then
`∑_{t<T} c_{x_t} ≤ B_0/γ + 16 c_max (1 + L²/λ) β_{T-1}² / (γ ε²) · log (det V_T / λ^d)`. -/
theorem credit_gate_prefix {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax Lsq ε γ Bmax : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : 0 < γ) (hBmax : 0 ≤ Bmax)
    (ι : Z → X) (supp : A → Finset Z)
    (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ) (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (Bc : ℕ → ℝ) (hB0 : 0 ≤ Bc 0) (T : ℕ)
    (hunc : ∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t)
    (hrun : ∀ t < T, ∃ g, CDRef (design lam φ x t) (m t) (β t) ε φ ι supp g ∧
      0 ≤ Bc t + cost (x t) * (cdRho (design lam φ x t) φ cost g (x t) - γ) ∧
      Bc (t + 1) = min Bmax
        (Bc t + cost (x t) * (cdRho (design lam φ x t) φ cost g (x t) - γ))) :
    ∑ t ∈ range T, cost (x t) ≤
      Bc 0 / γ + 1 / γ * t4Bound lam φ cmax Lsq ε x β T := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  choose! g hg using hrun
  have hW : ∑ t ∈ range T, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) ≤
      t4Bound lam φ cmax Lsq ε x β T := by
    refine weighted_cost hlam φ cost hcost hcmax hφ hLsq hε (hβpos (T - 1)) T x β _
      (fun t ht => ⟨hβpos t, hβmono (by omega)⟩) (fun t ht => Or.inr ?_)
    obtain ⟨hw, a, hga, ha⟩ := cdRef_spec (design_coercive lam φ x t) hlam (hβpos t) hε.le
      φ ι supp (fun a ha => hunc t ht ⟨a, ha⟩) (hg t ht).1
    exact ⟨g t, a, hw.le, hga, ha, fun y =>
      cdRho_mul_le (design_coercive lam φ x t) hlam φ cost (fun x => (hcost x).1) _ _ _⟩
  -- credit accounting
  have hcred : ∀ s, s ≤ T → 0 ≤ Bc s ∧ Bc s ≤ Bc 0 +
      ∑ t ∈ range s, cost (x t) * (cdRho (design lam φ x t) φ cost (g t) (x t) - γ) := by
    intro s
    induction s with
    | zero => intro _; simp [hB0]
    | succ s ih =>
      intro hs
      obtain ⟨-, hadm, hupd⟩ := hg s (by omega)
      have ih' := (ih (by omega)).2
      rw [sum_range_succ, hupd]
      exact ⟨le_min hBmax hadm, (min_le_right _ _).trans (by linarith)⟩
  have h := hcred T le_rfl
  have hexp : ∑ t ∈ range T, cost (x t) *
      (cdRho (design lam φ x t) φ cost (g t) (x t) - γ) =
      ∑ t ∈ range T, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) -
        γ * ∑ t ∈ range T, cost (x t) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => by ring)
  rw [hexp] at h
  have h2 : γ * ∑ t ∈ range T, cost (x t) ≤ Bc 0 + t4Bound lam φ cmax Lsq ε x β T := by
    linarith [h.1, h.2]
  have e : Bc 0 / γ + 1 / γ * t4Bound lam φ cmax Lsq ε x β T =
      (Bc 0 + t4Bound lam φ cmax Lsq ε x β T) / γ := by ring
  rw [e, le_div_iff₀ hγ]
  linarith

end Runs

/-! ### Termination and the statements at the stopping time -/

section Finish

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [Fintype X] [DecidableEq X]
  {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] {A : Type*}

/-- **From a prefix cost bound to the statement at the stopping time.**  Suppose every
uncertified prefix of length `T` costs at most `C0 + Γ · (eq:t4-bound at T)`, costs are at
least `c_min > 0`, and `liminf β_t² log t / t = 0`.  Then the stopping test passes at some
time; at the first such time `τ = cdStop` the cost bound holds, and every action passing
the test at `τ` is `ε`-optimal for every parameter in the confidence ellipsoid at `τ`. -/
theorem finish_of_prefix [Nonempty n] {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ)
    (cost : X → ℝ) {cmax cmin Lsq ε : ℝ} (hcmax : 0 ≤ cmax) (hcmin : 0 < cmin)
    (hcminle : ∀ x, cmin ≤ cost x) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hLsq : 0 ≤ Lsq)
    (ι : Z → X) (supp : A → Finset Z) (hne : ∀ a, (supp a).Nonempty) (x : ℕ → X)
    (m : ℕ → n → ℝ) (β : ℕ → ℝ) (hβpos : ∀ t, 0 < β t) {C0 Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hprefix : ∀ T, (∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t) →
      ∑ t ∈ range T, cost (x t) ≤ C0 + Γ * t4Bound lam φ cmax Lsq ε x β T)
    (hfreq : ∀ C : ℝ, 0 < C → ∃ᶠ t : ℕ in atTop, β t ^ 2 * Real.log t / t < C) :
    CDCertified lam φ ι supp ε x m β (cdStop lam φ ι supp ε x m β) ∧
    ∑ t ∈ range (cdStop lam φ ι supp ε x m β), cost (x t) ≤
      C0 + Γ * t4Bound lam φ cmax Lsq ε x β (cdStop lam φ ι supp ε x m β) ∧
    ∀ (r : A) (θs : n → ℝ),
      cdDualCert (design lam φ x (cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
        (m (cdStop lam φ ι supp ε x m β)) (β (cdStop lam φ ι supp ε x m β)) ε (supp r) →
      (θs - m (cdStop lam φ ι supp ε x m β)) ⬝ᵥ
          design lam φ x (cdStop lam φ ι supp ε x m β) *ᵥ
            (θs - m (cdStop lam φ ι supp ε x m β)) ≤
        β (cdStop lam φ ι supp ε x m β) ^ 2 →
      regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε := by
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : 0 ≤ 1 + Lsq / lam := by have := div_nonneg hLsq hlam.le; linarith
  have hK : 0 ≤ 16 * cmax * (1 + Lsq / lam) / ε ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcmax) h1) (sq_nonneg _)
  have hex : ∃ t, CDCertified lam φ ι supp ε x m β t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT⟩ := growth_large (β := β) (K := Γ * (16 * cmax * (1 + Lsq / lam) / ε ^ 2))
      (d := Fintype.card n) (c := Lsq / (Fintype.card n * lam)) C0 (mul_nonneg hΓ hK) hd.le
      (div_nonneg hLsq (by positivity)) hcmin hfreq
    have hpre := hprefix T (fun t _ => hcon t)
    have hlog := log_design_det_le hlam hLsq φ hφ x T
    rw [mul_div_assoc] at hlog
    have hsum : cmin * T ≤ ∑ t ∈ range T, cost (x t) := by
      have h := Finset.card_nsmul_le_sum (range T) (fun t => cost (x t)) cmin
        (fun t _ => hcminle (x t))
      rw [card_range, nsmul_eq_mul] at h
      linarith [mul_comm cmin (T : ℝ)]
    have hb : Γ * t4Bound lam φ cmax Lsq ε x β T ≤
        Γ * (16 * cmax * (1 + Lsq / lam) / ε ^ 2) * β (T - 1) ^ 2 *
          ((Fintype.card n : ℝ) * Real.log (1 + T * (Lsq / (Fintype.card n * lam)))) := by
      have e : Γ * t4Bound lam φ cmax Lsq ε x β T =
          Γ * (16 * cmax * (1 + Lsq / lam) / ε ^ 2) * β (T - 1) ^ 2 *
            Real.log ((design lam φ x T).det / lam ^ Fintype.card n) := by
        unfold t4Bound; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hlog
        (mul_nonneg (mul_nonneg hΓ hK) (sq_nonneg _))
    linarith
  refine ⟨Nat.sInf_mem (show Set.Nonempty {t | CDCertified lam φ ι supp ε x m β t} from hex),
    hprefix _ (fun t ht hc => absurd
      (Nat.sInf_le (show t ∈ {t | CDCertified lam φ ι supp ε x m β t} from hc))
      (not_le.mpr ht)), fun r θs hcert hcov => ?_⟩
  exact (cdDualCert_iff (design_coercive lam φ x _) hlam (hne r) (hβpos _).le _ _).mp hcert
    θs hcov

/-- **An infinite run of `MA-CD-Joint-Safe`** (Algorithm `alg:ma-cd-joint`, as used in
`thm:ma-safe-termination`): at every uncertified time `t ≡ 0 (mod q)` the query follows the
safeguarded CD-Joint rule `CDStep`; at all other times the query is arbitrary. -/
def MASafeRun (q : ℕ) (lam : ℝ) (φ : X → n → ℝ) (cost : X → ℝ) (ι : Z → X)
    (supp : A → Finset Z) (ε : ℝ) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ t, ¬ CDCertified lam φ ι supp ε x m β t → q ∣ t →
    CDStep (design lam φ x t) (m t) (β t) ε φ cost ι supp (x t)

/-- A run of safeguarded CD-Joint is a run of `MA-CD-Joint-Safe` for every `q`
(so `MASafeRun` is satisfiable, by `cdPolicy_exists`). -/
lemma maSafeRun_of_cdRun (q : ℕ) {lam : ℝ} {φ : X → n → ℝ} {cost : X → ℝ} {ι : Z → X}
    {supp : A → Finset Z} {ε : ℝ} {x : ℕ → X} {m : ℕ → n → ℝ} {β : ℕ → ℝ}
    (h : CDRun lam φ cost ι supp ε x m β) : MASafeRun q lam φ cost ι supp ε x m β :=
  fun t ht _ => h t ht

/-- **Theorem `thm:ma-safe-termination` (finite-sample cost of `MA-CD-Joint-Safe`).**

Fixed-feature model of `thm:t4-finite-sample`: features `φ x` with `‖φ x‖² ≤ Lsq`, costs
`0 < c_min ≤ cost x ≤ c_max`, terminals in the dictionary (`ι`), estimate `m t` and a
positive nondecreasing radius `β t` with `liminf β_t² log t / t = 0`.  For an infinite run
of `MA-CD-Joint-Safe` with any period `q ≥ 1` (`MASafeRun`):

* the stopping test passes at the stopping time `τ = cdStop` (the procedure returns);
* the cumulative cost satisfies `eq:ma-safe-bound`:
  `∑_{t<τ} c_{x_t} ≤ (1 + (q - 1) c_max/c_min) · 16 c_max (1 + L²/λ) β_{τ-1}²/ε² ·
  log (det V_τ/λ^d)`;
* every action passing the test at `τ` (in particular the returned one) is `ε`-optimal for
  every parameter in the confidence ellipsoid at time `τ` (the coverage event). -/
theorem ma_safe_termination [Nonempty n] {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ)
    (cost : X → ℝ) {cmax cmin Lsq ε : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hcmin : 0 < cmin) (hcminle : ∀ x, cmin ≤ cost x)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (ι : Z → X) (supp : A → Finset Z)
    (hne : ∀ a, (supp a).Nonempty) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t : ℕ => ((β t ^ 2 * Real.log t / t : ℝ) : EReal))
      atTop = 0)
    (q : ℕ) (hq : 1 ≤ q) (hrun : MASafeRun q lam φ cost ι supp ε x m β) :
    CDCertified lam φ ι supp ε x m β (cdStop lam φ ι supp ε x m β) ∧
    ∑ t ∈ range (cdStop lam φ ι supp ε x m β), cost (x t) ≤
      (1 + ((q : ℝ) - 1) * cmax / cmin) *
        (16 * cmax * (1 + Lsq / lam) * β (cdStop lam φ ι supp ε x m β - 1) ^ 2 / ε ^ 2 *
          Real.log ((design lam φ x (cdStop lam φ ι supp ε x m β)).det /
            lam ^ Fintype.card n)) ∧
    ∀ (r : A) (θs : n → ℝ),
      cdDualCert (design lam φ x (cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
        (m (cdStop lam φ ι supp ε x m β)) (β (cdStop lam φ ι supp ε x m β)) ε (supp r) →
      (θs - m (cdStop lam φ ι supp ε x m β)) ⬝ᵥ
          design lam φ x (cdStop lam φ ι supp ε x m β) *ᵥ
            (θs - m (cdStop lam φ ι supp ε x m β)) ≤
        β (cdStop lam φ ι supp ε x m β) ^ 2 →
      regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΓ : 0 ≤ 1 + ((q : ℝ) - 1) * cmax / cmin := by positivity
  have h := finish_of_prefix (C0 := 0) hlam φ cost hcmax.le hcmin hcminle hφ hLsq ι supp hne
    x m β hβpos hΓ
    (fun T hT => by
      rw [zero_add]
      exact ma_safe_prefix hlam φ cost hcost hcmin hcminle hφ hε ι supp x m β hβpos hβmono
        q hq T hT (fun t ht hd => hrun t (hT t ht) hd))
    ((liminf_ereal_eq_zero_iff (u := fun t : ℕ => β t ^ 2 * Real.log t / t)
      (radius_ratio_nonneg β)).mp hliminf)
  simpa only [zero_add, t4Bound] using h

/-- **`thm:ma-safe-termination`, last sentence.**  With unit costs and `q = 2` the number
of queries of `MA-CD-Joint-Safe` is at most twice the bound `eq:t4-bound` of safeguarded
CD-Joint. -/
theorem ma_safe_unit_cost [Nonempty n] {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ)
    {Lsq ε : ℝ} (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (ι : Z → X) (supp : A → Finset Z)
    (hne : ∀ a, (supp a).Nonempty) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t : ℕ => ((β t ^ 2 * Real.log t / t : ℝ) : EReal))
      atTop = 0)
    (hrun : MASafeRun 2 lam φ (fun _ => 1) ι supp ε x m β) :
    (cdStop lam φ ι supp ε x m β : ℝ) ≤
      2 * (16 * 1 * (1 + Lsq / lam) * β (cdStop lam φ ι supp ε x m β - 1) ^ 2 / ε ^ 2 *
          Real.log ((design lam φ x (cdStop lam φ ι supp ε x m β)).det /
            lam ^ Fintype.card n)) := by
  have h := (ma_safe_termination (cmax := 1) (cmin := 1) hlam φ (fun _ => (1 : ℝ))
    (fun _ => ⟨one_pos, le_rfl⟩) one_pos (fun _ => le_rfl) hφ hε ι supp hne x m β hβpos
    hβmono hliminf 2 (by norm_num) hrun).2.1
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **A run under the accumulated-progress credit gate** (`eq:credit-gate`) with progress
parameter `γ`, cap `B_max` and credit sequence `Bc` (`Bc 0 = B_0`): at every uncertified
time the query `x t` is admissible, `B_t + c_{x_t} (ρ_t(x_t) - γ) ≥ 0`, relative to the
safeguarded contrast `g_t` of `eq:safeguard` (`CDRef`), and the credit is updated by
`B_{t+1} = min (B_max, B_t + c_{x_t} (ρ_t(x_t) - γ))`.  Which admissible query is chosen
(the auxiliary score `α^aux`) is unconstrained. -/
def CreditGateRun (γ Bmax : ℝ) (Bc : ℕ → ℝ) (lam : ℝ) (φ : X → n → ℝ) (cost : X → ℝ)
    (ι : Z → X) (supp : A → Finset Z) (ε : ℝ) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ) :
    Prop :=
  ∀ t, ¬ CDCertified lam φ ι supp ε x m β t →
    ∃ g, CDRef (design lam φ x t) (m t) (β t) ε φ ι supp g ∧
      0 ≤ Bc t + cost (x t) * (cdRho (design lam φ x t) φ cost g (x t) - γ) ∧
      Bc (t + 1) = min Bmax
        (Bc t + cost (x t) * (cdRho (design lam φ x t) φ cost g (x t) - γ))

/-- **A run under the hard `γ`-progress gate** `𝒳_t^γ = {x : ρ_t(x) ≥ γ}`: at every
uncertified time the query retains at least the fraction `γ` of the best contrast score of
the safeguarded contrast. -/
def HardGateRun (γ : ℝ) (lam : ℝ) (φ : X → n → ℝ) (cost : X → ℝ)
    (ι : Z → X) (supp : A → Finset Z) (ε : ℝ) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ) :
    Prop :=
  ∀ t, ¬ CDCertified lam φ ι supp ε x m β t →
    ∃ g, CDRef (design lam φ x t) (m t) (β t) ε φ ι supp g ∧
      γ ≤ cdRho (design lam φ x t) φ cost g (x t)

/-- The hard gate is the credit gate with `B_0 = B_max = 0`. -/
lemma creditGateRun_of_hardGateRun {γ lam : ℝ} {φ : X → n → ℝ} {cost : X → ℝ} {ι : Z → X}
    {supp : A → Finset Z} {ε : ℝ} {x : ℕ → X} {m : ℕ → n → ℝ} {β : ℕ → ℝ}
    (hcost : ∀ x, 0 < cost x) (h : HardGateRun γ lam φ cost ι supp ε x m β) :
    CreditGateRun γ 0 (fun _ => 0) lam φ cost ι supp ε x m β := by
  intro t ht
  obtain ⟨g, hg, hγ⟩ := h t ht
  have h0 : 0 ≤ cost (x t) * (cdRho (design lam φ x t) φ cost g (x t) - γ) :=
    mul_nonneg (hcost _).le (by linarith)
  refine ⟨g, hg, by simpa using h0, ?_⟩
  simp only [zero_add]
  exact (min_eq_left h0).symm

/-- **The CD maximiser passes the hard gate** (`ρ_t(x_t^CD) = 1 ≥ γ`): a run of safeguarded
CD-Joint is a hard-gate run for every `γ ≤ 1`.  In particular the gates are always
feasible and `HardGateRun`, `CreditGateRun` are satisfiable (by `cdPolicy_exists`). -/
theorem hardGateRun_of_cdRun {lam : ℝ} (hlam : 0 < lam) {φ : X → n → ℝ} {cost : X → ℝ}
    {cmax Lsq ε γ : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : γ ≤ 1) {ι : Z → X}
    {supp : A → Finset Z} {x : ℕ → X} {m : ℕ → n → ℝ} {β : ℕ → ℝ} (hβpos : ∀ t, 0 < β t)
    (h : CDRun lam φ cost ι supp ε x m β) : HardGateRun γ lam φ cost ι supp ε x m β := by
  intro t ht
  obtain ⟨g, hg, hsel⟩ := (cdStep_iff _ _ _ _ _ _ _ _ _).mp (h t ht)
  refine ⟨g, hg, ?_⟩
  have hV := design_coercive lam φ x t
  obtain ⟨hw, a, hga, ha⟩ := cdRef_spec hV hlam (hβpos t) hε.le φ ι supp
    (fun a ha => ht ⟨a, ha⟩) hg
  have hQ : 0 < qinv (design lam φ x t) g :=
    lt_of_le_of_lt (by have := hβpos t; positivity) hw
  obtain ⟨xt, hxt⟩ := exists_score_ge hV hlam φ cost hcost hφ g a hga ha (x t)
  have hcmax : 0 < cmax := (hcost (x t)).1.trans_le (hcost (x t)).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ (x t))).trans (hφ (x t))
  have hpos : 0 < cdScore (design lam φ x t) φ cost g (x t) :=
    lt_of_lt_of_le (by positivity) (hxt.trans (hsel xt))
  have hsup : ⨆ y, cdScore (design lam φ x t) φ cost g y =
      cdScore (design lam φ x t) φ cost g (x t) :=
    le_antisymm (by have : Nonempty X := ⟨x t⟩; exact ciSup_le hsel)
      (le_ciSup (Finite.bddAbove_range _) (x t))
  unfold cdRho
  rw [hsup, div_self hpos.ne']
  exact hγ

/-- **Theorem `thm:adaptive-smooth-cd`(b), credit gate** (and the `1/γ` clause of
`thm:t4-finite-sample`).

Fixed-feature model of `thm:t4-finite-sample` (costs `0 < cost x ≤ c_max`, positive
nondecreasing radius with `liminf β_t² log t / t = 0`).  For an infinite run under the
credit gate `eq:credit-gate` with `γ > 0`, cap `B_max ≥ 0` and initial credit
`B_0 = Bc 0 ≥ 0` (`CreditGateRun`):

* the stopping test passes at the stopping time `τ = cdStop`;
* the cumulative cost satisfies `eq:credit-gate-bound`:
  `∑_{t<τ} c_{x_t} ≤ B_0/γ + 16 c_max (1 + L²/λ) β_{τ-1}² / (γ ε²) · log (det V_τ/λ^d)`;
* every action passing the test at `τ` is `ε`-optimal for every parameter in the
  confidence ellipsoid at time `τ` (the coverage event). -/
theorem credit_gate_termination [Nonempty n] {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ)
    (cost : X → ℝ) {cmax Lsq ε γ Bmax : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : 0 < γ) (hBmax : 0 ≤ Bmax)
    (ι : Z → X) (supp : A → Finset Z)
    (hne : ∀ a, (supp a).Nonempty) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t : ℕ => ((β t ^ 2 * Real.log t / t : ℝ) : EReal))
      atTop = 0)
    (Bc : ℕ → ℝ) (hB0 : 0 ≤ Bc 0)
    (hrun : CreditGateRun γ Bmax Bc lam φ cost ι supp ε x m β) :
    CDCertified lam φ ι supp ε x m β (cdStop lam φ ι supp ε x m β) ∧
    ∑ t ∈ range (cdStop lam φ ι supp ε x m β), cost (x t) ≤
      Bc 0 / γ +
        16 * cmax * (1 + Lsq / lam) * β (cdStop lam φ ι supp ε x m β - 1) ^ 2 /
            (γ * ε ^ 2) *
          Real.log ((design lam φ x (cdStop lam φ ι supp ε x m β)).det /
            lam ^ Fintype.card n) ∧
    ∀ (r : A) (θs : n → ℝ),
      cdDualCert (design lam φ x (cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
        (m (cdStop lam φ ι supp ε x m β)) (β (cdStop lam φ ι supp ε x m β)) ε (supp r) →
      (θs - m (cdStop lam φ ι supp ε x m β)) ⬝ᵥ
          design lam φ x (cdStop lam φ ι supp ε x m β) *ᵥ
            (θs - m (cdStop lam φ ι supp ε x m β)) ≤
        β (cdStop lam φ ι supp ε x m β) ^ 2 →
      regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  obtain ⟨xm, -, hxm⟩ := (univ : Finset X).exists_min_image cost ⟨x0, mem_univ _⟩
  have h := finish_of_prefix (C0 := Bc 0 / γ) (Γ := 1 / γ) hlam φ cost hcmax.le (hcost xm).1
    (fun y => hxm y (mem_univ _)) hφ hLsq ι supp hne
    x m β hβpos (by positivity)
    (fun T hT => credit_gate_prefix hlam φ cost hcost hφ hε hγ hBmax ι supp x m β hβpos
      hβmono Bc hB0 T hT (fun t ht => hrun t (hT t ht)))
    ((liminf_ereal_eq_zero_iff (u := fun t : ℕ => β t ^ 2 * Real.log t / t)
      (radius_ratio_nonneg β)).mp hliminf)
  refine ⟨h.1, h.2.1.trans (le_of_eq ?_), h.2.2⟩
  unfold t4Bound
  field_simp

/-- **Theorem `thm:adaptive-smooth-cd`(b), hard gate.**  For an infinite run selecting
every query from the hard gate `𝒳_t^γ` (`HardGateRun`, `γ > 0`), the procedure returns, the
cost is at most `1/γ` times the bound `eq:t4-bound` of safeguarded CD-Joint, and the
returned action is `ε`-optimal on coverage. -/
theorem hard_gate_termination [Nonempty n] {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ)
    (cost : X → ℝ) {cmax Lsq ε γ : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : 0 < γ)
    (ι : Z → X) (supp : A → Finset Z)
    (hne : ∀ a, (supp a).Nonempty) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t : ℕ => ((β t ^ 2 * Real.log t / t : ℝ) : EReal))
      atTop = 0)
    (hrun : HardGateRun γ lam φ cost ι supp ε x m β) :
    CDCertified lam φ ι supp ε x m β (cdStop lam φ ι supp ε x m β) ∧
    ∑ t ∈ range (cdStop lam φ ι supp ε x m β), cost (x t) ≤
        16 * cmax * (1 + Lsq / lam) * β (cdStop lam φ ι supp ε x m β - 1) ^ 2 /
            (γ * ε ^ 2) *
          Real.log ((design lam φ x (cdStop lam φ ι supp ε x m β)).det /
            lam ^ Fintype.card n) ∧
    ∀ (r : A) (θs : n → ℝ),
      cdDualCert (design lam φ x (cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
        (m (cdStop lam φ ι supp ε x m β)) (β (cdStop lam φ ι supp ε x m β)) ε (supp r) →
      (θs - m (cdStop lam φ ι supp ε x m β)) ⬝ᵥ
          design lam φ x (cdStop lam φ ι supp ε x m β) *ᵥ
            (θs - m (cdStop lam φ ι supp ε x m β)) ≤
        β (cdStop lam φ ι supp ε x m β) ^ 2 →
      regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε := by
  have h := credit_gate_termination hlam φ cost hcost hφ hε hγ le_rfl ι supp hne x m β hβpos
    hβmono hliminf (fun _ => 0) le_rfl
    (creditGateRun_of_hardGateRun (fun x => (hcost x).1) hrun)
  simpa only [zero_div, zero_add] using h

/-- **With probability `1 - δ`** (the wrapper for `thm:ma-safe-termination` and
`thm:adaptive-smooth-cd`(b)): if the radius is anytime-valid at level `1 - δ` (`hcov`) and
a property `P ω` holds on every path on which the parameter is covered at the path's
stopping time `τ ω`, then `P` fails with probability at most `δ`. -/
theorem whp_of_coverage {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {lam δ : ℝ}
    (φ : X → n → ℝ) (θs : n → ℝ) (x : ℕ → Ω → X) (m : ℕ → Ω → n → ℝ) (β : ℕ → Ω → ℝ)
    (hcov : μ {ω | ∃ t, β t ω ^ 2 <
      (θs - m t ω) ⬝ᵥ design lam φ (fun s => x s ω) t *ᵥ (θs - m t ω)} ≤ ENNReal.ofReal δ)
    (τ : Ω → ℕ) (P : Ω → Prop)
    (h : ∀ ω, (θs - m (τ ω) ω) ⬝ᵥ design lam φ (fun s => x s ω) (τ ω) *ᵥ (θs - m (τ ω) ω) ≤
      β (τ ω) ω ^ 2 → P ω) :
    μ {ω | ¬ P ω} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans hcov
  intro ω hω
  by_contra hgood
  exact hω (h ω (not_lt.mp fun hlt => hgood ⟨τ ω, hlt⟩))

end Finish

/-! ## Part 2: `lem:ma-equivalence` -/

section Equivalence

variable {n : Type*} [Fintype n] {Z : Type*}

/-- The contrast variance `gᵀ Σ g`. -/
def cvar (Sg : Matrix n n ℝ) (g : n → ℝ) : ℝ := g ⬝ᵥ Sg *ᵥ g

/-- **The standardized certification margin `H_t(z, p)` of `eq:ma-std-margin`**, as a
function of the contrast `g = g_{z,p}`: `(ε - gᵀ m) / √(gᵀ Σ g)` if `gᵀ Σ g > 0`, and
otherwise `+∞` if `gᵀ m ≤ ε`, `-∞` if `gᵀ m > ε`. -/
noncomputable def stdMargin (Sg : Matrix n n ℝ) (m : n → ℝ) (ε : ℝ) (g : n → ℝ) : EReal :=
  if 0 < cvar Sg g then (((ε - g ⬝ᵥ m) / Real.sqrt (cvar Sg g) : ℝ) : EReal)
  else if g ⬝ᵥ m ≤ ε then ⊤ else ⊥

/-- **The action-level standardized margin `H_t(a)` of `eq:ma-action-margin`**:
`min_{z ∉ S(a)} max_{p ∈ Δ(S(a))} H_t(z, p)` (as an infimum of suprema in `EReal`). -/
noncomputable def actionMargin (Sg : Matrix n n ℝ) (ψ : Z → n → ℝ) (m : n → ℝ) (ε : ℝ)
    (S : Finset Z) : EReal :=
  ⨅ (z : Z) (_ : z ∉ S), ⨆ (p : S → ℝ) (_ : p ∈ simplex S),
    stdMargin Sg m ε (cdContrast ψ S z p)

/-- Pointwise equivalence in the proof of `lem:ma-equivalence`:
`gᵀ m + β √(gᵀ Σ g) ≤ ε ⟺ H ≥ β`. -/
lemma le_stdMargin_iff {Sg : Matrix n n ℝ} (hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ Sg *ᵥ v)
    (m : n → ℝ) (ε β : ℝ) (g : n → ℝ) :
    (β : EReal) ≤ stdMargin Sg m ε g ↔ g ⬝ᵥ m + β * Real.sqrt (cvar Sg g) ≤ ε := by
  unfold stdMargin
  by_cases hs : 0 < cvar Sg g
  · simp only [hs, ↓reduceIte]
    rw [EReal.coe_le_coe_iff, le_div_iff₀ (Real.sqrt_pos.mpr hs)]
    constructor <;> intro h <;> linarith
  · have h0 : cvar Sg g = 0 := le_antisymm (not_lt.mp hs) (hpsd g)
    simp only [hs, ↓reduceIte]
    rw [h0, Real.sqrt_zero, mul_zero, add_zero]
    by_cases hm : g ⬝ᵥ m ≤ ε
    · simp [hm]
    · simp [hm]

omit [Fintype n] in
lemma continuous_gObj [Fintype n] (Sg : Matrix n n ℝ) (ψ : Z → n → ℝ) (m : n → ℝ) (β : ℝ)
    (S : Finset Z) (z : Z) : Continuous (fun p : S → ℝ =>
      cdContrast ψ S z p ⬝ᵥ m + β * Real.sqrt (cvar Sg (cdContrast ψ S z p))) := by
  unfold cdContrast cvar
  simp only [dotProduct, mulVec]
  fun_prop

omit [Fintype n] in
lemma continuous_sd [Fintype n] (Sg : Matrix n n ℝ) (ψ : Z → n → ℝ)
    (S : Finset Z) (z : Z) : Continuous (fun p : S → ℝ =>
      Real.sqrt (cvar Sg (cdContrast ψ S z p))) := by
  unfold cdContrast cvar
  simp only [dotProduct, mulVec]
  fun_prop

/-- **Lemma `lem:ma-equivalence` (exact equivalence of ellipsoidal and standardized-margin
certification), dual form.**  For a positive semidefinite covariance `Σ`, any real radius
`β` and any tolerance `ε` (the hypotheses `β > 0`, `ε ≥ 0` of the text are not needed here): every outside challenger `z ∉ S` has an inside mixture with
`g_{z,p}ᵀ m + β √(g_{z,p}ᵀ Σ g_{z,p}) ≤ ε` (i.e. `max_{z ∉ S} D_t(z, S) ≤ ε`, which is
`R_t(a) ≤ ε` by `thm:t1-dual`) if and only if `H_t(a) ≥ β`. -/
theorem ma_equivalence {Sg : Matrix n n ℝ} (hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ Sg *ᵥ v)
    (ψ : Z → n → ℝ) (m : n → ℝ) (ε β : ℝ) (S : Finset Z) :
    (∀ z, z ∉ S → ∃ p ∈ simplex S,
      cdContrast ψ S z p ⬝ᵥ m + β * Real.sqrt (cvar Sg (cdContrast ψ S z p)) ≤ ε) ↔
    (β : EReal) ≤ actionMargin Sg ψ m ε S := by
  classical
  unfold actionMargin
  constructor
  · intro h
    refine le_iInf₂ (fun z hz => ?_)
    obtain ⟨p, hp, hle⟩ := h z hz
    exact le_iSup₂_of_le p hp ((le_stdMargin_iff hpsd m ε β _).mpr hle)
  · intro h z hz
    have hz' : (β : EReal) ≤ ⨆ (p : S → ℝ) (_ : p ∈ simplex S),
        stdMargin Sg m ε (cdContrast ψ S z p) := h.trans (iInf₂_le z hz)
    by_cases hne : (simplex S).Nonempty
    swap
    · exfalso
      have hbot : ⨆ (p : S → ℝ) (_ : p ∈ simplex S),
          stdMargin Sg m ε (cdContrast ψ S z p) = ⊥ := by
        refine le_bot_iff.mp (iSup₂_le (fun p hp => absurd ⟨p, hp⟩ hne))
      rw [hbot] at hz'
      exact EReal.coe_ne_bot β (le_bot_iff.mp hz')
    obtain ⟨p0, hp0, hmin⟩ := (isCompact_simplex S).exists_isMinOn hne
      (continuous_gObj Sg ψ m β S z).continuousOn
    obtain ⟨p1, hp1, hmax⟩ := (isCompact_simplex S).exists_isMaxOn hne
      (continuous_sd Sg ψ S z).continuousOn
    by_contra hcon
    push Not at hcon
    have hδ : 0 < cdContrast ψ S z p0 ⬝ᵥ m +
        β * Real.sqrt (cvar Sg (cdContrast ψ S z p0)) - ε := by
      have := hcon p0 hp0; linarith
    set δ := cdContrast ψ S z p0 ⬝ᵥ m +
        β * Real.sqrt (cvar Sg (cdContrast ψ S z p0)) - ε with hδdef
    set M := Real.sqrt (cvar Sg (cdContrast ψ S z p1)) with hM
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have hbound : ∀ p ∈ simplex S, stdMargin Sg m ε (cdContrast ψ S z p) ≤
        ((β - δ / (M + 1) : ℝ) : EReal) := by
      intro p hp
      have hF : ε + δ ≤ cdContrast ψ S z p ⬝ᵥ m +
          β * Real.sqrt (cvar Sg (cdContrast ψ S z p)) := by
        have hh : cdContrast ψ S z p0 ⬝ᵥ m +
            β * Real.sqrt (cvar Sg (cdContrast ψ S z p0)) ≤ cdContrast ψ S z p ⬝ᵥ m +
            β * Real.sqrt (cvar Sg (cdContrast ψ S z p)) := hmin hp
        linarith
      have hsM : Real.sqrt (cvar Sg (cdContrast ψ S z p)) ≤ M := hmax hp
      unfold stdMargin
      by_cases hs : 0 < cvar Sg (cdContrast ψ S z p)
      · simp only [hs, ↓reduceIte]
        rw [EReal.coe_le_coe_iff]
        have hspos := Real.sqrt_pos.mpr hs
        rw [div_le_iff₀ hspos]
        have h1 : δ / (M + 1) * Real.sqrt (cvar Sg (cdContrast ψ S z p)) ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith
      · have h0 : cvar Sg (cdContrast ψ S z p) = 0 := le_antisymm (not_lt.mp hs) (hpsd _)
        rw [h0, Real.sqrt_zero, mul_zero, add_zero] at hF
        have hm : ¬ cdContrast ψ S z p ⬝ᵥ m ≤ ε := by linarith
        simp only [hs, hm, ↓reduceIte]
        exact bot_le
    have h2 := hz'.trans (iSup₂_le hbound)
    rw [EReal.coe_le_coe_iff] at h2
    have : 0 < δ / (M + 1) := by positivity
    linarith

/-- **Lemma `lem:ma-equivalence`, as stated** (`eq:ma-equiv`), in the fixed-feature model
(`Σ_t = V_t⁻¹`): for a nonempty support, `β_t > 0` and `ε ≥ 0`, the exact ellipsoidal
regret bound `R_t(a) = sup_{θ ∈ ellipsoid} regret` is at most `ε` if and only if the
action-level standardized margin satisfies `H_t(a) ≥ β_t`. -/
theorem ma_equivalence_regret [DecidableEq n] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam)
    (hlam : 0 < lam) {S : Finset Z} (hS : S.Nonempty) {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (ψ : Z → n → ℝ) (m : n → ℝ) :
    (∀ θ : n → ℝ, (θ - m) ⬝ᵥ V *ᵥ (θ - m) ≤ β ^ 2 →
        regret S hS (fun z => ψ z ⬝ᵥ θ) ≤ ε) ↔
      (β : EReal) ≤ actionMargin V⁻¹ ψ m ε S := by
  rw [← cdDualCert_iff hV hlam hS hβ.le ψ m,
    ← ma_equivalence (fun v => hV.qinv_nonneg hlam v) ψ m ε β S]
  unfold cdDualCert cdObj
  exact ⟨fun h => h.2, fun h => ⟨hε, h⟩⟩

end Equivalence

/-! ## Part 3: one-step Gaussian fantasy calculus -/

section Gauss

open ProbabilityTheory Real

/-- The standard normal law of the innovation `ξ`. -/
noncomputable def stdN : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdN := by unfold stdN; infer_instance

/-- The standard normal density `φ(u) = e^{-u²/2} / √(2π)`. -/
noncomputable def phi (u : ℝ) : ℝ := Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * π)

/-- The standard normal upper tail `Φ̄(u) = P(ξ > u)`. -/
noncomputable def PhiBar (u : ℝ) : ℝ := (stdN (Set.Ioi u)).toReal

lemma phi_pos (u : ℝ) : 0 < phi u := by unfold phi; positivity

lemma gaussianPDFReal_std (x : ℝ) : gaussianPDFReal 0 1 x = phi x := by
  unfold phi
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [inv_mul_eq_div]

lemma integrable_id_stdN : Integrable (fun x : ℝ => x) stdN :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

lemma integral_id_stdN : ∫ x, x ∂stdN = 0 := integral_id_gaussianReal

lemma integral_comp_neg_stdN (f : ℝ → ℝ) : ∫ x, f (-x) ∂stdN = ∫ x, f x ∂stdN := by
  have h : stdN.map (fun x : ℝ => -x) = stdN := by
    unfold stdN
    rw [gaussianReal_map_neg]
    simp
  conv_rhs => rw [← h]
  exact (integral_map_equiv (MeasurableEquiv.neg ℝ) f).symm

lemma stdN_Ioi_pos (u : ℝ) : 0 < stdN (Set.Ioi u) := by
  rw [pos_iff_ne_zero]
  intro h
  have h2 := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h
  rw [Real.volume_Ioi] at h2
  exact ENNReal.top_ne_zero h2

lemma integrable_pos_part (u : ℝ) : Integrable (fun x : ℝ => max (x - u) 0) stdN := by
  refine (integrable_id_stdN.sub (integrable_const u)).pos_part.congr ?_
  exact Filter.Eventually.of_forall (fun x => rfl)

lemma hasDerivAt_neg_phi (x : ℝ) : HasDerivAt (fun y => -phi y) (x * phi x) x := by
  unfold phi
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1
    ring
  have h2 := (h1.exp.div_const (Real.sqrt (2 * π))).neg
  convert h2 using 1
  ring

lemma integrableOn_mul_phi (u : ℝ) : IntegrableOn (fun x => x * phi x) (Set.Ioi u) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const
    (Real.sqrt (2 * π))
  refine (h.congr (Filter.Eventually.of_forall (fun x => ?_))).integrableOn
  unfold phi
  simp only
  rw [mul_div_assoc]
  congr 3
  ring

lemma tendsto_neg_phi : Tendsto (fun y => -phi y) atTop (nhds 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const (Real.sqrt (2 * π))
  have h3 := h2.neg
  simp only [zero_div, neg_zero] at h3
  refine h3.congr (fun y => ?_)
  unfold phi
  simp only [Function.comp]
  congr 3
  ring

/-- `∫_u^∞ x φ(x) dx = φ(u)`. -/
lemma integral_Ioi_mul_phi (u : ℝ) : ∫ x in Set.Ioi u, x * phi x = phi u := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := u)
    (fun x _ => hasDerivAt_neg_phi x) (integrableOn_mul_phi u) tendsto_neg_phi
  rw [h]
  ring

/-- **`E[(ξ - u)_+] = φ(u) - u Φ̄(u)`** for a standard normal `ξ`. -/
theorem integral_pos_part (u : ℝ) :
    ∫ x, max (x - u) 0 ∂stdN = phi u - u * PhiBar u := by
  have hind : (fun x : ℝ => max (x - u) 0) = (Set.Ioi u).indicator (fun x => x - u) := by
    funext x
    by_cases hx : x ∈ Set.Ioi u
    · rw [Set.indicator_of_mem hx]
      exact max_eq_left (by have := Set.mem_Ioi.mp hx; linarith)
    · rw [Set.indicator_of_notMem hx]
      exact max_eq_right (by have := not_lt.mp (fun h => hx (Set.mem_Ioi.mpr h)); linarith)
  rw [hind, integral_indicator measurableSet_Ioi,
    integral_sub integrable_id_stdN.integrableOn (integrable_const u).integrableOn,
    setIntegral_const]
  have h1 : ∫ x in Set.Ioi u, x ∂stdN = phi u := by
    rw [← integral_indicator measurableSet_Ioi]
    unfold stdN
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_Ioi_mul_phi u, ← integral_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : x ∈ Set.Ioi u
    · simp [Set.indicator_of_mem hx, gaussianPDFReal_std, mul_comm]
    · simp [Set.indicator_of_notMem hx]
  rw [h1]
  simp only [smul_eq_mul, PhiBar, Measure.real]
  ring

/-- `E[(ξ - u)_+] > 0`. -/
theorem pos_part_pos (u : ℝ) : 0 < phi u - u * PhiBar u := by
  rw [← integral_pos_part]
  refine (integral_pos_iff_support_of_nonneg (f := fun x : ℝ => max (x - u) 0)
    (fun x => le_max_right _ _) (integrable_pos_part u)).mpr ?_
  have hs : Function.support (fun x : ℝ => max (x - u) 0) = Set.Ioi u := by
    ext x
    simp only [Function.mem_support, Set.mem_Ioi, ne_eq]
    constructor
    · intro h
      by_contra hx
      exact h (max_eq_right (by linarith))
    · intro hx h
      have := le_max_left (x - u) 0
      linarith
  rw [hs]
  exact stdN_Ioi_pos u

/-- `E[(ξ - u)_+] + u = E[(ξ + u)_+]` (symmetry), so `E[(ξ - u)_+] > -u`. -/
theorem pos_part_add (u : ℝ) :
    phi u - u * PhiBar u + u = phi (-u) - -u * PhiBar (-u) := by
  have e1 : phi (-u) - -u * PhiBar (-u) = ∫ x, max (-x - -u) 0 ∂stdN := by
    rw [← integral_pos_part]
    exact (integral_comp_neg_stdN (fun x => max (x - -u) 0)).symm
  rw [e1, ← integral_pos_part]
  have h : ∀ x : ℝ, max (-x - -u) 0 = max (x - u) 0 - (x - u) := by
    intro x
    rcases le_total (x - u) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  simp_rw [h]
  have i1 : ∫ x, (max (x - u) 0 - (x - u)) ∂stdN =
      ∫ x, max (x - u) 0 ∂stdN - ∫ x, (x - u) ∂stdN :=
    integral_sub (integrable_pos_part u) (integrable_id_stdN.sub (integrable_const u))
  have i2 : ∫ x, (x - u) ∂stdN = 0 - u := by
    rw [integral_sub integrable_id_stdN (integrable_const u), integral_id_stdN]
    simp
  rw [i1, i2]
  ring

theorem neg_lt_pos_part (u : ℝ) : -u < phi u - u * PhiBar u := by
  have := pos_part_add u
  have h2 := pos_part_pos (-u)
  linarith

/-- `u ↦ E[(ξ - u)_+]` is `1`-Lipschitz and nonincreasing: for `u ≤ u'`,
`E[(ξ - u)_+] - (u' - u) ≤ E[(ξ - u')_+]`. -/
theorem pos_part_lipschitz {u u' : ℝ} (h : u ≤ u') :
    phi u - u * PhiBar u - (u' - u) ≤ phi u' - u' * PhiBar u' := by
  rw [← integral_pos_part, ← integral_pos_part]
  have h1 : ∫ x, (max (x - u) 0 - (u' - u)) ∂stdN ≤ ∫ x, max (x - u') 0 ∂stdN := by
    refine integral_mono ((integrable_pos_part u).sub (integrable_const _))
      (integrable_pos_part u') (fun x => ?_)
    simp only
    rcases le_total (x - u) 0 with hx | hx
    · rw [max_eq_right hx]
      have := le_max_right (x - u') 0
      linarith
    · rw [max_eq_left hx]
      have := le_max_left (x - u') 0
      linarith
  rw [integral_sub (integrable_pos_part u) (integrable_const _)] at h1
  simpa using h1

lemma integrable_abs_stdN : Integrable (fun x : ℝ => |x|) stdN := integrable_id_stdN.abs

/-- `E|ξ| = √(2/π)`. -/
theorem integral_abs_stdN : ∫ x, |x| ∂stdN = Real.sqrt (2 / π) := by
  have h : ∀ x : ℝ, |x| = 2 * max (x - 0) 0 - x := by
    intro x
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, sub_zero, max_eq_right hx]; ring
    · rw [abs_of_nonneg hx, sub_zero, max_eq_left hx]; ring
  simp_rw [h]
  rw [integral_sub ((integrable_pos_part 0).const_mul 2) integrable_id_stdN,
    integral_const_mul, integral_pos_part, integral_id_stdN]
  unfold phi
  have hpi : 0 < π := Real.pi_pos
  have h2 : Real.sqrt (2 / π) = 2 / Real.sqrt (2 * π) := by
    rw [eq_div_iff (by positivity), ← Real.sqrt_mul (by positivity)]
    have : 2 / π * (2 * π) = 2 ^ 2 := by field_simp
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [h2]
  simp
  ring

end Gauss

section Fantasy

open ProbabilityTheory Real

/-- **The post-observation standardized margin of `eq:ma-rank1`**:
`H_{t+1}^{(x,ξ)} = (d_g - ξ q_{g,x}) / √(s_g² - q_{g,x}²)` with numerator `d = ε - gᵀ m`,
standard deviation `s = √(gᵀ Σ g)` and projection `q = gᵀ v_x` (for `s² - q² > 0`). -/
noncomputable def postMargin (d s q ξ : ℝ) : ℝ := (d - ξ * q) / Real.sqrt (s ^ 2 - q ^ 2)

/-- The bounded certification-progress utility `Ψ(h) = min(1, h/β)`. -/
noncomputable def Psi (β h : ℝ) : ℝ := min 1 (h / β)

lemma sqrt_one_sub_sq_pos {r : ℝ} (hr : r ^ 2 < 1) : 0 < Real.sqrt (1 - r ^ 2) :=
  Real.sqrt_pos.mpr (by linarith)

lemma sqrt_one_sub_sq_sq {r : ℝ} (hr : r ^ 2 < 1) : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
  Real.sq_sqrt (by linarith)

lemma sq_lt_one_of {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : r ^ 2 < 1 := by nlinarith

lemma sqrt_one_sub_sq_lt_one {r : ℝ} (h0 : 0 < r) (_h1 : r < 1) :
    Real.sqrt (1 - r ^ 2) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  nlinarith

/-- With `d = h s` and `q = ρ s` the post-observation margin is
`(h - ρ ξ) / √(1 - ρ²)`. -/
lemma postMargin_eq {h s ρ : ℝ} (hs : 0 < s) (hρ : ρ ^ 2 < 1) (ξ : ℝ) :
    postMargin (h * s) s (ρ * s) ξ = (h - ρ * ξ) / Real.sqrt (1 - ρ ^ 2) := by
  unfold postMargin
  have e : s ^ 2 - (ρ * s) ^ 2 = s ^ 2 * (1 - ρ ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hw := (sqrt_one_sub_sq_pos hρ).ne'
  field_simp

lemma postMargin_zero {d s : ℝ} (hs : 0 < s) (ξ : ℝ) : postMargin d s 0 ξ = d / s := by
  unfold postMargin
  simp [Real.sqrt_sq hs.le]

lemma postMargin_linear (d s q ξ : ℝ) :
    postMargin d s q ξ = d / Real.sqrt (s ^ 2 - q ^ 2) - ξ * (q / Real.sqrt (s ^ 2 - q ^ 2)) := by
  unfold postMargin
  ring

lemma integrable_postMargin (d s q : ℝ) : Integrable (postMargin d s q) stdN := by
  have h : postMargin d s q = fun ξ =>
      d / Real.sqrt (s ^ 2 - q ^ 2) - ξ * (q / Real.sqrt (s ^ 2 - q ^ 2)) :=
    funext (postMargin_linear d s q)
  rw [h]
  exact (integrable_const _).sub (integrable_id_stdN.mul_const _)

/-- `E_ξ H_{t+1}^{(x,ξ)} = d / √(s² - q²)`. -/
lemma integral_postMargin (d s q : ℝ) :
    ∫ ξ, postMargin d s q ξ ∂stdN = d / Real.sqrt (s ^ 2 - q ^ 2) := by
  have h : postMargin d s q = fun ξ =>
      d / Real.sqrt (s ^ 2 - q ^ 2) - ξ * (q / Real.sqrt (s ^ 2 - q ^ 2)) :=
    funext (postMargin_linear d s q)
  rw [h, integral_sub (integrable_const _) (integrable_id_stdN.mul_const _),
    integral_mul_const, integral_id_stdN]
  simp

/-- `d = h s` and `|q| = r s` with `0 < r < 1`: `q = ρ s` with `ρ = r` or `ρ = -r`. -/
lemma signed_corr {q r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : |q| = r * s) :
    q = r * s ∨ q = -r * s := by
  rcases (abs_eq (by positivity)).mp hq with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h]; ring)

/-! ### `prop:ma-jensen-drag` -/

/-- Pointwise form of the tied-challenger computation. -/
lemma tied_pointwise {β h r : ℝ} (hβ : 0 < β) (hhβ : h < β) (hr0 : 0 < r) (hr1 : r < 1)
    (ξ : ℝ) :
    Psi β (min ((h - r * ξ) / Real.sqrt (1 - r ^ 2)) h) =
      h / β - r / (β * Real.sqrt (1 - r ^ 2)) *
        max (ξ - h * r / (1 + Real.sqrt (1 - r ^ 2))) 0 := by
  have hr2 := sq_lt_one_of hr0 hr1
  have hw := sqrt_one_sub_sq_pos hr2
  have hw2 := sqrt_one_sub_sq_sq hr2
  set w := Real.sqrt (1 - r ^ 2) with hwdef
  have key : (h - r * ξ) / w - h = -(r / w) * (ξ - h * r / (1 + w)) := by
    field_simp
    nlinarith
  have hrw : 0 < r / w := div_pos hr0 hw
  unfold Psi
  rcases le_total (ξ - h * r / (1 + w)) 0 with hc | hc
  · have h1 : h ≤ (h - r * ξ) / w := by nlinarith
    rw [min_eq_right h1, max_eq_right hc, min_eq_right
      ((div_le_one hβ).mpr hhβ.le)]
    ring
  · have h1 : (h - r * ξ) / w ≤ h := by nlinarith
    rw [min_eq_left h1, max_eq_left hc, min_eq_right
      ((div_le_one hβ).mpr (h1.trans hhβ.le))]
    have e : (h - r * ξ) / w = h + -(r / w) * (ξ - h * r / (1 + w)) := by linarith
    rw [e]
    field_simp
    ring

lemma tied_core {β h r : ℝ} (hβ : 0 < β) (hhβ : h < β) (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ξ, Psi β (min ((h - r * ξ) / Real.sqrt (1 - r ^ 2)) h) ∂stdN =
      h / β - r / (β * Real.sqrt (1 - r ^ 2)) *
        (phi (h * r / (1 + Real.sqrt (1 - r ^ 2))) -
          h * r / (1 + Real.sqrt (1 - r ^ 2)) *
            PhiBar (h * r / (1 + Real.sqrt (1 - r ^ 2)))) := by
  simp_rw [tied_pointwise hβ hhβ hr0 hr1]
  rw [integral_sub (integrable_const _) ((integrable_pos_part _).const_mul _),
    integral_const_mul, integral_pos_part]
  simp

/-- **Proposition `prop:ma-jensen-drag`(a), `eq:ma-jensen-exact`: exact negative expected
gain on tied challengers.**  Two excluded challengers share the margin
`H_t(z₁, w) = H_t(z₂, w) = h < β` (`d_i / s_i = h`), the query has contrast correlation
`r = |q₁| / s₁ ∈ (0, 1)` with `z₁` and is orthogonal to `z₂` (`q₂ = 0`).  Then the expected
change of `Ψ(min_z H_{t+1})` equals `-(r / (β √(1 - r²))) (φ(u) - u Φ̄(u))` with
`u = h r / (1 + √(1 - r²))`, and this is strictly negative. -/
theorem jensen_drag_tied {β h r d₁ s₁ q₁ d₂ s₂ : ℝ} (hβ : 0 < β) (hhβ : h < β)
    (hr0 : 0 < r) (hr1 : r < 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h) (hq₁ : |q₁| = r * s₁) :
    ∫ ξ, Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin d₂ s₂ 0 ξ)) ∂stdN - Psi β h =
        -(r / (β * Real.sqrt (1 - r ^ 2))) *
          (phi (h * r / (1 + Real.sqrt (1 - r ^ 2))) -
            h * r / (1 + Real.sqrt (1 - r ^ 2)) *
              PhiBar (h * r / (1 + Real.sqrt (1 - r ^ 2)))) ∧
      -(r / (β * Real.sqrt (1 - r ^ 2))) *
          (phi (h * r / (1 + Real.sqrt (1 - r ^ 2))) -
            h * r / (1 + Real.sqrt (1 - r ^ 2)) *
              PhiBar (h * r / (1 + Real.sqrt (1 - r ^ 2)))) < 0 := by
  have hr2 := sq_lt_one_of hr0 hr1
  have hw := sqrt_one_sub_sq_pos hr2
  have hd₁' : d₁ = h * s₁ := by rw [← hd₁]; field_simp
  have hΨ : Psi β h = h / β := min_eq_right ((div_le_one hβ).mpr hhβ.le)
  refine ⟨?_, ?_⟩
  · have hint : ∫ ξ, Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin d₂ s₂ 0 ξ)) ∂stdN =
        ∫ ξ, Psi β (min ((h - r * ξ) / Real.sqrt (1 - r ^ 2)) h) ∂stdN := by
      rcases signed_corr hr0 hs₁ hq₁ with hq | hq
      · refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
        simp only
        rw [postMargin_zero hs₂, hd₂, hd₁', hq, postMargin_eq hs₁ hr2]
      · rw [← integral_comp_neg_stdN
          (fun ξ => Psi β (min ((h - r * ξ) / Real.sqrt (1 - r ^ 2)) h))]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
        simp only
        rw [postMargin_zero hs₂, hd₂, hd₁', hq, postMargin_eq hs₁ (by simpa using hr2)]
        simp
    rw [hint, tied_core hβ hhβ hr0 hr1, hΨ]
    ring
  · have h1 := pos_part_pos (h * r / (1 + Real.sqrt (1 - r ^ 2)))
    have h2 : 0 < r / (β * Real.sqrt (1 - r ^ 2)) := by positivity
    nlinarith

/-- In `prop:ma-jensen-drag`(a), `u = h r / (1 + √(1 - r²)) > 0` when `h > 0`. -/
lemma jensen_u_pos {h r : ℝ} (hh : 0 < h) (hr0 : 0 < r) :
    0 < h * r / (1 + Real.sqrt (1 - r ^ 2)) := by
  have := Real.sqrt_nonneg (1 - r ^ 2)
  positivity

/-- **Proposition `prop:ma-jensen-drag`(b), negative-margin variance repulsion.**  If
`d_g < 0`, any variance reduction `q ≠ 0` (with `s² - q² > 0`) lowers the deterministic
baseline: `d / √(s² - q²) < d / s`. -/
theorem neg_margin_repulsion {d s q : ℝ} (hd : d < 0) (hs : 0 < s) (hq : q ≠ 0)
    (hqs : q ^ 2 < s ^ 2) : d / Real.sqrt (s ^ 2 - q ^ 2) < d / s := by
  have hD : 0 < Real.sqrt (s ^ 2 - q ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hlt : Real.sqrt (s ^ 2 - q ^ 2) < s := by
    rw [Real.sqrt_lt' hs]
    have := sq_pos_of_ne_zero hq
    linarith
  rw [div_lt_div_iff₀ hD hs]
  nlinarith

lemma integrable_sup' {α : Type*} [MeasurableSpace α] {μ : Measure α} {W : Type*}
    (s : Finset W) (hs : s.Nonempty) (f : W → α → ℝ) (hf : ∀ w ∈ s, Integrable (f w) μ) :
    Integrable (fun a => s.sup' hs (fun w => f w a)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (by simp)
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hf a (by simp)).sup (ih (fun w hw => hf w (by simp [hw])))

/-- **Proposition `prop:ma-jensen-drag`(b), convex inside-witness option value.**  For a
finite witness pool, `ξ ↦ max_w H_{t+1}^{(x,ξ)}(z, w)` is a maximum of affine functions of
`ξ`, and its expectation dominates the maximum of the expectations (nonnegative Jensen
gap): `E_ξ max_w H_{t+1}(z, w) ≥ max_w E_ξ H_{t+1}(z, w) = max_w d_w / √(s_w² - q_w²)`. -/
theorem option_value_nonneg {W : Type*} [Fintype W] [Nonempty W] (d s q : W → ℝ) :
    univ.sup' univ_nonempty (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2)) ≤
      ∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d w) (s w) (q w) ξ) ∂stdN := by
  refine Finset.sup'_le _ _ (fun w _ => ?_)
  rw [← integral_postMargin]
  exact integral_mono (integrable_postMargin _ _ _)
    (integrable_sup' univ univ_nonempty (fun w ξ => postMargin (d w) (s w) (q w) ξ)
      (fun w _ => integrable_postMargin _ _ _))
    (fun ξ => Finset.le_sup' (fun w => postMargin (d w) (s w) (q w) ξ) (mem_univ w))

/-! ### `thm:lma-properties` -/

/-- Pointwise form of the capped single-challenger computation. -/
lemma cap_pointwise {β h r : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1) (ξ : ℝ) :
    Psi β ((h + r * ξ) / Real.sqrt (1 - r ^ 2)) =
      (h + r * ξ) / (β * Real.sqrt (1 - r ^ 2)) - r / (β * Real.sqrt (1 - r ^ 2)) *
        max (ξ - (β * Real.sqrt (1 - r ^ 2) - h) / r) 0 := by
  have hr2 := sq_lt_one_of hr0 hr1
  have hw := sqrt_one_sub_sq_pos hr2
  set w := Real.sqrt (1 - r ^ 2) with hwdef
  have key : (h + r * ξ) / w - β = r / w * (ξ - (β * w - h) / r) := by
    field_simp
    ring
  have hrw : 0 < r / w := div_pos hr0 hw
  unfold Psi
  rcases le_total (ξ - (β * w - h) / r) 0 with hc | hc
  · have h1 : (h + r * ξ) / w ≤ β := by nlinarith
    rw [max_eq_right hc, min_eq_right ((div_le_one hβ).mpr h1)]
    field_simp
    ring
  · have h1 : β ≤ (h + r * ξ) / w := by nlinarith
    rw [max_eq_left hc, min_eq_left ((one_le_div hβ).mpr h1)]
    have e2 : r / (β * w) * (ξ - (β * w - h) / r) = (h + r * ξ) / (β * w) - 1 := by
      field_simp
      ring
    rw [e2]
    ring

lemma cap_core {β h r : ℝ} (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ξ, Psi β ((h + r * ξ) / Real.sqrt (1 - r ^ 2)) ∂stdN =
      h / (β * Real.sqrt (1 - r ^ 2)) - r / (β * Real.sqrt (1 - r ^ 2)) *
        (phi ((β * Real.sqrt (1 - r ^ 2) - h) / r) -
          (β * Real.sqrt (1 - r ^ 2) - h) / r *
            PhiBar ((β * Real.sqrt (1 - r ^ 2) - h) / r)) := by
  simp_rw [cap_pointwise hβ hr0 hr1]
  have hlin : Integrable (fun ξ : ℝ => (h + r * ξ) / (β * Real.sqrt (1 - r ^ 2))) stdN :=
    ((integrable_const h).add (integrable_id_stdN.const_mul r)).div_const _
  rw [integral_sub hlin ((integrable_pos_part _).const_mul _),
    integral_const_mul, integral_pos_part, integral_div,
    integral_add (integrable_const h) (integrable_id_stdN.const_mul r),
    integral_const_mul, integral_id_stdN]
  simp

/-- **Theorem `thm:lma-properties`(a), `eq:lma-cap-drag`: concave-cap drag of `Ψ` on a
single challenger.**  With `H_t(z₁, w) = h ≤ β` (`d / s = h`) and contrast correlation
`r = |q| / s ∈ (0, 1)`,
`E_ξ Ψ(H_{t+1}) - Ψ(h) = (h/β)(1/√(1 - r²) - 1) - (r/(β √(1 - r²))) (φ(ũ) - ũ Φ̄(ũ))`,
`ũ = (β √(1 - r²) - h) / r`. -/
theorem cap_drag_single {β h r d s q : ℝ} (hβ : 0 < β) (hhβ : h ≤ β) (hr0 : 0 < r)
    (hr1 : r < 1) (hs : 0 < s) (hd : d / s = h) (hq : |q| = r * s) :
    ∫ ξ, Psi β (postMargin d s q ξ) ∂stdN - Psi β h =
      h / β * (1 / Real.sqrt (1 - r ^ 2) - 1) - r / (β * Real.sqrt (1 - r ^ 2)) *
        (phi ((β * Real.sqrt (1 - r ^ 2) - h) / r) -
          (β * Real.sqrt (1 - r ^ 2) - h) / r *
            PhiBar ((β * Real.sqrt (1 - r ^ 2) - h) / r)) := by
  have hr2 := sq_lt_one_of hr0 hr1
  have hw := sqrt_one_sub_sq_pos hr2
  have hd' : d = h * s := by rw [← hd]; field_simp
  have hΨ : Psi β h = h / β := min_eq_right ((div_le_one hβ).mpr hhβ)
  have hint : ∫ ξ, Psi β (postMargin d s q ξ) ∂stdN =
      ∫ ξ, Psi β ((h + r * ξ) / Real.sqrt (1 - r ^ 2)) ∂stdN := by
    rcases signed_corr hr0 hs hq with hq' | hq'
    · rw [← integral_comp_neg_stdN (fun ξ => Psi β ((h + r * ξ) / Real.sqrt (1 - r ^ 2)))]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
      simp only
      rw [hd', hq', postMargin_eq hs hr2]
      congr 2
      ring
    · refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
      simp only
      rw [hd', hq', postMargin_eq hs (by simpa using hr2)]
      simp
  rw [hint, cap_core hβ hr0 hr1, hΨ]
  field_simp
  ring

/-- **Theorem `thm:lma-properties`(a): the capped score is strictly negative near the
stopping boundary.**  In the setting of `cap_drag_single`, for every margin `h` with
`β - r (φ(v) - v Φ̄(v)) < h ≤ β`, `v = β r / (1 + √(1 - r²))` (a nonempty interval ending
at `β`, since `φ(v) - v Φ̄(v) > 0`), the expected change of the capped utility is `< 0`. -/
theorem cap_drag_negative {β h r d s q : ℝ} (hβ : 0 < β) (hhβ : h ≤ β) (hr0 : 0 < r)
    (hr1 : r < 1) (hs : 0 < s) (hd : d / s = h) (hq : |q| = r * s)
    (hnear : β - r * (phi (β * r / (1 + Real.sqrt (1 - r ^ 2))) -
      β * r / (1 + Real.sqrt (1 - r ^ 2)) *
        PhiBar (β * r / (1 + Real.sqrt (1 - r ^ 2)))) < h) :
    ∫ ξ, Psi β (postMargin d s q ξ) ∂stdN - Psi β h < 0 := by
  rw [cap_drag_single hβ hhβ hr0 hr1 hs hd hq]
  have hr2 := sq_lt_one_of hr0 hr1
  have hw := sqrt_one_sub_sq_pos hr2
  have hw1 := sqrt_one_sub_sq_lt_one hr0 hr1
  have hw2 := sqrt_one_sub_sq_sq hr2
  set w := Real.sqrt (1 - r ^ 2) with hwdef
  set v := β * r / (1 + w) with hv
  -- `ũ_β = -v`
  have hvr : v = β * (1 - w) / r := by
    rw [hv, div_eq_div_iff (by linarith) hr0.ne']
    nlinarith
  have huβ : (β * w - β) / r = -v := by rw [hvr]; field_simp; ring
  have hle : (β * w - β) / r ≤ (β * w - h) / r :=
    div_le_div_of_nonneg_right (by linarith) hr0.le
  have hlip := pos_part_lipschitz hle
  have hadd := pos_part_add (-v)
  rw [neg_neg] at hadd
  rw [huβ] at hlip
  have hdiff : (β * w - h) / r - -v = (β - h) / r := by
    rw [← huβ]; field_simp; ring
  rw [hdiff] at hlip
  set E := phi ((β * w - h) / r) - (β * w - h) / r * PhiBar ((β * w - h) / r) with hE
  set Ev := phi v - v * PhiBar v with hEv
  -- `E ≥ Ev + v - (β - h)/r`
  have h1 : Ev + v - (β - h) / r ≤ E := by linarith
  have h2 : r * (Ev + v - (β - h) / r) = r * Ev + β * (1 - w) - (β - h) := by
    rw [hvr]; field_simp
  have h3 : β * (1 - w) < r * E := by
    have := mul_le_mul_of_nonneg_left h1 hr0.le
    linarith
  have h4 : h / β * (1 / w - 1) ≤ (1 - w) / w := by
    have e : h / β * (1 / w - 1) = h / β * ((1 - w) / w) := by field_simp
    rw [e]
    have h5 : 0 ≤ (1 - w) / w := div_nonneg (by linarith) hw.le
    have h6 : h / β ≤ 1 := (div_le_one hβ).mpr hhβ
    nlinarith
  have h7 : (1 - w) / w < r / (β * w) * E := by
    have e : r / (β * w) * E = r * E / (β * w) := by ring
    rw [e, div_lt_div_iff₀ hw (by positivity)]
    nlinarith
  linarith

/-- The challenger margin over the witness pool, `H_t(z) = max_{w ∈ 𝒲_t} H_t(z, w)`. -/
noncomputable def poolMargin {B W : Type*} [Fintype W] [Nonempty W] (d s : B → W → ℝ)
    (z : B) : ℝ :=
  univ.sup' univ_nonempty (fun w => d z w / s z w)

/-- The squared-deficit weights `λ_t(z)` of `eq:lma-weights`. -/
noncomputable def lmaWeight {B : Type*} [Fintype B] (β : ℝ) (H : B → ℝ) (z : B) : ℝ :=
  max (β - H z) 0 ^ 2 / ∑ z', max (β - H z') 0 ^ 2

/-- **The `LMA-CD-Joint` acquisition `α_t^LMA(x)` of `eq:lma-acq`** for one query with cost
`c`, in terms of the contrast data `d = ε - gᵀ m`, `s = √(gᵀ Σ g)`, `q = gᵀ v_x` of the
contrasts `g_{z,w}` (`z` excluded challenger, `w` in the witness pool). -/
noncomputable def lmaAcq {B W : Type*} [Fintype B] [Fintype W] [Nonempty W] (c β : ℝ)
    (d s q : B → W → ℝ) : ℝ :=
  1 / c * ∑ z, lmaWeight β (poolMargin d s) z *
    (∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d z w) (s z w) (q z w) ξ) ∂stdN -
      poolMargin d s z)

section LMA

variable {B W : Type*} [Fintype B] [Fintype W] [Nonempty W]

lemma lmaWeight_nonneg (β : ℝ) (H : B → ℝ) (z : B) : 0 ≤ lmaWeight β H z :=
  div_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))

lemma sum_lmaWeight_le_one (β : ℝ) (H : B → ℝ) : ∑ z, lmaWeight β H z ≤ 1 := by
  unfold lmaWeight
  rw [← sum_div]
  exact div_self_le_one _

/-- `√(s² - q²) = s √(1 - (|q|/s)²)`. -/
lemma sqrt_var_sub {s q : ℝ} (hs : 0 < s) :
    Real.sqrt (s ^ 2 - q ^ 2) = s * Real.sqrt (1 - (|q| / s) ^ 2) := by
  have e : s ^ 2 - q ^ 2 = s ^ 2 * (1 - (|q| / s) ^ 2) := by
    rw [div_pow, sq_abs]
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

lemma corr_sq_lt_one {s q : ℝ} (hs : 0 < s) (hq : q ^ 2 < s ^ 2) : (|q| / s) ^ 2 < 1 := by
  rw [div_pow, sq_abs, div_lt_one (by positivity)]
  exact hq

/-- `1/√(1 - a) - 1 ≥ a/2` on `[0, 1)`. -/
lemma inv_sqrt_sub_one_ge {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) :
    a / 2 ≤ 1 / Real.sqrt (1 - a) - 1 := by
  have hw : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hw2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  set w := Real.sqrt (1 - a)
  have ha : a = 1 - w ^ 2 := by linarith
  rw [ha, le_sub_iff_add_le, le_div_iff₀ hw]
  nlinarith [mul_nonneg (sq_nonneg (w - 1)) (by linarith : (0 : ℝ) ≤ w + 2)]

/-- `1/√(1 - a) - 1 ≤ a/2 + 2 a²` for `0 ≤ a ≤ 3/4`: with `a = r²` this is the
`O(r⁴)` remainder in `eq:lma-exact-pos` and in `thm:lma-properties`(c). -/
lemma inv_sqrt_sub_one_le {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 4) :
    1 / Real.sqrt (1 - a) - 1 ≤ a / 2 + 2 * a ^ 2 := by
  have hw : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hw2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hwge : 1 / 2 ≤ Real.sqrt (1 - a) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set w := Real.sqrt (1 - a)
  have ha : a = 1 - w ^ 2 := by linarith
  have hcub : 0 ≤ 2 * w ^ 3 + 4 * w ^ 2 + 3 / 2 * w - 1 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hwge 2,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hwge 3]
  have key : (a / 2 + 2 * a ^ 2 + 1) * w - 1 =
      (1 - w) ^ 2 * (2 * w ^ 3 + 4 * w ^ 2 + 3 / 2 * w - 1) := by
    rw [ha]; ring
  rw [sub_le_iff_le_add, div_le_iff₀ hw]
  have := mul_nonneg (sq_nonneg (1 - w)) hcub
  linarith

end LMA

end Fantasy

section LMA2

open ProbabilityTheory Real

variable {B W : Type*} [Fintype B] [Fintype W] [Nonempty W]

lemma integrable_supPost (d s q : W → ℝ) :
    Integrable (fun ξ => univ.sup' univ_nonempty
      (fun w => postMargin (d w) (s w) (q w) ξ)) stdN :=
  integrable_sup' univ univ_nonempty (fun w ξ => postMargin (d w) (s w) (q w) ξ)
    (fun _ _ => integrable_postMargin _ _ _)

lemma poolMargin_eq (d s : B → W → ℝ) (wstar : B → W)
    (hstar : ∀ z w, d z w / s z w ≤ d z (wstar z) / s z (wstar z)) (z : B) :
    poolMargin d s z = d z (wstar z) / s z (wstar z) :=
  le_antisymm (Finset.sup'_le _ _ (fun w _ => hstar z w))
    (Finset.le_sup' (fun w => d z w / s z w) (mem_univ (wstar z)))

/-- **Theorem `thm:lma-properties`(b), `eq:lma-decomp`: exact variance-reduction plus
witness-discovery decomposition.**  With current maximisers `w_z^*` of `H_t(z, ·)` over the
pool, `h_z = H_t(z, w_z^*)` and correlations `r_{z,x} = |q_{z,w_z^*}| / s_{z,w_z^*}`,
`α^LMA(x) = (1/c) ∑_z λ_z h_z (1/√(1 - r_{z,x}²) - 1)
  + (1/c) ∑_z λ_z E_ξ[max_w H_{t+1}(z, w) - H_{t+1}(z, w_z^*)]`,
and each expectation in the second sum is nonnegative. -/
theorem lma_decomposition (c β : ℝ) (d s q : B → W → ℝ) (hs : ∀ z w, 0 < s z w)
    (wstar : B → W) (hstar : ∀ z w, d z w / s z w ≤ d z (wstar z) / s z (wstar z)) :
    lmaAcq c β d s q =
        1 / c * ∑ z, lmaWeight β (poolMargin d s) z *
          (d z (wstar z) / s z (wstar z) *
            (1 / Real.sqrt (1 - (|q z (wstar z)| / s z (wstar z)) ^ 2) - 1)) +
        1 / c * ∑ z, lmaWeight β (poolMargin d s) z *
          ∫ ξ, (univ.sup' univ_nonempty (fun w => postMargin (d z w) (s z w) (q z w) ξ) -
            postMargin (d z (wstar z)) (s z (wstar z)) (q z (wstar z)) ξ) ∂stdN ∧
      ∀ z, 0 ≤ ∫ ξ, (univ.sup' univ_nonempty
          (fun w => postMargin (d z w) (s z w) (q z w) ξ) -
        postMargin (d z (wstar z)) (s z (wstar z)) (q z (wstar z)) ξ) ∂stdN := by
  refine ⟨?_, fun z => integral_nonneg (fun ξ => sub_nonneg.mpr
    (Finset.le_sup' (fun w => postMargin (d z w) (s z w) (q z w) ξ) (mem_univ (wstar z))))⟩
  unfold lmaAcq
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun z _ => ?_)
  rw [poolMargin_eq d s wstar hstar z,
    integral_sub (integrable_supPost _ _ _) (integrable_postMargin _ _ _),
    integral_postMargin, sqrt_var_sub (hs z (wstar z))]
  ring

/-- **Theorem `thm:lma-properties`(b), positivity, and the lower bound used in (c).**  If
`h_z ≥ 0` for every challenger with positive weight, then for every challenger `z₀`
`α^LMA(x) ≥ λ_{z₀} h_{z₀} r_{z₀,x}² / (2c)`; in particular `α^LMA(x) ≥ 0`. -/
theorem lma_lower {c β : ℝ} (hc : 0 < c) (d s q : B → W → ℝ) (hs : ∀ z w, 0 < s z w)
    (wstar : B → W) (hstar : ∀ z w, d z w / s z w ≤ d z (wstar z) / s z (wstar z))
    (hq : ∀ z, q z (wstar z) ^ 2 < s z (wstar z) ^ 2)
    (hact : ∀ z, 0 < lmaWeight β (poolMargin d s) z → 0 ≤ d z (wstar z) / s z (wstar z))
    (z₀ : B) :
    1 / c * (lmaWeight β (poolMargin d s) z₀ * (d z₀ (wstar z₀) / s z₀ (wstar z₀)) *
        ((|q z₀ (wstar z₀)| / s z₀ (wstar z₀)) ^ 2 / 2)) ≤ lmaAcq c β d s q := by
  obtain ⟨hdec, hnn⟩ := lma_decomposition c β d s q hs wstar hstar
  rw [hdec]
  have hterm : ∀ z, lmaWeight β (poolMargin d s) z * (d z (wstar z) / s z (wstar z)) *
      ((|q z (wstar z)| / s z (wstar z)) ^ 2 / 2) ≤
      lmaWeight β (poolMargin d s) z * (d z (wstar z) / s z (wstar z) *
        (1 / Real.sqrt (1 - (|q z (wstar z)| / s z (wstar z)) ^ 2) - 1)) := by
    intro z
    rcases (lmaWeight_nonneg β (poolMargin d s) z).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have h1 := inv_sqrt_sub_one_ge (sq_nonneg (|q z (wstar z)| / s z (wstar z)))
        (corr_sq_lt_one (hs z (wstar z)) (hq z))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hact z hpos)) hpos.le
  have hterm0 : ∀ z, 0 ≤ lmaWeight β (poolMargin d s) z * (d z (wstar z) / s z (wstar z) *
        (1 / Real.sqrt (1 - (|q z (wstar z)| / s z (wstar z)) ^ 2) - 1)) := by
    intro z
    refine le_trans ?_ (hterm z)
    rcases (lmaWeight_nonneg β (poolMargin d s) z).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · exact mul_nonneg (mul_nonneg hpos.le (hact z hpos)) (by positivity)
  have h1 : lmaWeight β (poolMargin d s) z₀ * (d z₀ (wstar z₀) / s z₀ (wstar z₀)) *
      ((|q z₀ (wstar z₀)| / s z₀ (wstar z₀)) ^ 2 / 2) ≤
      ∑ z, lmaWeight β (poolMargin d s) z * (d z (wstar z) / s z (wstar z) *
        (1 / Real.sqrt (1 - (|q z (wstar z)| / s z (wstar z)) ^ 2) - 1)) :=
    (hterm z₀).trans (single_le_sum (fun z _ => hterm0 z) (mem_univ z₀))
  have h2 : 0 ≤ ∑ z, lmaWeight β (poolMargin d s) z *
      ∫ ξ, (univ.sup' univ_nonempty (fun w => postMargin (d z w) (s z w) (q z w) ξ) -
        postMargin (d z (wstar z)) (s z (wstar z)) (q z (wstar z)) ξ) ∂stdN :=
    sum_nonneg (fun z _ => mul_nonneg (lmaWeight_nonneg _ _ _) (hnn z))
  have hc' : 0 ≤ 1 / c := by positivity
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hc'

/-- **Theorem `thm:lma-properties`(b), strict positivity.**  If `h_z ≥ 0` on the active
challengers and some active challenger `z₀` (`λ_{z₀} > 0`) has `h_{z₀} > 0` and
`r_{z₀,x} > 0`, then `α^LMA(x) > 0`. -/
theorem lma_pos {c β : ℝ} (hc : 0 < c) (d s q : B → W → ℝ) (hs : ∀ z w, 0 < s z w)
    (wstar : B → W) (hstar : ∀ z w, d z w / s z w ≤ d z (wstar z) / s z (wstar z))
    (hq : ∀ z, q z (wstar z) ^ 2 < s z (wstar z) ^ 2)
    (hact : ∀ z, 0 < lmaWeight β (poolMargin d s) z → 0 ≤ d z (wstar z) / s z (wstar z))
    (z₀ : B) (hw : 0 < lmaWeight β (poolMargin d s) z₀)
    (hh : 0 < d z₀ (wstar z₀) / s z₀ (wstar z₀)) (hr : q z₀ (wstar z₀) ≠ 0) :
    0 < lmaAcq c β d s q := by
  refine lt_of_lt_of_le ?_ (lma_lower hc d s q hs wstar hstar hq hact z₀)
  have h1 : 0 < |q z₀ (wstar z₀)| / s z₀ (wstar z₀) :=
    div_pos (abs_pos.mpr hr) (hs z₀ (wstar z₀))
  positivity

omit [Fintype W] [Nonempty W] in
lemma sup'_unit (f : Unit → ℝ) : (univ : Finset Unit).sup' univ_nonempty f = f () :=
  le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_of_eq rfl))
    (Finset.le_sup' f (mem_univ ()))

/-- **Theorem `thm:lma-properties`(a), `eq:lma-exact-pos`: `LMA-CD-Joint` has no concave
drag on tied challengers.**  In the tied configuration of `prop:ma-jensen-drag`(a) (two
challengers with `H_t(z₁, w) = H_t(z₂, w) = h ∈ (0, β)`, correlation `r ∈ (0, 1)` with
`z₁`, `q₂ = 0`, fixed witness `w`),
`α^LMA(x) = (h/(2c)) (1/√(1 - r²) - 1) > 0`, and
`h r²/(4c) ≤ α^LMA(x) ≤ h r²/(4c) + (h/c) r⁴` when `r² ≤ 3/4` (the `O(r⁴)` expansion). -/
theorem lma_tied {c β h r : ℝ} (hc : 0 < c) (hh0 : 0 < h) (hhβ : h < β) (hr0 : 0 < r)
    (hr1 : r < 1) (d s q : Fin 2 → Unit → ℝ) (hs : ∀ z w, 0 < s z w)
    (hd : ∀ z, d z () / s z () = h) (hq0 : |q 0 ()| = r * s 0 ()) (hq1 : q 1 () = 0) :
    lmaAcq c β d s q = h / (2 * c) * (1 / Real.sqrt (1 - r ^ 2) - 1) ∧
      0 < h / (2 * c) * (1 / Real.sqrt (1 - r ^ 2) - 1) ∧
      h * r ^ 2 / (4 * c) ≤ h / (2 * c) * (1 / Real.sqrt (1 - r ^ 2) - 1) ∧
      (r ^ 2 ≤ 3 / 4 → h / (2 * c) * (1 / Real.sqrt (1 - r ^ 2) - 1) ≤
        h * r ^ 2 / (4 * c) + h / c * r ^ 4) := by
  have hr2 := sq_lt_one_of hr0 hr1
  have hge := inv_sqrt_sub_one_ge (sq_nonneg r) hr2
  have hr2pos : 0 < r ^ 2 := by positivity
  have hhc : 0 < h / (2 * c) := by positivity
  refine ⟨?_, by nlinarith, ?_, fun h34 => ?_⟩
  · obtain ⟨hdec, -⟩ := lma_decomposition c β d s q hs (fun _ => ())
      (fun _ _ => le_of_eq rfl)
    rw [hdec]
    have hP : ∀ z, poolMargin d s z = h := fun z => by
      rw [poolMargin_eq d s (fun _ => ()) (fun _ _ => le_of_eq rfl) z]; exact hd z
    have hW : ∀ z, lmaWeight β (poolMargin d s) z = 1 / 2 := by
      intro z
      unfold lmaWeight
      simp only [hP, Fin.sum_univ_two]
      rw [max_eq_left (by linarith)]
      have : (β - h) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp
      norm_num
    have hI : ∀ z, ∫ ξ, (univ.sup' univ_nonempty
        (fun w => postMargin (d z w) (s z w) (q z w) ξ) -
        postMargin (d z ()) (s z ()) (q z ()) ξ) ∂stdN = 0 := by
      intro z
      simp
    have hr0' : |q 0 ()| / s 0 () = r := by
      rw [hq0]; field_simp [(hs 0 ()).ne']
    simp only [hW, hI, hd, mul_zero, sum_const_zero, add_zero, Fin.sum_univ_two, hq1, hr0',
      abs_zero, zero_div]
    norm_num
    ring
  · have e : h * r ^ 2 / (4 * c) = h / (2 * c) * (r ^ 2 / 2) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hge hhc.le
  · have hle := inv_sqrt_sub_one_le (sq_nonneg r) h34
    have e : h * r ^ 2 / (4 * c) + h / c * r ^ 4 =
        h / (2 * c) * (r ^ 2 / 2 + 2 * (r ^ 2) ^ 2) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hle hhc.le

/-- **Theorem `thm:lma-properties`(c), single uncertified challenger and `𝒲_t = {p_t^*}`:**
`α^LMA(x) = (h_t/c) ((1 - r_x²)^{-1/2} - 1)` with `h_t = d/s < β` and `r_x = |q_x|/s`. -/
theorem lma_single {c β : ℝ} (d s q : ℝ) (hs : 0 < s) (hhβ : d / s < β) :
    lmaAcq c β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s) (fun _ _ => q) =
      d / s / c * (1 / Real.sqrt (1 - (|q| / s) ^ 2) - 1) := by
  unfold lmaAcq lmaWeight poolMargin
  simp only [Finset.univ_unique, Finset.sup'_singleton, Finset.sum_singleton]
  rw [max_eq_left (by linarith), div_self (pow_ne_zero 2 (by linarith)), one_mul,
    integral_postMargin]
  rw [sqrt_var_sub hs]
  field_simp

end LMA2

section LMA3

open ProbabilityTheory Real

/-- `a ↦ (h/c) ((1 - a)^{-1/2} - 1)` is strictly increasing on `[0, 1)` (for `h, c > 0`). -/
lemma lma_single_mono {h c a a' : ℝ} (hh : 0 < h) (hc : 0 < c) (ha : a < 1) (ha' : a' < 1) :
    h / c * (1 / Real.sqrt (1 - a) - 1) ≤ h / c * (1 / Real.sqrt (1 - a') - 1) ↔ a ≤ a' := by
  have hw : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hw' : 0 < Real.sqrt (1 - a') := Real.sqrt_pos.mpr (by linarith)
  rw [mul_le_mul_iff_right₀ (div_pos hh hc), sub_le_sub_iff_right, one_div_le_one_div hw hw',
    Real.sqrt_le_sqrt_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Theorem `thm:lma-properties`(c): exact rank-order reduction to `CD-Joint`.**

A single uncertified challenger with contrast `g = g_t` (`d = ε - gᵀ m`, `s² = gᵀ Σ g > 0`,
`h_t = d/s ∈ (0, β)`) and witness pool `{p_t^*}`.  For each candidate query `x` let
`G x = gᵀ Σ φ_x`, `D x = σ_x² + φ_xᵀ Σ φ_x > 0`, so that `q_x = gᵀ v_x = G x / √(D x)` and
`α^CD(x) = (G x)² / (c_x D x)`; assume `q_x² < s²` (Cauchy--Schwarz, `fantasy_corr_le`).
Then

* `r_x² = (c_x / gᵀ Σ g) α^CD(x)` and `α^LMA(x) = (h_t / c_x)((1 - r_x²)^{-1/2} - 1)`;
* under equal costs, `α^LMA(x) ≤ α^LMA(x') ⟺ α^CD(x) ≤ α^CD(x')`, hence the two scores have
  the same maximisers over any candidate set;
* under general costs, `(h_t / (2 gᵀΣg)) α^CD(x) ≤ α^LMA(x) ≤ (h_t / (2 gᵀΣg)) α^CD(x)
  + 2 (h_t / c_x) r_x⁴` when `r_x² ≤ 3/4`. -/
theorem lma_cd_reduction {X : Type*} {β d s : ℝ} (hs : 0 < s) (hh0 : 0 < d / s)
    (hhβ : d / s < β) (c G D : X → ℝ) (hc : ∀ x, 0 < c x) (hD : ∀ x, 0 < D x)
    (hq : ∀ x, (G x / Real.sqrt (D x)) ^ 2 < s ^ 2) :
    (∀ x, (|G x / Real.sqrt (D x)| / s) ^ 2 = c x / s ^ 2 * (G x ^ 2 / (c x * D x))) ∧
    (∀ x, lmaAcq (c x) β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s)
        (fun _ _ => G x / Real.sqrt (D x)) =
      d / s / c x * (1 / Real.sqrt (1 - c x / s ^ 2 * (G x ^ 2 / (c x * D x))) - 1)) ∧
    (∀ x x', c x = c x' →
      (lmaAcq (c x) β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s)
          (fun _ _ => G x / Real.sqrt (D x)) ≤
        lmaAcq (c x') β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s)
          (fun _ _ => G x' / Real.sqrt (D x')) ↔
        G x ^ 2 / (c x * D x) ≤ G x' ^ 2 / (c x' * D x'))) ∧
    (∀ x, d / s / (2 * s ^ 2) * (G x ^ 2 / (c x * D x)) ≤
        lmaAcq (c x) β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s)
          (fun _ _ => G x / Real.sqrt (D x)) ∧
      (c x / s ^ 2 * (G x ^ 2 / (c x * D x)) ≤ 3 / 4 →
        lmaAcq (c x) β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s)
          (fun _ _ => G x / Real.sqrt (D x)) ≤
        d / s / (2 * s ^ 2) * (G x ^ 2 / (c x * D x)) +
          2 * (d / s / c x) * (c x / s ^ 2 * (G x ^ 2 / (c x * D x))) ^ 2)) := by
  have hr : ∀ x, (|G x / Real.sqrt (D x)| / s) ^ 2 =
      c x / s ^ 2 * (G x ^ 2 / (c x * D x)) := by
    intro x
    rw [div_pow, sq_abs, div_pow, Real.sq_sqrt (hD x).le]
    have := (hc x).ne'
    have := (hD x).ne'
    field_simp
  have hlt : ∀ x, c x / s ^ 2 * (G x ^ 2 / (c x * D x)) < 1 := by
    intro x
    rw [← hr x]
    exact corr_sq_lt_one hs (hq x)
  have hnn : ∀ x, 0 ≤ c x / s ^ 2 * (G x ^ 2 / (c x * D x)) := by
    intro x
    rw [← hr x]
    positivity
  have hval : ∀ x, lmaAcq (c x) β (fun (_ : Unit) (_ : Unit) => d) (fun _ _ => s)
        (fun _ _ => G x / Real.sqrt (D x)) =
      d / s / c x * (1 / Real.sqrt (1 - c x / s ^ 2 * (G x ^ 2 / (c x * D x))) - 1) := by
    intro x
    rw [lma_single d s _ hs hhβ, hr x]
  refine ⟨hr, hval, fun x x' hcc => ?_, fun x => ⟨?_, fun h34 => ?_⟩⟩
  · rw [hval x, hval x', ← hcc, lma_single_mono hh0 (hc x) (hlt x) (by rw [hcc]; exact hlt x'),
      hcc]
    have hpos : 0 < c x' / s ^ 2 := div_pos (hc x') (by positivity)
    rw [mul_le_mul_iff_right₀ hpos]
  · rw [hval x]
    have h1 := inv_sqrt_sub_one_ge (hnn x) (hlt x)
    have hpos : 0 ≤ d / s / c x := div_nonneg hh0.le (hc x).le
    have e : d / s / (2 * s ^ 2) * (G x ^ 2 / (c x * D x)) =
        d / s / c x * (c x / s ^ 2 * (G x ^ 2 / (c x * D x)) / 2) := by
      have := (hc x).ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hpos
  · rw [hval x]
    have h1 := inv_sqrt_sub_one_le (hnn x) h34
    have hpos : 0 ≤ d / s / c x := div_nonneg hh0.le (hc x).le
    have e : d / s / (2 * s ^ 2) * (G x ^ 2 / (c x * D x)) +
          2 * (d / s / c x) * (c x / s ^ 2 * (G x ^ 2 / (c x * D x))) ^ 2 =
        d / s / c x * (c x / s ^ 2 * (G x ^ 2 / (c x * D x)) / 2 +
          2 * (c x / s ^ 2 * (G x ^ 2 / (c x * D x))) ^ 2) := by
      have := (hc x).ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hpos

/-- **Cauchy--Schwarz bound on the contrast correlation** (proof of
`thm:lma-properties`(c)).  For a symmetric positive semidefinite `Σ`, a query with feature
`φ` and noise variance `σ² > 0`, and `a_x = φᵀΣφ / (σ² + φᵀΣφ) ∈ [0, 1)`, every contrast `g`
satisfies `q_{g,x}² = (gᵀ v_x)² ≤ a_x · gᵀ Σ g` (i.e. `r_{g,x} ≤ √a_x`). -/
theorem fantasy_corr_le {n : Type*} [Fintype n] [DecidableEq n] {Sg : Matrix n n ℝ} (hsymm : Sgᵀ = Sg)
    (hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ Sg *ᵥ v) (g φ : n → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    0 ≤ (φ ⬝ᵥ Sg *ᵥ φ) / (σ2 + φ ⬝ᵥ Sg *ᵥ φ) ∧
    (φ ⬝ᵥ Sg *ᵥ φ) / (σ2 + φ ⬝ᵥ Sg *ᵥ φ) < 1 ∧
    ((g ⬝ᵥ Sg *ᵥ φ) / Real.sqrt (σ2 + φ ⬝ᵥ Sg *ᵥ φ)) ^ 2 ≤
      (φ ⬝ᵥ Sg *ᵥ φ) / (σ2 + φ ⬝ᵥ Sg *ᵥ φ) * (g ⬝ᵥ Sg *ᵥ g) := by
  have hP := hpsd φ
  have hD : 0 < σ2 + φ ⬝ᵥ Sg *ᵥ φ := by linarith
  refine ⟨div_nonneg hP hD.le, (div_lt_one hD).mpr (by linarith), ?_⟩
  rw [div_pow, Real.sq_sqrt hD.le, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hD.le
  have := cauchy_schwarz_matrix hsymm hpsd g φ
  linarith

/-- Pointwise bound in the proof of `eq:lma-nonstall`. -/
lemma postMargin_sub_le {d s q a Hbar : ℝ} (hs : 0 < s) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq : q ^ 2 ≤ a * s ^ 2) (hH : |d / s| ≤ Hbar) (ξ : ℝ) :
    postMargin d s q ξ - d / s ≤
      Hbar * (1 / Real.sqrt (1 - a) - 1) + Real.sqrt a / Real.sqrt (1 - a) * |ξ| := by
  have hw : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hvar : (1 - a) * s ^ 2 ≤ s ^ 2 - q ^ 2 := by linarith
  have hvpos : 0 < s ^ 2 - q ^ 2 := lt_of_lt_of_le (by positivity) hvar
  have hD : 0 < Real.sqrt (s ^ 2 - q ^ 2) := Real.sqrt_pos.mpr hvpos
  have hDge : Real.sqrt (1 - a) * s ≤ Real.sqrt (s ^ 2 - q ^ 2) := by
    have := Real.sqrt_le_sqrt hvar
    rwa [Real.sqrt_mul (by linarith), Real.sqrt_sq hs.le] at this
  have hDle : Real.sqrt (s ^ 2 - q ^ 2) ≤ s := by
    rw [Real.sqrt_le_left hs.le]
    nlinarith [sq_nonneg q]
  have hqabs : |q| ≤ Real.sqrt a * s := by
    have := Real.sqrt_le_sqrt hq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha0, Real.sqrt_sq hs.le] at this
  set Dv := Real.sqrt (s ^ 2 - q ^ 2) with hDv
  set w := Real.sqrt (1 - a) with hwdef
  have e : postMargin d s q ξ - d / s = d / s * (s / Dv - 1) - ξ * (q / Dv) := by
    unfold postMargin
    rw [← hDv]
    field_simp
    ring
  have h1 : 0 ≤ s / Dv - 1 := by
    rw [sub_nonneg, le_div_iff₀ hD]; linarith
  have h2 : s / Dv - 1 ≤ 1 / w - 1 := by
    rw [sub_le_sub_iff_right, div_le_div_iff₀ hD hw]
    linarith
  have hH0 : 0 ≤ Hbar := (abs_nonneg _).trans hH
  have h3 : d / s * (s / Dv - 1) ≤ Hbar * (1 / w - 1) :=
    calc d / s * (s / Dv - 1) ≤ |d / s| * (s / Dv - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h1
      _ ≤ Hbar * (1 / w - 1) := mul_le_mul hH h2 h1 hH0
  have h4 : -(ξ * (q / Dv)) ≤ Real.sqrt a / w * |ξ| := by
    have h5 : |q| / Dv ≤ Real.sqrt a / w := by
      rw [div_le_div_iff₀ hD hw]
      have hsa := Real.sqrt_nonneg a
      nlinarith [abs_nonneg q]
    calc -(ξ * (q / Dv)) ≤ |ξ * (q / Dv)| := neg_le_abs _
      _ = |q| / Dv * |ξ| := by rw [abs_mul, abs_div, abs_of_pos hD]; ring
      _ ≤ Real.sqrt a / w * |ξ| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  rw [e]
  linarith

/-- **Theorem `thm:lma-properties`(c), `eq:lma-nonstall`: non-stalling bound.**  If every
pool contrast has correlation at most `√a` with the query (`q² ≤ a s²`, `a = a_x ∈ [0, 1)`
by `fantasy_corr_le`) and `|H_t(z, w)| ≤ H̄`, then
`α^LMA(x) ≤ (1/c) (H̄ (1/√(1 - a) - 1) + √(2/π) √a / √(1 - a))`. -/
theorem lma_nonstall {B W : Type*} [Fintype B] [Fintype W] [Nonempty W] {c β a Hbar : ℝ}
    (hc : 0 < c) (ha0 : 0 ≤ a) (ha1 : a < 1) (hHbar : 0 ≤ Hbar) (d s q : B → W → ℝ)
    (hs : ∀ z w, 0 < s z w) (hq : ∀ z w, q z w ^ 2 ≤ a * s z w ^ 2)
    (hH : ∀ z w, |d z w / s z w| ≤ Hbar) :
    lmaAcq c β d s q ≤ 1 / c * (Hbar * (1 / Real.sqrt (1 - a) - 1) +
      Real.sqrt (2 / π) * (Real.sqrt a / Real.sqrt (1 - a))) := by
  have hw : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hK1 : 0 ≤ 1 / Real.sqrt (1 - a) - 1 := by
    have := inv_sqrt_sub_one_ge ha0 ha1
    linarith
  have hK0 : 0 ≤ Hbar * (1 / Real.sqrt (1 - a) - 1) +
      Real.sqrt (2 / π) * (Real.sqrt a / Real.sqrt (1 - a)) :=
    add_nonneg (mul_nonneg hHbar hK1) (by positivity)
  have hz : ∀ z, ∫ ξ, univ.sup' univ_nonempty
      (fun w => postMargin (d z w) (s z w) (q z w) ξ) ∂stdN - poolMargin d s z ≤
      Hbar * (1 / Real.sqrt (1 - a) - 1) +
        Real.sqrt (2 / π) * (Real.sqrt a / Real.sqrt (1 - a)) := by
    intro z
    have hpt : ∀ ξ, univ.sup' univ_nonempty
        (fun w => postMargin (d z w) (s z w) (q z w) ξ) ≤
        poolMargin d s z + (Hbar * (1 / Real.sqrt (1 - a) - 1) +
          Real.sqrt a / Real.sqrt (1 - a) * |ξ|) := by
      intro ξ
      refine Finset.sup'_le _ _ (fun w _ => ?_)
      have h1 := postMargin_sub_le (hs z w) ha0 ha1 (hq z w) (hH z w) ξ
      have h2 : d z w / s z w ≤ poolMargin d s z :=
        Finset.le_sup' (fun w => d z w / s z w) (mem_univ w)
      linarith
    have hI2 : Integrable (fun ξ : ℝ => Hbar * (1 / Real.sqrt (1 - a) - 1) +
        Real.sqrt a / Real.sqrt (1 - a) * |ξ|) stdN :=
      (integrable_const _).add (integrable_abs_stdN.const_mul _)
    have hI1 : Integrable (fun ξ : ℝ => poolMargin d s z +
        (Hbar * (1 / Real.sqrt (1 - a) - 1) + Real.sqrt a / Real.sqrt (1 - a) * |ξ|)) stdN :=
      (integrable_const _).add hI2
    have hint := integral_mono (integrable_supPost (d z) (s z) (q z)) hI1 hpt
    have hval : ∫ ξ : ℝ, (poolMargin d s z +
        (Hbar * (1 / Real.sqrt (1 - a) - 1) + Real.sqrt a / Real.sqrt (1 - a) * |ξ|)) ∂stdN =
        poolMargin d s z + (Hbar * (1 / Real.sqrt (1 - a) - 1) +
          Real.sqrt a / Real.sqrt (1 - a) * Real.sqrt (2 / π)) := by
      rw [integral_add (integrable_const _) hI2,
        integral_add (integrable_const _) (integrable_abs_stdN.const_mul _)]
      simp only [integral_const_mul, integral_abs_stdN]
      simp
    rw [hval] at hint
    linarith
  unfold lmaAcq
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ z, lmaWeight β (poolMargin d s) z *
        (∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d z w) (s z w) (q z w) ξ) ∂stdN -
          poolMargin d s z)
      ≤ ∑ z, lmaWeight β (poolMargin d s) z *
          (Hbar * (1 / Real.sqrt (1 - a) - 1) +
            Real.sqrt (2 / π) * (Real.sqrt a / Real.sqrt (1 - a))) :=
        sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hz z) (lmaWeight_nonneg _ _ _))
    _ = (∑ z, lmaWeight β (poolMargin d s) z) *
          (Hbar * (1 / Real.sqrt (1 - a) - 1) +
            Real.sqrt (2 / π) * (Real.sqrt a / Real.sqrt (1 - a))) := by rw [sum_mul]
    _ ≤ 1 * (Hbar * (1 / Real.sqrt (1 - a) - 1) +
            Real.sqrt (2 / π) * (Real.sqrt a / Real.sqrt (1 - a))) :=
        mul_le_mul_of_nonneg_right (sum_lmaWeight_le_one _ _) hK0
    _ = _ := one_mul _

/-- **Theorem `thm:lma-properties`(c): a positive `LMA` score forces positive information.**
Under the hypotheses of `lma_nonstall`, `α^LMA(x) > 0` implies `a_x > 0`. -/
theorem lma_pos_forces_info {B W : Type*} [Fintype B] [Fintype W] [Nonempty W]
    {c β a Hbar : ℝ} (hc : 0 < c) (ha0 : 0 ≤ a) (ha1 : a < 1) (hHbar : 0 ≤ Hbar)
    (d s q : B → W → ℝ) (hs : ∀ z w, 0 < s z w) (hq : ∀ z w, q z w ^ 2 ≤ a * s z w ^ 2)
    (hH : ∀ z w, |d z w / s z w| ≤ Hbar) (hpos : 0 < lmaAcq c β d s q) : 0 < a := by
  rcases ha0.eq_or_lt with h0 | h0
  · exfalso
    have h := lma_nonstall (β := β) hc ha0 ha1 hHbar d s q hs hq hH
    rw [← h0] at h
    simp at h
    linarith
  · exact h0

/-- **Theorem `thm:lma-properties`(c): information-determinant gain.**  In the fixed-feature
unit-noise model (`Σ_t = V_t⁻¹`, `σ_x² = 1`), `a_x = ‖φ_x‖²_{V⁻¹} / (1 + ‖φ_x‖²_{V⁻¹})` and
`log (det V_{t+1} / det V_t) = -log (1 - a_x)`, which is `> 0` when `a_x > 0`. -/
theorem logdet_gain {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℝ} {lam : ℝ}
    (hV : Coercive V lam) (hlam : 0 < lam) (φ : n → ℝ) :
    Real.log ((V + vecMulVec φ φ).det / V.det) =
        -Real.log (1 - qinv V φ / (1 + qinv V φ)) ∧
      (0 < qinv V φ / (1 + qinv V φ) →
        0 < Real.log ((V + vecMulVec φ φ).det / V.det)) := by
  have hP : 0 ≤ qinv V φ := hV.qinv_nonneg hlam φ
  have hdet : V.det ≠ 0 := (hV.isUnit_det hlam).ne_zero
  have e : (V + vecMulVec φ φ).det / V.det = 1 + qinv V φ := by
    rw [hV.det_rank_one hlam, mul_div_cancel_left₀ _ hdet]
  have e2 : 1 - qinv V φ / (1 + qinv V φ) = (1 + qinv V φ)⁻¹ := by
    field_simp
    ring
  rw [e, e2, Real.log_inv, neg_neg]
  refine ⟨rfl, fun h => Real.log_pos ?_⟩
  have : 0 < qinv V φ := by
    by_contra hcon
    have h0 : qinv V φ = 0 := le_antisymm (not_lt.mp hcon) hP
    rw [h0] at h
    simp at h
  linarith

end LMA3

/-! ### `thm:adaptive-smooth-cd`(a): the smooth log-sum-exp margin -/

section LSE

open Real

variable {B : Type*} [Fintype B] [Nonempty B]

/-- **The smooth certification margin `H_t^{(κ)}(a)` of `eq:smooth-lse-margin`** as a
function of the challenger margins `h = (h_z)_{z ∈ B_a}`:
`-κ log ((1/|B_a|) ∑_z e^{-h_z/κ})`. -/
noncomputable def lseMargin (κ : ℝ) (h : B → ℝ) : ℝ :=
  -κ * Real.log (1 / (Fintype.card B : ℝ) * ∑ z, Real.exp (-h z / κ))

/-- The softmax weights `π_t^{(κ)}(z) = e^{-h_z/κ} / ∑_{z'} e^{-h_{z'}/κ}`. -/
noncomputable def softmaxWeight (κ : ℝ) (h : B → ℝ) (z : B) : ℝ :=
  Real.exp (-h z / κ) / ∑ z', Real.exp (-h z' / κ)

lemma sum_exp_pos (κ : ℝ) (h : B → ℝ) : 0 < ∑ z, Real.exp (-h z / κ) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- **Theorem `thm:adaptive-smooth-cd`(a), smoothness bracket:**
`min_z h_z ≤ H^{(κ)} ≤ min_z h_z + κ log |B_a|` for every `κ > 0`. -/
theorem lse_bracket {κ : ℝ} (hκ : 0 < κ) (h : B → ℝ) :
    univ.inf' univ_nonempty h ≤ lseMargin κ h ∧
      lseMargin κ h ≤ univ.inf' univ_nonempty h + κ * Real.log (Fintype.card B) := by
  obtain ⟨z0, -, hz0⟩ := Finset.exists_mem_eq_inf' univ_nonempty h
  set hmin := univ.inf' univ_nonempty h with hmindef
  have hmin_le : ∀ z, hmin ≤ h z := fun z => Finset.inf'_le h (mem_univ z)
  have hN : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hS := sum_exp_pos κ h
  have hlow : Real.exp (-hmin / κ) ≤ ∑ z, Real.exp (-h z / κ) := by
    rw [hz0]
    exact single_le_sum (f := fun z => Real.exp (-h z / κ))
      (fun z _ => (Real.exp_pos _).le) (mem_univ z0)
  have hup : ∑ z, Real.exp (-h z / κ) ≤ Fintype.card B * Real.exp (-hmin / κ) := by
    have := Finset.sum_le_card_nsmul univ (fun z => Real.exp (-h z / κ))
      (Real.exp (-hmin / κ)) (fun z _ => Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith [hmin_le z]) hκ.le))
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have hlog : Real.log (1 / (Fintype.card B : ℝ) * ∑ z, Real.exp (-h z / κ)) =
      Real.log (∑ z, Real.exp (-h z / κ)) - Real.log (Fintype.card B) := by
    rw [Real.log_mul (by positivity) hS.ne', one_div, Real.log_inv]
    ring
  have h1 : -hmin / κ ≤ Real.log (∑ z, Real.exp (-h z / κ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlow
    rwa [Real.log_exp] at this
  have h2 : Real.log (∑ z, Real.exp (-h z / κ)) ≤
      Real.log (Fintype.card B) + -hmin / κ := by
    have := Real.log_le_log hS hup
    rwa [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have e : κ * (-hmin / κ) = -hmin := by field_simp
  unfold lseMargin
  rw [hlog]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hκ.le]

/-- **Theorem `thm:adaptive-smooth-cd`(a), softmax gradient:** the derivative of
`H^{(κ)}` at `h` in any direction `v` is `∑_z π^{(κ)}(z) v_z`. -/
theorem lse_hasDerivAt {κ : ℝ} (hκ : κ ≠ 0) (h v : B → ℝ) :
    HasDerivAt (fun t : ℝ => lseMargin κ (fun z => h z + t * v z))
      (∑ z, softmaxWeight κ h z * v z) 0 := by
  have hS := sum_exp_pos κ h
  have hN : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ z, HasDerivAt (fun t : ℝ => Real.exp (-(h z + t * v z) / κ))
      (Real.exp (-h z / κ) * (-v z / κ)) 0 := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => -(h z + t * v z) / κ) (-v z / κ) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (v z)).const_add (h z)).neg).div_const κ
      simpa using this
    have := h1.exp
    simpa using this
  have hsum : HasDerivAt (fun t : ℝ => ∑ z, Real.exp (-(h z + t * v z) / κ))
      (∑ z, Real.exp (-h z / κ) * (-v z / κ)) 0 :=
    HasDerivAt.fun_sum (fun z _ => hterm z)
  have hne : 1 / (Fintype.card B : ℝ) * ∑ z, Real.exp (-(h z + 0 * v z) / κ) ≠ 0 := by
    simp only [zero_mul, add_zero]
    positivity
  have hfin := ((hsum.const_mul (1 / (Fintype.card B : ℝ))).log hne).const_mul (-κ)
  unfold lseMargin
  convert hfin using 1
  simp only [zero_mul, add_zero]
  unfold softmaxWeight
  have e1 : ∑ z, Real.exp (-h z / κ) * (-v z / κ) =
      -(∑ z, Real.exp (-h z / κ) * v z) / κ := by
    rw [neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl (fun z _ => by ring)
  have e2 : ∑ z, Real.exp (-h z / κ) / (∑ z', Real.exp (-h z' / κ)) * v z =
      (∑ z, Real.exp (-h z / κ) * v z) / ∑ z', Real.exp (-h z' / κ) := by
    rw [sum_div]
    exact sum_congr rfl (fun z _ => by ring)
  rw [e1, e2]
  field_simp

/-- **Theorem `thm:adaptive-smooth-cd`(a), smoothness:** `H^{(κ)}` is `C^n` in `h` for
every order `n` (including `n = ∞` and analytic). -/
theorem lse_contDiff (κ : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (lseMargin (B := B) κ) := by
  unfold lseMargin
  refine contDiff_const.mul (ContDiff.log (contDiff_const.mul (ContDiff.sum (fun z _ => ?_)))
    (fun h => ?_))
  · fun_prop
  · have hN : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
    have := sum_exp_pos κ h
    positivity

end LSE

/-! ## Part 4: `thm:mixture-sparsity` -/

section Maurey

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The i.i.d. product weights sum to one. -/
lemma prod_weight_sum (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    ∑ y : Fin k → ι, ∏ j, p (y j) = 1 := by
  have h := Finset.prod_univ_sum (fun (_ : Fin k) => (univ : Finset ι)) (fun _ i => p i)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [hp]

/-- One-coordinate marginal of the product weights. -/
lemma marg1 (p : ι → ℝ) (hp : ∑ i, p i = 1) (j : Fin k) (f : ι → ℝ) :
    ∑ y : Fin k → ι, (∏ i, p (y i)) * f (y j) = ∑ a, p a * f a := by
  have h : ∀ y : Fin k → ι, (∏ i, p (y i)) * f (y j) =
      ∏ i, (p (y i) * if i = j then f (y i) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [h]
  have h2 := Finset.prod_univ_sum (fun (_ : Fin k) => (univ : Finset ι))
    (fun i a => p a * if i = j then f a else 1)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, Finset.prod_eq_single j (fun i _ hij => by simp [hij, hp]) (by simp)]
  simp

/-- Two-coordinate marginal of the product weights (independence), product form. -/
lemma marg2' (p : ι → ℝ) (hp : ∑ i, p i = 1) {j l : Fin k} (hjl : j ≠ l) (f g : ι → ℝ) :
    ∑ y : Fin k → ι, (∏ i, p (y i)) * (f (y j) * g (y l)) =
      (∑ a, p a * f a) * ∑ a, p a * g a := by
  have h : ∀ y : Fin k → ι, (∏ i, p (y i)) * (f (y j) * g (y l)) =
      ∏ i, (p (y i) * ((if i = j then f (y i) else 1) * if i = l then g (y i) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp
  simp_rw [h]
  have h2 := Finset.prod_univ_sum (fun (_ : Fin k) => (univ : Finset ι))
    (fun i a => p a * ((if i = j then f a else 1) * if i = l then g a else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, Finset.prod_eq_mul j l hjl
    (fun i _ hi => by simp [hi.1, hi.2, hp]) (by simp) (by simp)]
  simp [hjl, hjl.symm]

/-- Two-coordinate marginal for an arbitrary function of the two coordinates. -/
lemma marg2 (p : ι → ℝ) (hp : ∑ i, p i = 1) {j l : Fin k} (hjl : j ≠ l) (Φ : ι → ι → ℝ) :
    ∑ y : Fin k → ι, (∏ i, p (y i)) * Φ (y j) (y l) =
      ∑ a, ∑ b, p a * p b * Φ a b := by
  have h : ∀ y : Fin k → ι, (∏ i, p (y i)) * Φ (y j) (y l) =
      ∑ a, ∑ b, Φ a b * ((∏ i, p (y i)) *
        ((if y j = a then (1 : ℝ) else 0) * if y l = b then (1 : ℝ) else 0)) := by
    intro y
    simp [Finset.sum_ite_eq, mul_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [← Finset.mul_sum, marg2' p hp hjl (fun c => if c = a then (1 : ℝ) else 0)
    (fun c => if c = b then (1 : ℝ) else 0)]
  simp
  ring

/-- The empirical mixture `p̂ = (1/k) ∑_j δ_{y_j}` of a `k`-tuple of atoms. -/
noncomputable def empMix (y : Fin k → ι) (i : ι) : ℝ :=
  1 / (k : ℝ) * ∑ j, if y j = i then (1 : ℝ) else 0

lemma sum_empMix_mul (y : Fin k → ι) (f : ι → ℝ) :
    ∑ i, empMix y i * f i = 1 / (k : ℝ) * ∑ j, f (y j) := by
  unfold empMix
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma sum_empMix_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y : Fin k → ι) (c : ι → F) :
    ∑ i, empMix y i • c i = (1 / (k : ℝ)) • ∑ j, c (y j) := by
  unfold empMix
  simp_rw [mul_smul, ← Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp

lemma empMix_mem_simplex (hk : 1 ≤ k) (y : Fin k → ι) : empMix y ∈ simplex ι := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun i => ?_, ?_⟩
  · unfold empMix
    exact mul_nonneg (by positivity) (sum_nonneg (fun j _ => by split_ifs <;> norm_num))
  · have := sum_empMix_mul y (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this]
    simp
    field_simp

lemma empMix_support_card (y : Fin k → ι) :
    (univ.filter (fun i => empMix y i ≠ 0)).card ≤ k := by
  have hsub : univ.filter (fun i => empMix y i ≠ 0) ⊆ univ.image y := by
    intro i hi
    rw [mem_filter] at hi
    by_contra hni
    apply hi.2
    unfold empMix
    have : ∀ j, y j ≠ i := fun j hj => hni (mem_image.mpr ⟨j, mem_univ _, hj⟩)
    simp [this]
  calc (univ.filter (fun i => empMix y i ≠ 0)).card ≤ (univ.image y).card :=
        Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

/-- A weighted average is at least one of its terms. -/
lemma exists_le_weighted {α : Type*} [Fintype α] (ω f : α → ℝ) (hω : ∀ y, 0 ≤ ω y)
    (hsum : ∑ y, ω y = 1) : ∃ y, f y ≤ ∑ y, ω y * f y := by
  by_contra hcon
  push Not at hcon
  have hex : ∃ y ∈ (univ : Finset α), 0 < ω y := by
    by_contra h
    push Not at h
    have : ∑ y, ω y = 0 := sum_eq_zero (fun y hy => le_antisymm (h y hy) (hω y))
    rw [this] at hsum
    exact zero_ne_one hsum
  obtain ⟨y0, -, hy0⟩ := hex
  have hlt : ∑ y, ω y * (∑ y, ω y * f y) < ∑ y, ω y * f y :=
    sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hcon y).le (hω y))
      ⟨y0, mem_univ _, mul_lt_mul_of_pos_left (hcon y0) hy0⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  exact lt_irrefl _ hlt

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Second moment of the empirical mixture: for i.i.d. atoms `Y_j ∼ p`,
`E ‖(1/k) ∑_j c_{Y_j}‖² = ‖c̄‖² + σ²/k` with `c̄ = ∑ p_a c_a`, `σ² = ∑ p_a ‖c_a - c̄‖²`. -/
lemma second_moment (hk : 1 ≤ k) (p : ι → ℝ) (hp : ∑ i, p i = 1) (c : ι → F) :
    ∑ y : Fin k → ι, (∏ i, p (y i)) * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖ ^ 2 =
      ‖∑ a, p a • c a‖ ^ 2 + (∑ a, p a * ‖c a - ∑ b, p b • c b‖ ^ 2) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set cbar := ∑ a, p a • c a with hcbar
  set e : ι → F := fun a => c a - cbar with he
  have hmean : ∑ a, p a • e a = 0 := by
    simp only [he, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]
    rw [← hcbar, sub_self]
  have hX : ∀ y : Fin k → ι, (1 / (k : ℝ)) • ∑ j, c (y j) =
      cbar + (1 / (k : ℝ)) • ∑ j, e (y j) := by
    intro y
    have hsum : ∑ j, e (y j) = ∑ j, c (y j) - (k : ℝ) • cbar := by
      simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      rw [Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hk'.ne', one_smul]
    abel
  have hsq : ∀ y : Fin k → ι, ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖ ^ 2 =
      ‖cbar‖ ^ 2 + 2 / k * ∑ j, ⟪cbar, e (y j)⟫ +
        1 / (k : ℝ) ^ 2 * ∑ j, ∑ l, ⟪e (y j), e (y l)⟫ := by
    intro y
    rw [hX y, norm_add_sq_real, real_inner_smul_right, inner_sum, norm_smul, mul_pow,
      ← real_inner_self_eq_norm_sq (∑ j, e (y j)), sum_inner]
    simp_rw [inner_sum]
    rw [Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hsq, mul_add, Finset.sum_add_distrib]
  have t1 : ∑ y : Fin k → ι, (∏ i, p (y i)) * ‖cbar‖ ^ 2 = ‖cbar‖ ^ 2 := by
    rw [← Finset.sum_mul, prod_weight_sum p hp, one_mul]
  have t2 : ∑ y : Fin k → ι, (∏ i, p (y i)) * (2 / k * ∑ j, ⟪cbar, e (y j)⟫) = 0 := by
    have h : ∀ y : Fin k → ι, (∏ i, p (y i)) * (2 / k * ∑ j, ⟪cbar, e (y j)⟫) =
        2 / k * ∑ j, (∏ i, p (y i)) * ⟪cbar, e (y j)⟫ := by
      intro y; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    simp_rw [h]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∀ j : Fin k, ∑ y : Fin k → ι, (∏ i, p (y i)) * ⟪cbar, e (y j)⟫ = 0 := by
      intro j
      rw [marg1 p hp j (fun a => ⟪cbar, e a⟫)]
      have : ∑ a, p a * ⟪cbar, e a⟫ = ⟪cbar, ∑ a, p a • e a⟫ := by
        rw [inner_sum]
        exact sum_congr rfl (fun a _ => by rw [real_inner_smul_right])
      rw [this, hmean, inner_zero_right]
    simp [h0]
  have t3 : ∑ y : Fin k → ι, (∏ i, p (y i)) *
      (1 / (k : ℝ) ^ 2 * ∑ j, ∑ l, ⟪e (y j), e (y l)⟫) =
      (∑ a, p a * ‖e a‖ ^ 2) / k := by
    have h : ∀ y : Fin k → ι, (∏ i, p (y i)) *
        (1 / (k : ℝ) ^ 2 * ∑ j, ∑ l, ⟪e (y j), e (y l)⟫) =
        1 / (k : ℝ) ^ 2 * ∑ j, ∑ l, (∏ i, p (y i)) * ⟪e (y j), e (y l)⟫ := by
      intro y
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact sum_congr rfl (fun l _ => by ring)
    simp_rw [h]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hjl : ∀ j l : Fin k, ∑ y : Fin k → ι, (∏ i, p (y i)) * ⟪e (y j), e (y l)⟫ =
        if j = l then ∑ a, p a * ‖e a‖ ^ 2 else 0 := by
      intro j l
      by_cases h : j = l
      · subst h
        simp only [↓reduceIte]
        rw [marg1 p hp j (fun a => ⟪e a, e a⟫)]
        exact sum_congr rfl (fun a _ => by rw [real_inner_self_eq_norm_sq])
      · simp only [h, ↓reduceIte]
        rw [marg2 p hp h (fun a b => ⟪e a, e b⟫)]
        have : ∑ a, ∑ b, p a * p b * ⟪e a, e b⟫ =
            ⟪∑ a, p a • e a, ∑ b, p b • e b⟫ := by
          rw [sum_inner]
          refine sum_congr rfl (fun a _ => ?_)
          rw [inner_sum]
          refine sum_congr rfl (fun b _ => ?_)
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
        rw [this, hmean, inner_zero_left]
    have h3 : ∀ j : Fin k, ∑ y : Fin k → ι,
        ∑ l, (∏ i, p (y i)) * ⟪e (y j), e (y l)⟫ = ∑ a, p a * ‖e a‖ ^ 2 := by
      intro j
      rw [Finset.sum_comm]
      simp_rw [hjl]
      simp
    simp_rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [t1, t2, t3, add_zero]

end Maurey

section Sparsity

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Approximate Carathéodory / Maurey, abstract form.**  For every `p ∈ Δ(ι)` and
`k ≥ 1` there is a `k`-sparse mixture `p'` (the empirical mixture of some `k` atoms) with
`∑ p'_y b_y + β ‖∑ p'_y c_y‖ ≤ ∑ p_y b_y + β √(‖c̄‖² + σ²/k)`, `c̄ = ∑ p_y c_y`,
`σ² = ∑ p_y ‖c_y - c̄‖²`. -/
theorem maurey_exists {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}
    (hk : 1 ≤ k) (b : ι → ℝ) (c : ι → F) {β : ℝ} (hβ : 0 ≤ β) {p : ι → ℝ}
    (hp : p ∈ simplex ι) :
    ∃ p' ∈ simplex ι, (univ.filter (fun i => p' i ≠ 0)).card ≤ k ∧
      dualObj b c β p' ≤ ∑ a, p a * b a + β * Real.sqrt (‖∑ a, p a • c a‖ ^ 2 +
        (∑ a, p a * ‖c a - ∑ b', p b' • c b'‖ ^ 2) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set ω : (Fin k → ι) → ℝ := fun y => ∏ i, p (y i) with hω
  have hω0 : ∀ y, 0 ≤ ω y := fun y => Finset.prod_nonneg (fun i _ => hp.1 (y i))
  have hω1 : ∑ y, ω y = 1 := prod_weight_sum p hp.2
  obtain ⟨y, hy⟩ := exists_le_weighted ω (fun y => dualObj b c β (empMix y)) hω0 hω1
  refine ⟨empMix y, empMix_mem_simplex hk y, empMix_support_card y, hy.trans ?_⟩
  have hf : ∀ y : Fin k → ι, dualObj b c β (empMix y) =
      1 / (k : ℝ) * ∑ j, b (y j) + β * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖ := by
    intro y
    unfold dualObj
    rw [sum_empMix_mul, sum_empMix_smul]
  simp_rw [hf, mul_add, Finset.sum_add_distrib]
  have t1 : ∑ y : Fin k → ι, ω y * (1 / (k : ℝ) * ∑ j, b (y j)) = ∑ a, p a * b a := by
    have h : ∀ y : Fin k → ι, ω y * (1 / (k : ℝ) * ∑ j, b (y j)) =
        1 / (k : ℝ) * ∑ j, ω y * b (y j) := by
      intro y
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    simp_rw [h]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hω, marg1 p hp.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have t2 : ∑ y : Fin k → ι, ω y * (β * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖) ≤
      β * Real.sqrt (‖∑ a, p a • c a‖ ^ 2 +
        (∑ a, p a * ‖c a - ∑ b', p b' • c b'‖ ^ 2) / k) := by
    have h : ∀ y : Fin k → ι, ω y * (β * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖) =
        β * (ω y * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖) := fun y => by ring
    simp_rw [h]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    rw [← second_moment hk p hp.2 c]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k → ι))
      (fun y => Real.sqrt (ω y))
      (fun y => Real.sqrt (ω y) * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖)
    have e1 : ∀ y : Fin k → ι, Real.sqrt (ω y) *
        (Real.sqrt (ω y) * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖) =
        ω y * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖ := by
      intro y
      rw [← mul_assoc, Real.mul_self_sqrt (hω0 y)]
    have e2 : ∀ y : Fin k → ι, Real.sqrt (ω y) ^ 2 = ω y := fun y => Real.sq_sqrt (hω0 y)
    have e3 : ∀ y : Fin k → ι, (Real.sqrt (ω y) * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖) ^ 2 =
        ω y * ‖(1 / (k : ℝ)) • ∑ j, c (y j)‖ ^ 2 := by
      intro y
      rw [mul_pow, e2]
    simp_rw [e1, e2, e3] at hcs
    rw [hω1, one_mul] at hcs
    exact hcs
  linarith

/-- `√(s² + t) - s ≤ √t`, and `≤ t / (2 s)` when `s > 0`. -/
lemma sqrt_add_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.sqrt (s ^ 2 + t) ≤ s + Real.sqrt t ∧
      (0 < s → Real.sqrt (s ^ 2 + t) ≤ s + t / (2 * s)) := by
  refine ⟨?_, fun hs' => ?_⟩
  · rw [Real.sqrt_le_left (add_nonneg hs (Real.sqrt_nonneg t))]
    nlinarith [Real.sq_sqrt ht, mul_nonneg hs (Real.sqrt_nonneg t)]
  · have h0 : 0 ≤ t / (2 * s) := by positivity
    rw [Real.sqrt_le_left (add_nonneg hs h0)]
    have e : (s + t / (2 * s)) ^ 2 = s ^ 2 + t + (t / (2 * s)) ^ 2 := by
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (t / (2 * s))]

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- The dual objective `g_{z,p}ᵀ m + β √(g_{z,p}ᵀ Σ g_{z,p})` of `eq:bay-main-dual` for a
challenger feature `ψz` against the mixture `p` of the retained witness features
`ψ y`, `y ∈ S` (the witness set `S` is the index type `ι`). -/
noncomputable def mixObj (Sg : Matrix n n ℝ) (ψz : n → ℝ) (ψ : ι → n → ℝ) (m : n → ℝ) (β : ℝ)
    (p : ι → ℝ) : ℝ :=
  (ψz - ∑ y, p y • ψ y) ⬝ᵥ m + β * Real.sqrt (cvar Sg (ψz - ∑ y, p y • ψ y))

/-- The `k`-sparse mixtures `{p ∈ Δ(S) : |supp p| ≤ k}`. -/
def sparseSimplex (ι : Type*) [Fintype ι] (k : ℕ) : Set (ι → ℝ) :=
  {p | p ∈ simplex ι ∧ (univ.filter (fun i => p i ≠ 0)).card ≤ k}

omit [DecidableEq ι] [Fintype κ] in
lemma cvar_mul_transpose [Fintype κ] (L : Matrix n κ ℝ) (g : n → ℝ) :
    cvar (L * Lᵀ) g = (Lᵀ *ᵥ g) ⬝ᵥ (Lᵀ *ᵥ g) := by
  unfold cvar
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

omit [DecidableEq ι] [Fintype n] in
lemma norm_toLp_sq (v : κ → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ κ)‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg _))]
  simp [dotProduct, sq]

omit [DecidableEq ι] in
lemma sqrt_cvar_eq_norm (L : Matrix n κ ℝ) (g : n → ℝ) :
    Real.sqrt (cvar (L * Lᵀ) g) = ‖(WithLp.toLp 2 (Lᵀ *ᵥ g) : EuclideanSpace ℝ κ)‖ := by
  rw [cvar_mul_transpose, ← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
/-- On the simplex the dual objective is the `dualObj` of `Minimax.lean`. -/
lemma mixObj_eq_dualObj (L : Matrix n κ ℝ) (ψz : n → ℝ) (ψ : ι → n → ℝ) (m : n → ℝ) (β : ℝ)
    {p : ι → ℝ} (hp : p ∈ simplex ι) :
    mixObj (L * Lᵀ) ψz ψ m β p =
      dualObj (fun y => (ψz - ψ y) ⬝ᵥ m)
        (fun y => (WithLp.toLp 2 (Lᵀ *ᵥ (ψz - ψ y)) : EuclideanSpace ℝ κ)) β p := by
  have hg : ψz - ∑ y, p y • ψ y = ∑ y, p y • (ψz - ψ y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp.2, one_smul]
  unfold mixObj dualObj
  rw [sqrt_cvar_eq_norm, hg]
  congr 1
  · rw [sum_dotProduct]
    exact sum_congr rfl (fun y _ => by rw [smul_dotProduct, smul_eq_mul])
  · congr 2
    rw [mulVec_sum]
    simp only [mulVec_smul]
    ext i
    simp

/-- **Theorem `thm:mixture-sparsity`(a), `eq:maurey-bound`: approximate Carathéodory /
Maurey upper bound.**

Covariance `Σ_t = L Lᵀ`, radius `β ≥ 0`, challenger feature `ψz`, retained witnesses
`ψ y`.  Let `p*` attain the unrestricted dual `D_t(z, S) = min_{p ∈ Δ(S)} mixObj p`, let
`s* = √(g_{z,p*}ᵀ Σ g_{z,p*})` and
`σ_wit² = E_{Y∼p*} ‖Lᵀ(φ_Y - φ_{p*})‖² = ∑_y p*_y (ψ_y - ψ_{p*})ᵀ Σ (ψ_y - ψ_{p*})`.
For every `k ≥ 1`, the `k`-sparse dual
`D_t^{(k)}(z, S) = inf {mixObj p : p ∈ Δ(S), |supp p| ≤ k}` satisfies
`0 ≤ D^{(k)} - D ≤ β σ_wit / √k`, and `D^{(k)} - D ≤ β σ_wit² / (2 k s*)` when `s* > 0`. -/
theorem mixture_sparsity_upper (L : Matrix n κ ℝ) (ψz : n → ℝ) (ψ : ι → n → ℝ) (m : n → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {pstar : ι → ℝ} (hp : pstar ∈ simplex ι)
    (hmin : ∀ p ∈ simplex ι, mixObj (L * Lᵀ) ψz ψ m β pstar ≤ mixObj (L * Lᵀ) ψz ψ m β p)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ sInf (mixObj (L * Lᵀ) ψz ψ m β '' sparseSimplex ι k) -
        mixObj (L * Lᵀ) ψz ψ m β pstar ∧
    sInf (mixObj (L * Lᵀ) ψz ψ m β '' sparseSimplex ι k) -
        mixObj (L * Lᵀ) ψz ψ m β pstar ≤
      β * (Real.sqrt (∑ y, pstar y * cvar (L * Lᵀ) (ψ y - ∑ y', pstar y' • ψ y')) /
        Real.sqrt k) ∧
    (0 < Real.sqrt (cvar (L * Lᵀ) (ψz - ∑ y, pstar y • ψ y)) →
      sInf (mixObj (L * Lᵀ) ψz ψ m β '' sparseSimplex ι k) -
          mixObj (L * Lᵀ) ψz ψ m β pstar ≤
        β * ((∑ y, pstar y * cvar (L * Lᵀ) (ψ y - ∑ y', pstar y' • ψ y')) /
          (2 * k * Real.sqrt (cvar (L * Lᵀ) (ψz - ∑ y, pstar y • ψ y))))) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨p', hp', hcard, hle⟩ := maurey_exists hk (fun y => (ψz - ψ y) ⬝ᵥ m)
    (fun y => (WithLp.toLp 2 (Lᵀ *ᵥ (ψz - ψ y)) : EuclideanSpace ℝ κ)) hβ hp
  rw [← mixObj_eq_dualObj L ψz ψ m β hp'] at hle
  set g := ψz - ∑ y, pstar y • ψ y with hgdef
  have hg : g = ∑ y, pstar y • (ψz - ψ y) := by
    simp only [hgdef, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp.2, one_smul]
  have hcbar : ∑ a, pstar a • (WithLp.toLp 2 (Lᵀ *ᵥ (ψz - ψ a)) : EuclideanSpace ℝ κ) =
      WithLp.toLp 2 (Lᵀ *ᵥ g) := by
    rw [hg, mulVec_sum]
    simp only [mulVec_smul]
    ext i
    simp
  have hlin : ∑ a, pstar a * ((ψz - ψ a) ⬝ᵥ m) = g ⬝ᵥ m := by
    rw [hg, sum_dotProduct]
    exact sum_congr rfl (fun y _ => by rw [smul_dotProduct, smul_eq_mul])
  have hσ : ∀ a, ‖(WithLp.toLp 2 (Lᵀ *ᵥ (ψz - ψ a)) : EuclideanSpace ℝ κ) -
      WithLp.toLp 2 (Lᵀ *ᵥ g)‖ ^ 2 = cvar (L * Lᵀ) (ψ a - ∑ y', pstar y' • ψ y') := by
    intro a
    have e : (WithLp.toLp 2 (Lᵀ *ᵥ (ψz - ψ a)) : EuclideanSpace ℝ κ) -
        WithLp.toLp 2 (Lᵀ *ᵥ g) =
        WithLp.toLp 2 (-(Lᵀ *ᵥ (ψ a - ∑ y', pstar y' • ψ y'))) := by
      rw [hgdef, ← mulVec_neg]
      ext i
      simp [mulVec_sub]
    rw [e, norm_toLp_sq, cvar_mul_transpose]
    simp
  rw [hcbar, hlin] at hle
  simp_rw [hσ] at hle
  rw [← sqrt_cvar_eq_norm, Real.sq_sqrt
    (by rw [cvar_mul_transpose]; exact dotProduct_self_nonneg' _)] at hle
  set σ2 := ∑ y, pstar y * cvar (L * Lᵀ) (ψ y - ∑ y', pstar y' • ψ y') with hσ2
  have hσ2nn : 0 ≤ σ2 := sum_nonneg (fun y _ => mul_nonneg (hp.1 y)
    (by rw [cvar_mul_transpose]; exact dotProduct_self_nonneg' _))
  set sst := Real.sqrt (cvar (L * Lᵀ) g) with hsst
  have hsst0 : 0 ≤ sst := Real.sqrt_nonneg _
  have hcv : cvar (L * Lᵀ) g = sst ^ 2 :=
    (Real.sq_sqrt (by rw [cvar_mul_transpose]; exact dotProduct_self_nonneg' _)).symm
  rw [hcv] at hle
  have hD : mixObj (L * Lᵀ) ψz ψ m β pstar = g ⬝ᵥ m + β * sst := rfl
  have hbdd : BddBelow (mixObj (L * Lᵀ) ψz ψ m β '' sparseSimplex ι k) :=
    ⟨mixObj (L * Lᵀ) ψz ψ m β pstar, by
      rintro _ ⟨p, hp2, rfl⟩
      exact hmin p hp2.1⟩
  have hmem : mixObj (L * Lᵀ) ψz ψ m β p' ∈ mixObj (L * Lᵀ) ψz ψ m β '' sparseSimplex ι k :=
    ⟨p', ⟨hp', hcard⟩, rfl⟩
  have hinf_le := csInf_le hbdd hmem
  have hle_inf : mixObj (L * Lᵀ) ψz ψ m β pstar ≤
      sInf (mixObj (L * Lᵀ) ψz ψ m β '' sparseSimplex ι k) :=
    le_csInf ⟨_, hmem⟩ (by
      rintro _ ⟨p, hp2, rfl⟩
      exact hmin p hp2.1)
  obtain ⟨hb1, hb2⟩ := sqrt_add_sub_le hsst0 (div_nonneg hσ2nn hk'.le)
  refine ⟨by linarith, ?_, fun hpos => ?_⟩
  · rw [← Real.sqrt_div' _ hk'.le]
    have := mul_le_mul_of_nonneg_left hb1 hβ
    rw [hD]
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (hb2 hpos) hβ
    have e : σ2 / (2 * k * sst) = σ2 / k / (2 * sst) := by
      field_simp
    rw [e, hD]
    linarith

end Sparsity

/-! ### `thm:mixture-sparsity`(b): tightness instance -/

section Tight

variable {d : ℕ}

/-- Tightness instance of `thm:mixture-sparsity`(b): the retained witnesses are the
orthonormal vectors `e_i`, `i < d`, in `ℝ^d ⊕ ℝ` (the last coordinate, `none`, carries the
mean offset of the challenger and has zero variance). -/
def tightPsi (i : Fin d) : Option (Fin d) → ℝ := Pi.single (some i) 1

/-- The barycenter challenger `(1/d) ∑ e_i`, plus the offset coordinate. -/
noncomputable def tightPsiZ (d : ℕ) : Option (Fin d) → ℝ :=
  fun o => if o.isSome then 1 / (d : ℝ) else 1

/-- Center `m`: mean `μ` on every witness, and `-Δ` on the offset coordinate, so that
`m_{y_i} = μ` and `m_z = μ - Δ`. -/
def tightM (d : ℕ) (μ Δ : ℝ) : Option (Fin d) → ℝ := fun o => if o.isSome then μ else -Δ

/-- Covariance factor `L = σ I_d ⊕ 0`, so `Σ = L Lᵀ = σ² I_d ⊕ 0`. -/
def tightL (d : ℕ) (σ : ℝ) : Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
  Matrix.diagonal (fun o => if o.isSome then σ else 0)

lemma tight_means (hd : 1 ≤ d) (μ Δ : ℝ) :
    (∀ i : Fin d, tightPsi i ⬝ᵥ tightM d μ Δ = μ) ∧ tightPsiZ d ⬝ᵥ tightM d μ Δ = μ - Δ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun i => ?_, ?_⟩
  · simp [tightPsi, tightM, dotProduct, Fintype.sum_option, Pi.single_apply]
  · simp [tightPsiZ, tightM, dotProduct, Fintype.sum_option]
    field_simp
    ring

/-- Value of the dual objective in the tightness instance:
`-Δ + β σ √(‖p‖² - 1/d)`. -/
lemma tight_value (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) (β μ Δ : ℝ) {p : Fin d → ℝ}
    (hp : ∑ i, p i = 1) :
    mixObj (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d) tightPsi (tightM d μ Δ) β p =
      -Δ + β * (σ * Real.sqrt (∑ i, p i ^ 2 - 1 / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsome : ∀ i : Fin d, (tightPsiZ d - ∑ y, p y • tightPsi y) (some i) = 1 / d - p i := by
    intro i
    simp [tightPsiZ, tightPsi, Finset.sum_apply, Pi.single_apply]
  have hnone : (tightPsiZ d - ∑ y, p y • tightPsi y) none = 1 := by
    simp [tightPsiZ, tightPsi, Finset.sum_apply]
  have hc1 : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hc2 : ∑ _i : Fin d, (1 / (d : ℝ) ^ 2) = 1 / (d : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  unfold mixObj
  have h1 : (tightPsiZ d - ∑ y, p y • tightPsi y) ⬝ᵥ tightM d μ Δ = -Δ := by
    simp only [dotProduct, Fintype.sum_option, hsome, hnone]
    simp only [tightM, Option.isSome_some, Option.isSome_none, ite_true]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hc1]
    simp
  have h2 : cvar (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d - ∑ y, p y • tightPsi y) =
      σ ^ 2 * (∑ i, p i ^ 2 - 1 / d) := by
    rw [cvar_mul_transpose]
    simp only [tightL, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, dotProduct,
      Fintype.sum_option, hsome, hnone]
    simp only [Option.isSome_some, Option.isSome_none, ite_true]
    have e : ∀ i : Fin d, σ * (1 / (d : ℝ) - p i) * (σ * (1 / (d : ℝ) - p i)) =
        σ ^ 2 * (p i ^ 2 - 2 / d * p i + 1 / (d : ℝ) ^ 2) := fun i => by ring
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp,
      hc2]
    simp
    left
    ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

lemma sum_fin_lt {k : ℕ} (hkd : k ≤ d) (c : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) < k then c else 0) = k * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then c else 0) d, ← Finset.sum_filter]
  have : (range d).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [this]
  simp

/-- **Theorem `thm:mixture-sparsity`(b), `eq:maurey-lower`: tightness.**  For every
`d ≥ 1`, `σ > 0`, `β ≥ 0`, means `μ`, gap `Δ` and `1 ≤ k ≤ d`, in the instance with `d`
orthogonal retained witnesses `e_i` (`Σ = σ² I_d` on their span, `m_{y_i} = μ`) and the
barycenter challenger (`m_z = μ - Δ`):

* `D_t(z, S) = -Δ` (the minimum of the dual objective over `Δ(S)`);
* `D_t^{(k)}(z, S) = -Δ + β σ √(1/k - 1/d)` (the minimum over `k`-sparse mixtures);
* hence `D^{(k)} - D = β σ √(1/k - 1/d)`; for `k = 1` this is `β σ √(1 - 1/d)`. -/
theorem mixture_sparsity_tight (hd : 1 ≤ d) {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 ≤ β) (μ Δ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    IsLeast (mixObj (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d) tightPsi (tightM d μ Δ) β ''
      simplex (Fin d)) (-Δ) ∧
    IsLeast (mixObj (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d) tightPsi (tightM d μ Δ) β ''
      sparseSimplex (Fin d) k) (-Δ + β * σ * Real.sqrt (1 / k - 1 / d)) ∧
    sInf (mixObj (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d) tightPsi (tightM d μ Δ) β ''
        sparseSimplex (Fin d) k) -
      sInf (mixObj (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d) tightPsi (tightM d μ Δ) β ''
        simplex (Fin d)) = β * σ * Real.sqrt (1 / k - 1 / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  -- the uniform `j`-sparse mixture
  have huni : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      (fun i : Fin d => if (i : ℕ) < j then 1 / (j : ℝ) else 0) ∈ sparseSimplex (Fin d) j ∧
      ∑ i : Fin d, (if (i : ℕ) < j then 1 / (j : ℝ) else 0) ^ 2 = 1 / j := by
    intro j hj hjd
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    refine ⟨⟨⟨fun i => by dsimp only; split_ifs <;> positivity, ?_⟩, ?_⟩, ?_⟩
    · rw [sum_fin_lt hjd]; field_simp
    · have hsub : univ.filter (fun i : Fin d => (if (i : ℕ) < j then 1 / (j : ℝ) else 0) ≠ 0) ⊆
          univ.filter (fun i : Fin d => (i : ℕ) < j) := by
        intro i hi
        rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, ?_⟩
        by_contra hlt
        exact hi.2 (by simp [hlt])
      have hcard : ((univ.filter (fun i : Fin d => (i : ℕ) < j)).card : ℝ) = j := by
        rw [← Finset.sum_boole, sum_fin_lt hjd, mul_one]
      exact (Finset.card_le_card hsub).trans (by exact_mod_cast hcard.le)
    · have e : ∀ i : Fin d, (if (i : ℕ) < j then 1 / (j : ℝ) else 0) ^ 2 =
          if (i : ℕ) < j then (1 / (j : ℝ)) ^ 2 else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [e]
      rw [sum_fin_lt hjd]
      field_simp
  -- `‖p‖² ≥ 1/j` for `j`-sparse mixtures
  have hlow : ∀ j : ℕ, 1 ≤ j → ∀ p ∈ sparseSimplex (Fin d) j, 1 / (j : ℝ) ≤ ∑ i, p i ^ 2 := by
    intro j hj p hp
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (fun i => p i ≠ 0)) (f := p)
    have hs1 : ∑ i ∈ univ.filter (fun i => p i ≠ 0), p i = 1 := by
      rw [Finset.sum_filter_ne_zero]; exact hp.1.2
    have hs2 : ∑ i ∈ univ.filter (fun i => p i ≠ 0), p i ^ 2 ≤ ∑ i, p i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg _)
    rw [hs1] at hcs
    have hc : ((univ.filter (fun i => p i ≠ 0)).card : ℝ) ≤ j := by exact_mod_cast hp.2
    have hnn : 0 ≤ ∑ i ∈ univ.filter (fun i => p i ≠ 0), p i ^ 2 :=
      sum_nonneg (fun i _ => sq_nonneg _)
    rw [div_le_iff₀ hj']
    nlinarith
  have hsimp_sparse : simplex (Fin d) = sparseSimplex (Fin d) d := by
    ext p
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    exact (Finset.card_le_univ _).trans (by simp)
  -- the least value over `j`-sparse mixtures
  have hleast : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      IsLeast (mixObj (tightL d σ * (tightL d σ)ᵀ) (tightPsiZ d) tightPsi (tightM d μ Δ) β ''
        sparseSimplex (Fin d) j) (-Δ + β * σ * Real.sqrt (1 / j - 1 / d)) := by
    intro j hj hjd
    obtain ⟨hmem, hsq⟩ := huni j hj hjd
    refine ⟨⟨_, hmem, ?_⟩, ?_⟩
    · rw [tight_value hd hσ.le β μ Δ hmem.1.2, hsq]
      ring
    · rintro _ ⟨p, hp, rfl⟩
      rw [tight_value hd hσ.le β μ Δ hp.1.2]
      have h1 := Real.sqrt_le_sqrt (sub_le_sub_right (hlow j hj p hp) (1 / (d : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ hσ.le)
      linarith
  have hD := hleast d hd le_rfl
  rw [← hsimp_sparse, sub_self, Real.sqrt_zero, mul_zero, add_zero] at hD
  have hDk := hleast k hk hkd
  refine ⟨hD, hDk, ?_⟩
  rw [hDk.csInf_eq, hD.csInf_eq]
  ring

end Tight

/-! ### Small-correlation expansion in `prop:ma-jensen-drag`(a) -/

section Expansion

open ProbabilityTheory Real

lemma phi_le_phi_zero (x : ℝ) : phi x ≤ phi 0 := by
  unfold phi
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have := sq_nonneg x
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  linarith

lemma phi_zero : phi 0 = 1 / Real.sqrt (2 * π) := by simp [phi]

lemma phi_zero_le_half : phi 0 ≤ 1 / 2 := by
  rw [phi_zero]
  have h2 : (2 : ℝ) ≤ Real.sqrt (2 * π) := by
    rw [Real.le_sqrt' (by norm_num)]
    nlinarith [Real.pi_gt_three]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- Density bound: `P(a < ξ ≤ b) ≤ (b - a) φ(0)`. -/
lemma stdN_Ioc_le {a b : ℝ} (hab : a ≤ b) : stdN.real (Set.Ioc a b) ≤ (b - a) * phi 0 := by
  unfold stdN Measure.real
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))]
  calc ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x
      ≤ ∫ _x in Set.Ioc a b, phi 0 :=
        setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (by simp))
          (fun x => by rw [gaussianPDFReal_std]; exact phi_le_phi_zero x)
    _ = (b - a) * phi 0 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]

/-- Second-order control of `E[(ξ - u)_+]` at `u = 0`:
`0 ≤ E[(ξ - u)_+] - φ(0) + u/2 ≤ u² φ(0)` for `u ≥ 0`. -/
lemma pos_part_second_order {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ phi u - u * PhiBar u - phi 0 + u / 2 ∧
      phi u - u * PhiBar u - phi 0 + u / 2 ≤ u ^ 2 * phi 0 := by
  have hadd := pos_part_add u
  have h0 : ∫ x, max (x - 0) 0 ∂stdN = phi 0 := by rw [integral_pos_part]; simp
  have hF : ∫ x, ((max (x - u) 0 + max (x - -u) 0) / 2 - max (x - 0) 0) ∂stdN =
      phi u - u * PhiBar u - phi 0 + u / 2 := by
    have hi2 : Integrable (fun x : ℝ => (max (x - u) 0 + max (x - -u) 0) / 2) stdN :=
      ((integrable_pos_part u).add (integrable_pos_part (-u))).div_const 2
    rw [integral_sub hi2 (integrable_pos_part 0), integral_div,
      integral_add (integrable_pos_part u) (integrable_pos_part (-u)), integral_pos_part,
      integral_pos_part, h0]
    linarith
  have hint : Integrable (fun x : ℝ => (max (x - u) 0 + max (x - -u) 0) / 2 - max (x - 0) 0)
      stdN :=
    (((integrable_pos_part u).add (integrable_pos_part (-u))).div_const 2).sub
      (integrable_pos_part 0)
  rw [← hF]
  constructor
  · refine integral_nonneg (fun x => ?_)
    show (0 : ℝ) ≤ (max (x - u) 0 + max (x - -u) 0) / 2 - max (x - 0) 0
    simp only [max_def]
    split_ifs <;> linarith
  · have hind : Integrable ((Set.Ioc (-u) u).indicator (fun _ : ℝ => u / 2)) stdN :=
      (integrable_const _).indicator measurableSet_Ioc
    have hle : ∫ x, ((max (x - u) 0 + max (x - -u) 0) / 2 - max (x - 0) 0) ∂stdN ≤
        ∫ x, (Set.Ioc (-u) u).indicator (fun _ : ℝ => u / 2) x ∂stdN := by
      refine integral_mono hint hind (fun x => ?_)
      by_cases hx : x ∈ Set.Ioc (-u) u
      · rw [Set.indicator_of_mem hx]
        obtain ⟨h1, h2⟩ := hx
        simp only [max_def]
        split_ifs <;> linarith
      · rw [Set.indicator_of_notMem hx]
        have hx' : x ≤ -u ∨ u < x := by
          by_contra hcon
          push Not at hcon
          exact hx ⟨hcon.1, hcon.2⟩
        simp only [max_def]
        rcases hx' with h1 | h1 <;> split_ifs <;> linarith
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul] at hle
    have hm := stdN_Ioc_le (a := -u) (b := u) (by linarith)
    have : stdN.real (Set.Ioc (-u) u) * (u / 2) ≤ (u - -u) * phi 0 * (u / 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    nlinarith

/-- Algebraic core of the small-`r` expansion. -/
lemma expansion_alg {β h r w u p0 E : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hr0 : 0 < r)
    (hr : r ≤ 1 / 2) (hwsq : w ^ 2 = 1 - r ^ 2) (hwge : 4 / 5 ≤ w) (hwle : w ≤ 1)
    (hudef : u = h * r / (1 + w)) (hp0pos : 0 < p0) (hp0 : p0 ≤ 1 / 2)
    (hδ0 : 0 ≤ E - p0 + u / 2) (hδ1 : E - p0 + u / 2 ≤ u ^ 2 * p0) :
    |-(r / (β * w)) * E - (-r * p0 / β + h * r ^ 2 / (4 * β))| ≤ (1 + h) ^ 2 / β * r ^ 3 := by
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hw : 0 < w := by linarith
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hule : u ≤ h * r := by
    rw [hudef, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hh hr0.le]
  have hA0 : 0 ≤ (E - p0 + u / 2) / w := div_nonneg hδ0 hw.le
  have hA1 : (E - p0 + u / 2) / w ≤ h ^ 2 * r ^ 2 := by
    rw [div_le_iff₀ hw]
    have h1 : u ^ 2 ≤ (h * r) ^ 2 := pow_le_pow_left₀ hu0 hule 2
    have h2 : u ^ 2 * p0 ≤ (h * r) ^ 2 * (1 / 2) :=
      mul_le_mul h1 hp0 hp0pos.le (sq_nonneg _)
    have h3 : (h * r) ^ 2 * (1 / 2) ≤ h ^ 2 * r ^ 2 * w := by
      have : 0 ≤ h ^ 2 * r ^ 2 := by positivity
      nlinarith
    linarith
  have h1w : 1 - w = r ^ 2 / (1 + w) := by
    rw [eq_div_iff (by linarith)]
    nlinarith
  have hinv0 : 0 ≤ 1 / w - 1 := by
    rw [sub_nonneg, le_div_iff₀ hw]; linarith
  have hinv1 : 1 / w - 1 ≤ r ^ 2 := by
    have e : 1 / w - 1 = (1 - w) / w := by field_simp
    rw [e, div_le_iff₀ hw, h1w, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg r]
  have hB0 : 0 ≤ p0 * (1 / w - 1) := mul_nonneg hp0pos.le hinv0
  have hB1 : p0 * (1 / w - 1) ≤ r ^ 2 / 2 := by nlinarith
  have hC : h * r / 4 - u / (2 * w) ≤ 0 ∧ -(h * r ^ 2) ≤ h * r / 4 - u / (2 * w) := by
    have e : h * r / 4 - u / (2 * w) =
        -(h * r) * ((1 - w) * (2 + w)) / (4 * w * (1 + w)) := by
      rw [hudef]
      field_simp
      ring
    have hden : 0 < 4 * w * (1 + w) := by positivity
    rw [e]
    constructor
    · refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
      have : 0 ≤ (1 - w) * (2 + w) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hh hr0.le]
    · rw [le_div_iff₀ hden, h1w]
      have e2 : -(h * r) * (r ^ 2 / (1 + w) * (2 + w)) =
          -(h * r ^ 2) * (r * (2 + w) / (1 + w)) := by
        field_simp
      rw [e2]
      have h4 : r * (2 + w) / (1 + w) ≤ 4 * w * (1 + w) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h5 : 0 ≤ h * r ^ 2 := by positivity
      nlinarith
  have key : -(r / (β * w)) * E - (-r * p0 / β + h * r ^ 2 / (4 * β)) =
      -(r / β) * ((E - p0 + u / 2) / w + p0 * (1 / w - 1) +
        (h * r / 4 - u / (2 * w))) := by
    field_simp
    ring
  rw [key, abs_mul, abs_neg, abs_of_pos (div_pos hr0 hβ)]
  have habs : |(E - p0 + u / 2) / w + p0 * (1 / w - 1) + (h * r / 4 - u / (2 * w))| ≤
      (1 + h) ^ 2 * r ^ 2 := by
    rw [abs_le]
    have h5 : 0 ≤ h * r ^ 2 := by positivity
    have h6 : 0 ≤ h ^ 2 * r ^ 2 := by positivity
    have h7 : 0 ≤ r ^ 2 := sq_nonneg r
    have e3 : (1 + h) ^ 2 * r ^ 2 = r ^ 2 + 2 * (h * r ^ 2) + h ^ 2 * r ^ 2 := by ring
    rw [e3]
    constructor <;> linarith [hC.1, hC.2]
  calc r / β * |(E - p0 + u / 2) / w + p0 * (1 / w - 1) + (h * r / 4 - u / (2 * w))|
      ≤ r / β * ((1 + h) ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left habs (div_pos hr0 hβ).le
    _ = (1 + h) ^ 2 / β * r ^ 3 := by ring

/-- **Proposition `prop:ma-jensen-drag`(a), small-`r` expansion.**  The exact expected
gain `-(r / (β √(1 - r²))) (φ(u) - u Φ̄(u))`, `u = h r / (1 + √(1 - r²))`, equals
`-r / (β √(2π)) + h r² / (4β) + O(r³)`: for `0 < r ≤ 1/2`, `h ≥ 0`, the remainder is at
most `((1 + h)² / β) r³` in absolute value. -/
theorem jensen_drag_expansion {β h r : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hr0 : 0 < r)
    (hr : r ≤ 1 / 2) :
    |-(r / (β * Real.sqrt (1 - r ^ 2))) *
          (phi (h * r / (1 + Real.sqrt (1 - r ^ 2))) -
            h * r / (1 + Real.sqrt (1 - r ^ 2)) *
              PhiBar (h * r / (1 + Real.sqrt (1 - r ^ 2)))) -
        (-r * (1 / Real.sqrt (2 * π)) / β + h * r ^ 2 / (4 * β))| ≤
      (1 + h) ^ 2 / β * r ^ 3 := by
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hr2' : r ^ 2 < 1 := by linarith
  have hw := sqrt_one_sub_sq_pos hr2'
  have hwsq := sqrt_one_sub_sq_sq hr2'
  have hwge : 4 / 5 ≤ Real.sqrt (1 - r ^ 2) := by
    rw [Real.le_sqrt' (by norm_num)]
    nlinarith
  have hwle : Real.sqrt (1 - r ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    nlinarith [sq_nonneg r]
  have hu0 : 0 ≤ h * r / (1 + Real.sqrt (1 - r ^ 2)) := by positivity
  obtain ⟨hδ0, hδ1⟩ := pos_part_second_order hu0
  rw [← phi_zero]
  exact expansion_alg hβ hh hr0 hr hwsq hwge hwle rfl (phi_pos 0) phi_zero_le_half hδ0 hδ1

end Expansion

/-! ### The `1/γ` clause of `thm:t4-finite-sample` in its main-text form -/

section Retained

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [Fintype X] [DecidableEq X]
  {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] {A : Type*}

/-- **`thm:t4-finite-sample`, last sentence (`1/γ` clause), as stated in the main text.**
A safeguarded policy (`g t` is the safeguarded contrast `CDRef` at every uncertified time)
that retains at least the fraction `γ > 0` of cumulative cost-weighted contrast progress
on every uncertified prefix, `∑_{t<T} c_{x_t} ρ_t(x_t) ≥ γ ∑_{t<T} c_{x_t}`, returns under
the conditions of `thm:t4-finite-sample`, with the right-hand side of `eq:t4-bound`
multiplied by `1/γ`, and the returned action is `ε`-optimal on coverage.  (The credit gate
ensures the retention hypothesis up to the initial credit: `credit_gate_termination`.) -/
theorem retained_progress_termination [Nonempty n] {lam : ℝ} (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq ε γ : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : 0 < γ)
    (ι : Z → X) (supp : A → Finset Z)
    (hne : ∀ a, (supp a).Nonempty) (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hliminf : Filter.liminf (fun t : ℕ => ((β t ^ 2 * Real.log t / t : ℝ) : EReal))
      atTop = 0)
    (g : ℕ → n → ℝ)
    (hg : ∀ t, ¬ CDCertified lam φ ι supp ε x m β t →
      CDRef (design lam φ x t) (m t) (β t) ε φ ι supp (g t))
    (hret : ∀ T, (∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t) →
      γ * ∑ t ∈ range T, cost (x t) ≤
        ∑ t ∈ range T, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t)) :
    CDCertified lam φ ι supp ε x m β (cdStop lam φ ι supp ε x m β) ∧
    ∑ t ∈ range (cdStop lam φ ι supp ε x m β), cost (x t) ≤
        1 / γ * (16 * cmax * (1 + Lsq / lam) * β (cdStop lam φ ι supp ε x m β - 1) ^ 2 /
            ε ^ 2 *
          Real.log ((design lam φ x (cdStop lam φ ι supp ε x m β)).det /
            lam ^ Fintype.card n)) ∧
    ∀ (r : A) (θs : n → ℝ),
      cdDualCert (design lam φ x (cdStop lam φ ι supp ε x m β)) (fun z => φ (ι z))
        (m (cdStop lam φ ι supp ε x m β)) (β (cdStop lam φ ι supp ε x m β)) ε (supp r) →
      (θs - m (cdStop lam φ ι supp ε x m β)) ⬝ᵥ
          design lam φ x (cdStop lam φ ι supp ε x m β) *ᵥ
            (θs - m (cdStop lam φ ι supp ε x m β)) ≤
        β (cdStop lam φ ι supp ε x m β) ^ 2 →
      regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  obtain ⟨xm, -, hxm⟩ := (univ : Finset X).exists_min_image cost ⟨x0, mem_univ _⟩
  have hprefix : ∀ T, (∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t) →
      ∑ t ∈ range T, cost (x t) ≤ 0 + 1 / γ * t4Bound lam φ cmax Lsq ε x β T := by
    intro T hT
    have hW : ∑ t ∈ range T, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) ≤
        t4Bound lam φ cmax Lsq ε x β T := by
      refine weighted_cost hlam φ cost hcost hcmax hφ hLsq hε (hβpos (T - 1)) T x β _
        (fun t ht => ⟨hβpos t, hβmono (by omega)⟩) (fun t ht => Or.inr ?_)
      obtain ⟨hw, a, hga, ha⟩ := cdRef_spec (design_coercive lam φ x t) hlam (hβpos t) hε.le
        φ ι supp (fun a ha => hT t ht ⟨a, ha⟩) (hg t (hT t ht))
      exact ⟨g t, a, hw.le, hga, ha, fun y =>
        cdRho_mul_le (design_coercive lam φ x t) hlam φ cost (fun x => (hcost x).1) _ _ _⟩
    have h2 := (hret T hT).trans hW
    rw [zero_add, one_div, ← div_eq_inv_mul, le_div_iff₀ hγ]
    linarith
  have h := finish_of_prefix (C0 := 0) (Γ := 1 / γ) hlam φ cost hcmax.le (hcost xm).1
    (fun y => hxm y (mem_univ _)) hφ hLsq ι supp hne x m β hβpos (by positivity) hprefix
    ((liminf_ereal_eq_zero_iff (u := fun t : ℕ => β t ^ 2 * Real.log t / t)
      (radius_ratio_nonneg β)).mp hliminf)
  simpa only [zero_add, t4Bound] using h

end Retained

end JointRootCert.NewMA
