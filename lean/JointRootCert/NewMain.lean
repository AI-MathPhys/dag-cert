/-
Audit round 3, block "main text": new clauses of the main-text results.

* `thm:t4-finite-sample`, final clause (progress-retaining safeguarded policies, the `1/γ`
  bound): `gate_step`, `gate_progress`, `gate_cost`, `retains_of_hard_gate`,
  `retains_of_credit_gate`, `gate_terminates`, `t4_gate` (the clause as written),
  `retains_of_cdRun` (exact CD-Joint is the case `γ = 1`).
* `prop:directed-containment`: `directed_containment` and its parts.
* `thm:minmax-complete`: `minmax_wb` (a), `minmax_opposing_duality`, `minmax_regret_value`
  (b), `minmax_planar` (c), `minmax_relaxation` (d).
* `prop:main-summed-tails`, first clause: `violation_exceeds_mixture`.
-/
import JointRootCert.LiteralF1
import JointRootCert.Sparse

set_option linter.unusedSectionVars false

namespace JointRootCert.NewMain

open Finset Matrix MeasureTheory Filter
open scoped ENNReal
open LiteralABC2 LiteralABC3 LiteralF1

/-! ## `thm:t4-finite-sample`: the progress-retaining clause -/

section Gate

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [Fintype X] [DecidableEq X]
  {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] {A : Type*}

/-- **The safeguarded contrast of one uncertified step of Algorithm 1** (`eq:safeguard`): the
data of `CDStep` without the choice of the query.  `g` is the dual contrast of the strongest
outside challenger of an optimistic root action while its estimated advantage is at most
`ε / 2`, and the direct contrast against the optimistic terminal otherwise. -/
def SafeContrast (V : Matrix n n ℝ) (m : n → ℝ) (β ε : ℝ) (φ : X → n → ℝ)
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
    g = cdSafeguard ε m (cdContrast (fun z => φ (ι z)) (supp b) z p) (φ (ι z) - φ (ι yopt))

/-- A step of exact CD-Joint is a safeguarded contrast together with a score-maximising
query. -/
lemma cdStep_iff (V : Matrix n n ℝ) (m : n → ℝ) (β ε : ℝ) (φ : X → n → ℝ) (cost : X → ℝ)
    (ι : Z → X) (supp : A → Finset Z) (x : X) :
    CDStep V m β ε φ cost ι supp x ↔
      ∃ g, SafeContrast V m β ε φ ι supp g ∧
        ∀ x', cdScore V φ cost g x' ≤ cdScore V φ cost g x := by
  constructor
  · rintro ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨_, ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, rfl⟩, h7⟩
  · rintro ⟨g, ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, rfl⟩, h7⟩
    exact ⟨yopt, b, z, p, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Width and dictionary representation of the safeguarded contrast** (`eq:cd-width-lemma`):
if no action passes the stopping test, the safeguarded contrast `g` has
`‖g‖²_{V⁻¹} > ε² / (4 β²)` and is a dictionary combination of `ℓ¹` weight at most `2`. -/
theorem safeContrast_spec {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    {m : n → ℝ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) (φ : X → n → ℝ)
    (ι : Z → X) (supp : A → Finset Z) {g : n → ℝ}
    (hunc : ∀ a, ¬ cdDualCert V (fun z => φ (ι z)) m β ε (supp a))
    (hstep : SafeContrast V m β ε φ ι supp g) :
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

/-- The relative contrast-information ratio `ρ(x) = α^CD(x) / max_{x'} α^CD(x')` of
Appendix `app:adaptive-smooth-cd`. -/
noncomputable def cdRho (V : Matrix n n ℝ) (φ : X → n → ℝ) (cost : X → ℝ) (g : n → ℝ)
    (x : X) : ℝ :=
  cdScore V φ cost g x / univ.sup' ⟨x, mem_univ x⟩ (cdScore V φ cost g)

lemma cdScore_nonneg {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) (hcost : ∀ x, 0 < cost x) (g : n → ℝ) (x : X) :
    0 ≤ cdScore V φ cost g x := by
  unfold cdScore
  have := hV.qinv_nonneg hlam (φ x)
  exact div_nonneg (sq_nonneg _) (mul_nonneg (hcost x).le (by linarith))

lemma cdRho_nonneg {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) (hcost : ∀ x, 0 < cost x) (g : n → ℝ) (x : X) :
    0 ≤ cdRho V φ cost g x := by
  unfold cdRho
  exact div_nonneg (cdScore_nonneg hV hlam φ cost hcost g x)
    ((cdScore_nonneg hV hlam φ cost hcost g x).trans (le_sup' _ (mem_univ x)))

lemma cdRho_le_one {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) (hcost : ∀ x, 0 < cost x) (g : n → ℝ) (x : X) :
    cdRho V φ cost g x ≤ 1 := by
  unfold cdRho
  exact div_le_one_of_le₀ (le_sup' _ (mem_univ x))
    ((cdScore_nonneg hV hlam φ cost hcost g x).trans (le_sup' _ (mem_univ x)))

/-- The best acquisition score of a dictionary contrast of `ℓ¹` weight at most `2` is at
least `‖g‖⁴_{V⁻¹} / (4 c_max (1 + L²/λ))`. -/
theorem score_sup_ge {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq)
    (g : n → ℝ) (a : X → ℝ) (hg : g = ∑ x, a x • φ x) (ha : ∑ x, |a x| ≤ 2) (xs : X) :
    qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam)) ≤
      univ.sup' ⟨xs, mem_univ xs⟩ (cdScore V φ cost g) := by
  have hQ : 0 ≤ qinv V g := hV.qinv_nonneg hlam g
  have hP : 0 ≤ qinv V (φ xs) := hV.qinv_nonneg hlam _
  have hcmax : 0 < cmax := (hcost xs).1.trans_le (hcost xs).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ xs)).trans (hφ xs)
  have hK : 0 < 1 + Lsq / lam := by positivity
  have hWg : V⁻¹ *ᵥ g = ∑ x, a x • (V⁻¹ *ᵥ φ x) := by
    conv_lhs => rw [hg]
    rw [mulVec_sum]
    exact sum_congr rfl (fun x _ => mulVec_smul _ _ _)
  have hQsum : qinv V g = ∑ x, a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x) := by
    unfold qinv
    rw [hWg, dotProduct_sum]
    exact sum_congr rfl (fun x _ => by rw [dotProduct_smul, smul_eq_mul])
  have hne : (univ : Finset X).Nonempty := ⟨xs, mem_univ _⟩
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
  have hlow : qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam)) ≤ cdScore V φ cost g xt := by
    unfold cdScore
    rw [div_le_div_iff₀ (by positivity) hdenpos]
    calc qinv V g ^ 2 * (cost xt * (1 + qinv V (φ xt)))
        ≤ qinv V g ^ 2 * (cmax * (1 + Lsq / lam)) :=
          mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ ≤ (4 * (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2) * (cmax * (1 + Lsq / lam)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2 * (4 * cmax * (1 + Lsq / lam)) := by ring
  exact hlow.trans (le_sup' _ (mem_univ xt))

/-- **One step of the potential argument for an arbitrary query.**  If the contrast is a
dictionary combination of `ℓ¹` weight at most `2`, then for *every* query `x`
`c_x ρ(x) ‖g‖²_{V⁻¹} / (4 c_max (1 + L²/λ)) ≤ ‖φ_x‖²_{V⁻¹} / (1 + ‖φ_x‖²_{V⁻¹})`
(the display in the proof of `thm:adaptive-smooth-cd`(b); `cd_step` is the case `ρ = 1`). -/
theorem gate_step {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq)
    (g : n → ℝ) (a : X → ℝ) (hg : g = ∑ x, a x • φ x) (ha : ∑ x, |a x| ≤ 2) (xs : X) :
    cost xs * cdRho V φ cost g xs * qinv V g / (4 * cmax * (1 + Lsq / lam)) ≤
      qinv V (φ xs) / (1 + qinv V (φ xs)) := by
  have hQ : 0 ≤ qinv V g := hV.qinv_nonneg hlam g
  have hP : 0 ≤ qinv V (φ xs) := hV.qinv_nonneg hlam _
  have hcmax : 0 < cmax := (hcost xs).1.trans_le (hcost xs).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ xs)).trans (hφ xs)
  have hK : 0 < 1 + Lsq / lam := by positivity
  have hWg : V⁻¹ *ᵥ g = ∑ x, a x • (V⁻¹ *ᵥ φ x) := by
    conv_lhs => rw [hg]
    rw [mulVec_sum]
    exact sum_congr rfl (fun x _ => mulVec_smul _ _ _)
  have hQsum : qinv V g = ∑ x, a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x) := by
    unfold qinv
    rw [hWg, dotProduct_sum]
    exact sum_congr rfl (fun x _ => by rw [dotProduct_smul, smul_eq_mul])
  have hne : (univ : Finset X).Nonempty := ⟨xs, mem_univ _⟩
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
  have hlow : qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam)) ≤ cdScore V φ cost g xt := by
    unfold cdScore
    rw [div_le_div_iff₀ (by positivity) hdenpos]
    calc qinv V g ^ 2 * (cost xt * (1 + qinv V (φ xt)))
        ≤ qinv V g ^ 2 * (cmax * (1 + Lsq / lam)) :=
          mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ ≤ (4 * (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2) * (cmax * (1 + Lsq / lam)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (g ⬝ᵥ V⁻¹ *ᵥ φ xt) ^ 2 * (4 * cmax * (1 + Lsq / lam)) := by ring
  have hup : cdScore V φ cost g xs ≤
      qinv V g * qinv V (φ xs) / (cost xs * (1 + qinv V (φ xs))) := by
    unfold cdScore
    exact div_le_div_of_nonneg_right (hV.cauchy_schwarz_inv hlam g (φ xs))
      (mul_pos (hcost xs).1 (by linarith)).le
  -- the ratio
  set Smax := univ.sup' ⟨xs, mem_univ xs⟩ (cdScore V φ cost g) with hSmax
  have hSmax0 : 0 ≤ Smax :=
    (cdScore_nonneg hV hlam φ cost (fun x => (hcost x).1) g xs).trans (le_sup' _ (mem_univ xs))
  have hlow' : qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam)) ≤ Smax :=
    hlow.trans (le_sup' _ (mem_univ xt))
  set ρ := cdRho V φ cost g xs with hρ
  have hρ0 : 0 ≤ ρ := cdRho_nonneg hV hlam φ cost (fun x => (hcost x).1) g xs
  have hρS : ρ * Smax ≤ cdScore V φ cost g xs := by
    rcases hSmax0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact cdScore_nonneg hV hlam φ cost (fun x => (hcost x).1) g xs
    · rw [hρ, cdRho, ← hSmax, div_mul_cancel₀ _ hpos.ne']
  rcases hρ0.eq_or_lt with h0 | hρpos
  · rw [← h0, mul_zero, zero_mul, zero_div]
    exact div_nonneg hP (by linarith)
  · have hmain : qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam)) ≤
        qinv V g * qinv V (φ xs) / (cost xs * ρ * (1 + qinv V (φ xs))) := by
      have h1 : ρ * (qinv V g ^ 2 / (4 * cmax * (1 + Lsq / lam))) ≤
          qinv V g * qinv V (φ xs) / (cost xs * (1 + qinv V (φ xs))) :=
        (mul_le_mul_of_nonneg_left hlow' hρ0).trans (hρS.trans hup)
      have h2 : qinv V g * qinv V (φ xs) / (cost xs * ρ * (1 + qinv V (φ xs))) =
          (qinv V g * qinv V (φ xs) / (cost xs * (1 + qinv V (φ xs)))) / ρ := by
        have := (hcost xs).1
        field_simp
      rw [h2, le_div_iff₀ hρpos]
      linarith
    exact real_step hQ hP (mul_pos (hcost xs).1 hρpos) hcmax hK hmain

/-- **Cost-weighted contrast progress** (proof of `thm:adaptive-smooth-cd`(b)).  Over `τ`
uncertified steps with *arbitrary* queries, if each contrast `g t` satisfies the width bound
and is a dictionary combination of `ℓ¹` weight at most `2`, then
`∑_{t<τ} c_{x_t} ρ_t(x_t) ≤ 16 c_max (1 + L²/λ) B² / ε² · log (det V_τ / λ^d)`. -/
theorem gate_progress {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax Lsq ε B : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hcmax : 0 < cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hLsq : 0 ≤ Lsq) (hε : 0 < ε) (hB : 0 < B)
    (τ : ℕ) (x : ℕ → X) (g : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβ : ∀ t < τ, 0 < β t ∧ β t ≤ B)
    (hwidth : ∀ t < τ, ε ^ 2 / (4 * β t ^ 2) ≤ qinv (design lam φ x t) (g t))
    (hdict : ∀ t < τ, ∃ a : X → ℝ, g t = ∑ y, a y • φ y ∧ ∑ y, |a y| ≤ 2) :
    ∑ t ∈ range τ, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) ≤
      16 * cmax * (1 + Lsq / lam) * B ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) := by
  have hK : 0 < 1 + Lsq / lam := by positivity
  set κ := ε ^ 2 / (16 * cmax * (1 + Lsq / lam) * B ^ 2) with hκ
  have hκpos : 0 < κ := by positivity
  have hstep : ∀ t ∈ range τ,
      cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) * κ ≤
      Real.log (design lam φ x (t + 1)).det - Real.log (design lam φ x t).det := by
    intro t ht
    have ht' : t < τ := mem_range.mp ht
    obtain ⟨a, hga, ha⟩ := hdict t ht'
    have hVt := design_coercive lam φ x t
    have hP : 0 ≤ qinv (design lam φ x t) (φ (x t)) := hVt.qinv_nonneg hlam _
    have hρ0 : 0 ≤ cdRho (design lam φ x t) φ cost (g t) (x t) :=
      cdRho_nonneg hVt hlam φ cost (fun x => (hcost x).1) (g t) (x t)
    have h1 := gate_step hVt hlam φ cost hcost hφ (g t) a hga ha (x t)
    have h2 : qinv (design lam φ x t) (φ (x t)) / (1 + qinv (design lam φ x t) (φ (x t))) ≤
        Real.log (1 + qinv (design lam φ x t) (φ (x t))) := by
      have h := Real.one_sub_inv_le_log_of_pos
        (show 0 < 1 + qinv (design lam φ x t) (φ (x t)) by linarith)
      have he : qinv (design lam φ x t) (φ (x t)) / (1 + qinv (design lam φ x t) (φ (x t))) =
          1 - (1 + qinv (design lam φ x t) (φ (x t)))⁻¹ := by
        field_simp
        ring
      rw [he]
      exact h
    have h3 : Real.log (design lam φ x (t + 1)).det - Real.log (design lam φ x t).det =
        Real.log (1 + qinv (design lam φ x t) (φ (x t))) := by
      rw [design_det_succ hlam, Real.log_mul (design_det_pos hlam φ x t).ne' (by linarith)]
      ring
    have hβt := hβ t ht'
    have h4 : κ ≤ qinv (design lam φ x t) (g t) / (4 * cmax * (1 + Lsq / lam)) := by
      have h5 : ε ^ 2 / (4 * B ^ 2) ≤ ε ^ 2 / (4 * β t ^ 2) := by
        have hb : β t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hβt.1.le hβt.2 2
        have hbpos : 0 < 4 * β t ^ 2 := by have := hβt.1; positivity
        exact div_le_div_of_nonneg_left (by positivity) hbpos (by linarith)
      have h6 : κ = ε ^ 2 / (4 * B ^ 2) / (4 * cmax * (1 + Lsq / lam)) := by
        rw [hκ, div_div]
        congr 1
        ring
      rw [h6]
      exact div_le_div_of_nonneg_right (h5.trans (hwidth t ht')) (by positivity)
    have h7 : cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) * κ ≤
        cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) *
          qinv (design lam φ x t) (g t) / (4 * cmax * (1 + Lsq / lam)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (hcost (x t)).1.le hρ0)
    rw [h3]
    exact (h7.trans h1).trans h2
  have hsum : (∑ t ∈ range τ, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t)) * κ ≤
      Real.log (design lam φ x τ).det - Real.log (design lam φ x 0).det := by
    rw [sum_mul, ← sum_range_sub (fun t => Real.log (design lam φ x t).det) τ]
    exact sum_le_sum hstep
  have hlog : Real.log (design lam φ x τ).det - Real.log (design lam φ x 0).det =
      Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) := by
    rw [design_det_zero, Real.log_div (design_det_pos hlam φ x τ).ne' (by positivity)]
  rw [hlog] at hsum
  have hfin : ∑ t ∈ range τ, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) ≤
      Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) / κ :=
    (le_div_iff₀ hκpos).mpr hsum
  refine hfin.trans (le_of_eq ?_)
  rw [hκ]
  field_simp

/-- **A safeguarded policy** (final clause of `thm:t4-finite-sample`): at every time at which
the stopping test fails, `g t` is the safeguarded contrast of Algorithm 1.  The query `x t`
is arbitrary. -/
def SafeRun (lam : ℝ) (φ : X → n → ℝ) (ι : Z → X) (supp : A → Finset Z) (ε : ℝ)
    (x : ℕ → X) (g : ℕ → n → ℝ) (m : ℕ → n → ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ t, ¬ CDCertified lam φ ι supp ε x m β t →
    SafeContrast (design lam φ x t) (m t) (β t) ε φ ι supp (g t)

/-- **Retention of cumulative cost-weighted contrast progress**: with initial credit `B₀`,
over every uncertified prefix `γ ∑ c_{x_t} ≤ B₀ + ∑ c_{x_t} ρ_t(x_t)`.  The main-text clause
is `B₀ = 0`. -/
def Retains (lam : ℝ) (φ : X → n → ℝ) (cost : X → ℝ) (ι : Z → X) (supp : A → Finset Z)
    (ε γ B0 : ℝ) (x : ℕ → X) (g : ℕ → n → ℝ) (m : ℕ → n → ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ T, (∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t) →
    γ * ∑ t ∈ range T, cost (x t) ≤
      B0 + ∑ t ∈ range T, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t)

/-- The hard `γ`-progress gate `ρ_t(x_{t+1}) ≥ γ` retains `γ` of the progress (no credit). -/
theorem retains_of_hard_gate (lam : ℝ) (φ : X → n → ℝ) (cost : X → ℝ) (ι : Z → X)
    (supp : A → Finset Z) (ε γ : ℝ) (x : ℕ → X) (g : ℕ → n → ℝ) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hcost : ∀ x, 0 < cost x)
    (hgate : ∀ t, ¬ CDCertified lam φ ι supp ε x m β t →
      γ ≤ cdRho (design lam φ x t) φ cost (g t) (x t)) :
    Retains lam φ cost ι supp ε γ 0 x g m β := by
  intro T hT
  rw [zero_add, mul_sum]
  refine sum_le_sum (fun t ht => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hgate t (hT t (mem_range.mp ht))) (hcost _).le

/-- The accumulated-progress credit gate `eq:credit-gate` retains `γ` of the progress up to
the initial credit: a nonnegative credit sequence with
`B_{t+1} ≤ B_t + c_{x_{t+1}} (ρ_t(x_{t+1}) - γ)` on uncertified steps (the cap `B_max` only
tightens this inequality). -/
theorem retains_of_credit_gate (lam : ℝ) (φ : X → n → ℝ) (cost : X → ℝ) (ι : Z → X)
    (supp : A → Finset Z) (ε γ : ℝ) (x : ℕ → X) (g : ℕ → n → ℝ) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (Bc : ℕ → ℝ) (hB0 : ∀ t, 0 ≤ Bc t)
    (hgate : ∀ t, ¬ CDCertified lam φ ι supp ε x m β t →
      Bc (t + 1) ≤ Bc t +
        cost (x t) * (cdRho (design lam φ x t) φ cost (g t) (x t) - γ)) :
    Retains lam φ cost ι supp ε γ (Bc 0) x g m β := by
  intro T hT
  have key : ∀ S, S ≤ T → Bc S ≤ Bc 0 +
      ∑ t ∈ range S, cost (x t) * cdRho (design lam φ x t) φ cost (g t) (x t) -
        γ * ∑ t ∈ range S, cost (x t) := by
    intro S
    induction S with
    | zero => intro _; simp
    | succ S ih =>
      intro hS
      have h1 := ih (by omega)
      have h2 := hgate S (hT S (by omega))
      rw [sum_range_succ, sum_range_succ]
      nlinarith
  have := key T le_rfl
  linarith [hB0 T]

/-- **The `1/γ` cost bound over an uncertified prefix** (`eq:credit-gate-bound`): for a
safeguarded policy retaining `γ` of the progress with initial credit `B₀`,
`∑_{t<T} c_{x_t} ≤ B₀/γ + (1/γ) · 16 c_max (1 + L²/λ) β_{T-1}² / ε² · log (det V_T / λ^d)`. -/
theorem gate_cost {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax Lsq ε γ B0 : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : 0 < γ) (ι : Z → X) (supp : A → Finset Z)
    (x : ℕ → X) (g : ℕ → n → ℝ) (m : ℕ → n → ℝ) (β : ℕ → ℝ)
    (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hrun : SafeRun lam φ ι supp ε x g m β)
    (hret : Retains lam φ cost ι supp ε γ B0 x g m β)
    (T : ℕ) (hT : ∀ t < T, ¬ CDCertified lam φ ι supp ε x m β t) :
    ∑ t ∈ range T, cost (x t) ≤
      B0 / γ + 1 / γ * (16 * cmax * (1 + Lsq / lam) * β (T - 1) ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x T).det / lam ^ Fintype.card n)) := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  have hspec : ∀ t, t < T → ε ^ 2 / (4 * β t ^ 2) < qinv (design lam φ x t) (g t) ∧
      ∃ a : X → ℝ, g t = ∑ y, a y • φ y ∧ ∑ y, |a y| ≤ 2 := fun t ht =>
    safeContrast_spec (design_coercive lam φ x t) hlam (hβpos t) hε.le φ ι supp
      (fun a ha => hT t ht ⟨a, ha⟩) (hrun t (hT t ht))
  have hprog := gate_progress hlam φ cost hcost hcmax hφ hLsq hε (hβpos (T - 1)) T x g β
    (fun t ht => ⟨hβpos t, hβmono (by omega)⟩) (fun t ht => (hspec t ht).1.le)
    (fun t ht => (hspec t ht).2)
  have h := hret T hT
  have e : B0 / γ + 1 / γ * (16 * cmax * (1 + Lsq / lam) * β (T - 1) ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x T).det / lam ^ Fintype.card n)) =
      (B0 + 16 * cmax * (1 + Lsq / lam) * β (T - 1) ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x T).det / lam ^ Fintype.card n)) / γ := by
    field_simp
  rw [e, le_div_iff₀ hγ]
  linarith

/-- **Termination of a progress-retaining safeguarded policy.**  If for some `T`
`(1/γ) · 16 c_max (1 + L²/λ) / ε² · β_{T-1}² · d log (1 + T L² / (d λ)) < c_min T`,
the stopping test passes at some `t < T`. -/
theorem gate_terminates [Nonempty n] {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ)
    (cost : X → ℝ) {cmax cmin Lsq ε γ : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hcmin : ∀ x, cmin ≤ cost x) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (hγ : 0 < γ)
    (ι : Z → X) (supp : A → Finset Z) (x : ℕ → X) (g : ℕ → n → ℝ) (m : ℕ → n → ℝ)
    (β : ℕ → ℝ) (hβpos : ∀ t, 0 < β t) (hβmono : Monotone β)
    (hrun : SafeRun lam φ ι supp ε x g m β)
    (hret : Retains lam φ cost ι supp ε γ 0 x g m β) {T : ℕ}
    (hT : 16 * (cmax / γ) * (1 + Lsq / lam) / ε ^ 2 * β (T - 1) ^ 2 *
      (Fintype.card n * Real.log (1 + T * Lsq / (Fintype.card n * lam))) < cmin * T) :
    ∃ t < T, CDCertified lam φ ι supp ε x m β t := by
  by_contra hcon
  push Not at hcon
  have hpre := gate_cost hlam φ cost hcost hφ hε hγ ι supp x g m β hβpos hβmono hrun hret T hcon
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 < cmax := (hcost x0).1.trans_le (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  have hlog := log_design_det_le hlam hLsq φ hφ x T
  have hsum : cmin * T ≤ ∑ t ∈ range T, cost (x t) := by
    have h := Finset.card_nsmul_le_sum (range T) (fun t => cost (x t)) cmin
      (fun t _ => hcmin (x t))
    rw [card_range, nsmul_eq_mul] at h
    linarith [mul_comm cmin (T : ℝ)]
  have h1 : 0 ≤ 1 + Lsq / lam := by have := div_nonneg hLsq hlam.le; linarith
  have hK : 0 ≤ 16 * (cmax / γ) * (1 + Lsq / lam) / ε ^ 2 * β (T - 1) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg hcmax.le hγ.le)) h1) (sq_nonneg _)) (sq_nonneg _)
  have e : 0 / γ + 1 / γ * (16 * cmax * (1 + Lsq / lam) * β (T - 1) ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x T).det / lam ^ Fintype.card n)) =
      16 * (cmax / γ) * (1 + Lsq / lam) / ε ^ 2 * β (T - 1) ^ 2 *
        Real.log ((design lam φ x T).det / lam ^ Fintype.card n) := by
    field_simp
    ring
  rw [e] at hpre
  have := mul_le_mul_of_nonneg_left hlog hK
  linarith

/-- **Exact CD-Joint retains all of the progress** (`γ = 1`): a run of Algorithm 1 is a
safeguarded policy whose queries have `ρ_t = 1`, so the clause below contains the main bound
`eq:t4-bound`, and its hypotheses are satisfiable (runs of Algorithm 1 exist,
`LiteralG3.t4_finite_sample_gaussian_seq`). -/
theorem retains_of_cdRun {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax Lsq ε : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (ι : Z → X) (supp : A → Finset Z)
    (x : ℕ → X) (m : ℕ → n → ℝ) (β : ℕ → ℝ) (hβpos : ∀ t, 0 < β t)
    (hrun : CDRun lam φ cost ι supp ε x m β) :
    ∃ g : ℕ → n → ℝ, SafeRun lam φ ι supp ε x g m β ∧
      Retains lam φ cost ι supp ε 1 0 x g m β := by
  classical
  have hex : ∀ t, ∃ g : n → ℝ, ¬ CDCertified lam φ ι supp ε x m β t →
      SafeContrast (design lam φ x t) (m t) (β t) ε φ ι supp g ∧
        ∀ x', cdScore (design lam φ x t) φ cost g x' ≤
          cdScore (design lam φ x t) φ cost g (x t) := by
    intro t
    by_cases h : CDCertified lam φ ι supp ε x m β t
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨g, hg⟩ := (cdStep_iff _ _ _ _ _ _ _ _ _).mp (hrun t h)
      exact ⟨g, fun _ => hg⟩
  choose g hg using hex
  refine ⟨g, fun t ht => (hg t ht).1, ?_⟩
  refine retains_of_hard_gate lam φ cost ι supp ε 1 x g m β (fun x => (hcost x).1) ?_
  intro t ht
  obtain ⟨hsafe, hsel⟩ := hg t ht
  have hVt := design_coercive lam φ x t
  obtain ⟨hw, a, hga, ha⟩ := safeContrast_spec hVt hlam (hβpos t) hε.le φ ι supp
    (fun a ha => ht ⟨a, ha⟩) hsafe
  have hQ : 0 < qinv (design lam φ x t) (g t) :=
    lt_of_le_of_lt (by have := hβpos t; positivity) hw
  have hcmax : 0 < cmax := (hcost (x t)).1.trans_le (hcost (x t)).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ (x t))).trans (hφ (x t))
  have hsup := score_sup_ge hVt hlam φ cost hcost hφ (g t) a hga ha (x t)
  have hpos : 0 < univ.sup' ⟨x t, mem_univ (x t)⟩ (cdScore (design lam φ x t) φ cost (g t)) :=
    lt_of_lt_of_le (by positivity) hsup
  have heq : cdScore (design lam φ x t) φ cost (g t) (x t) =
      univ.sup' ⟨x t, mem_univ (x t)⟩ (cdScore (design lam φ x t) φ cost (g t)) :=
    le_antisymm (le_sup' _ (mem_univ _)) (sup'_le _ _ (fun y _ => hsel y))
  unfold cdRho
  rw [heq, div_self hpos.ne']

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `thm:t4-finite-sample`, final clause (progress-retaining safeguarded
policies).**

Model and radius exactly as in `LiteralF1.t4_finite_sample` (fixed features, finite
dictionary containing the terminal features, `λ > 0`, costs `0 < c_x ≤ c_max`, a positive
nondecreasing anytime-valid radius with `liminf β_t² log t / t = 0`).  On every path the
policy is safeguarded (`SafeRun`: the contrast `g_t` of every uncertified step is the
safeguarded contrast of Algorithm 1; the queries are otherwise arbitrary) and retains at
least `γ > 0` of the cumulative cost-weighted contrast progress (`Retains … γ 0`:
`γ ∑_{t<T} c_{x_t} ≤ ∑_{t<T} c_{x_t} ρ_t(x_t)` over uncertified prefixes; ensured by the hard
gate, `retains_of_hard_gate`, and by the credit gate with zero initial credit,
`retains_of_credit_gate`).  Then

* on every path the policy returns (the stopping test passes at `τ = cdStop`) and the
  cumulative cost is at most `1/γ` times the right side of `eq:t4-bound` (for `τ = 0` both
  sides are zero);
* on simultaneous coverage every action passing the test at `τ` is `ε`-optimal;
* hence with probability at least `1 - δ` every such action is `ε`-optimal. -/
theorem t4_gate [Nonempty n] [IsProbabilityMeasure μ] {lam δ γ : ℝ} (hlam : 0 < lam)
    (hγ : 0 < γ) (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq ε : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hε : 0 < ε) (ι : Z → X) (supp : A → Finset Z)
    (hne : ∀ a, (supp a).Nonempty) (θs : n → ℝ) (x : ℕ → Ω → X) (g : ℕ → Ω → n → ℝ)
    (m : ℕ → Ω → n → ℝ)
    (β : ℕ → Ω → ℝ) (hβpos : ∀ t ω, 0 < β t ω) (hβmono : ∀ ω, Monotone fun t => β t ω)
    (hcov : μ {ω | ∃ t, β t ω ^ 2 <
      (θs - m t ω) ⬝ᵥ design lam φ (fun s => x s ω) t *ᵥ (θs - m t ω)} ≤ ENNReal.ofReal δ)
    (hliminf : ∀ ω, Filter.liminf
      (fun t : ℕ => ((β t ω ^ 2 * Real.log t / t : ℝ) : EReal)) atTop = 0)
    (hrun : ∀ ω, SafeRun lam φ ι supp ε (fun s => x s ω) (fun t => g t ω) (fun t => m t ω)
      (fun t => β t ω))
    (hret : ∀ ω, Retains lam φ cost ι supp ε γ 0 (fun s => x s ω) (fun t => g t ω)
      (fun t => m t ω) (fun t => β t ω)) :
    (∀ ω, CDCertified lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)
        (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ∧
      ∑ t ∈ range (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω)
          (fun t => β t ω)), cost (x t ω) ≤
        1 / γ * (16 * cmax * (1 + Lsq / lam) *
          β (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω) - 1)
            ω ^ 2 / ε ^ 2 *
          Real.log ((design lam φ (fun s => x s ω)
            (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω)
              (fun t => β t ω))).det / lam ^ Fintype.card n))) ∧
    (∀ ω, (∀ t, (θs - m t ω) ⬝ᵥ design lam φ (fun s => x s ω) t *ᵥ (θs - m t ω) ≤
          β t ω ^ 2) →
      ∀ r : A,
        cdDualCert (design lam φ (fun s => x s ω)
            (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)))
          (fun z => φ (ι z))
          (m (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω)
          (β (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω)
          ε (supp r) →
        regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε) ∧
    μ {ω | ¬ ∀ r : A,
        cdDualCert (design lam φ (fun s => x s ω)
            (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)))
          (fun z => φ (ι z))
          (m (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω)
          (β (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω)
          ε (supp r) →
        regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε} ≤ ENNReal.ofReal δ := by
  obtain ⟨x0⟩ : Nonempty X := ⟨ι (Classical.arbitrary Z)⟩
  have hcmax : 0 ≤ cmax := (hcost x0).1.le.trans (hcost x0).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ x0)).trans (hφ x0)
  obtain ⟨xm, -, hxm⟩ := (univ : Finset X).exists_min_image cost ⟨x0, mem_univ _⟩
  have hstop : ∀ ω, ∃ t, CDCertified lam φ ι supp ε (fun s => x s ω) (fun t => m t ω)
      (fun t => β t ω) t := fun ω => by
    have hfreq := (liminf_ereal_eq_zero_iff (u := fun t : ℕ => β t ω ^ 2 * Real.log t / t)
      (radius_ratio_nonneg (fun t => β t ω))).mp (hliminf ω)
    obtain ⟨T, hT⟩ := cd_growth_of_frequently (n := n) (ε := ε) (β := fun t => β t ω) hlam
      (div_nonneg hcmax hγ.le) (hcost xm).1 hLsq (exists_of_frequently hfreq)
    obtain ⟨t, -, ht⟩ := gate_terminates hlam φ cost hcost (fun y => hxm y (mem_univ _)) hφ hε
      hγ ι supp (fun s => x s ω) (fun t => g t ω) (fun t => m t ω) (fun t => β t ω)
      (fun t => hβpos t ω) (hβmono ω) (hrun ω) (hret ω) hT
    exact ⟨t, ht⟩
  have hopt : ∀ ω, (θs - m (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω)
        (fun t => β t ω)) ω) ⬝ᵥ design lam φ (fun s => x s ω)
          (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) *ᵥ
        (θs - m (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω)
          (fun t => β t ω)) ω) ≤
        β (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω ^ 2 →
      ∀ r : A,
        cdDualCert (design lam φ (fun s => x s ω)
            (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)))
          (fun z => φ (ι z))
          (m (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω)
          (β (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) ω)
          ε (supp r) →
        regret (supp r) (hne r) (fun z => φ (ι z) ⬝ᵥ θs) ≤ ε := fun ω hc r hr =>
    (cdDualCert_iff (design_coercive lam φ (fun s => x s ω) _) hlam (hne r)
      (hβpos _ ω).le _ _).mp hr θs hc
  refine ⟨fun ω => ?_, fun ω hc r hr => hopt ω (hc _) r hr, ?_⟩
  · have hmem : CDCertified lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)
        (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω)) :=
      Nat.sInf_mem (s := {t | CDCertified lam φ ι supp ε (fun s => x s ω) (fun t => m t ω)
        (fun t => β t ω) t}) (hstop ω)
    refine ⟨hmem, ?_⟩
    have h := gate_cost hlam φ cost hcost hφ hε hγ ι supp (fun s => x s ω) (fun t => g t ω)
      (fun t => m t ω) (fun t => β t ω) (fun t => hβpos t ω) (hβmono ω) (hrun ω) (hret ω)
      (cdStop lam φ ι supp ε (fun s => x s ω) (fun t => m t ω) (fun t => β t ω))
      (fun t ht hc => absurd (Nat.sInf_le (s := {t | CDCertified lam φ ι supp ε
        (fun s => x s ω) (fun t => m t ω) (fun t => β t ω) t}) hc) (not_le.mpr ht))
    rwa [zero_div, zero_add] at h
  · refine (measure_mono ?_).trans hcov
    intro ω hω
    by_contra hgood
    apply hω
    intro r hr
    exact hopt ω (not_lt.mp fun h => hgood ⟨_, h⟩) r hr

end Gate

/-! ## `prop:directed-containment` -/

section Containment

open Set
open scoped RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The support function `h_A(u) = sup_{v ∈ A} ⟨v, u⟩`. -/
noncomputable def hsupp (A : Set E) (u : E) : ℝ := sSup ((fun v => ⟪v, u⟫) '' A)

lemma hsupp_bdd {A : Set E} (hA : IsCompact A) (u : E) :
    BddAbove ((fun v => ⟪v, u⟫) '' A) :=
  (hA.image (by fun_prop)).bddAbove

lemma le_hsupp {A : Set E} (hA : IsCompact A) {v : E} (hv : v ∈ A) (u : E) :
    ⟪v, u⟫ ≤ hsupp A u :=
  le_csSup (hsupp_bdd hA u) ⟨v, hv, rfl⟩

lemma hsupp_le {A : Set E} (hne : A.Nonempty) {u : E} {c : ℝ} (h : ∀ v ∈ A, ⟪v, u⟫ ≤ c) :
    hsupp A u ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

lemma exists_hsupp {A : Set E} (hA : IsCompact A) (hne : A.Nonempty) (u : E) :
    ∃ v ∈ A, hsupp A u = ⟪v, u⟫ := by
  obtain ⟨v, hv, hmax⟩ := hA.exists_isMaxOn hne
    (f := fun v => ⟪v, u⟫) (by fun_prop : Continuous fun v : E => ⟪v, u⟫).continuousOn
  exact ⟨v, hv, le_antisymm (hsupp_le hne (fun w hw => hmax hw)) (le_hsupp hA hv u)⟩

lemma hsupp_add_le {A : Set E} (hA : IsCompact A) (hne : A.Nonempty) (u u' : E) :
    hsupp A (u + u') ≤ hsupp A u + hsupp A u' :=
  hsupp_le hne (fun v hv => by
    rw [inner_add_right]
    exact add_le_add (le_hsupp hA hv u) (le_hsupp hA hv u'))

lemma hsupp_smul {A : Set E} (hA : IsCompact A) (hne : A.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (u : E) : hsupp A (t • u) = t * hsupp A u := by
  apply le_antisymm
  · refine hsupp_le hne (fun v hv => ?_)
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (le_hsupp hA hv u) ht
  · obtain ⟨v, hv, hvu⟩ := exists_hsupp hA hne u
    rw [hvu, ← inner_smul_right]
    exact le_hsupp hA hv _

lemma hsupp_lipschitz {A : Set E} (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ K : NNReal, LipschitzWith K (hsupp A) := by
  obtain ⟨R, hR0, hR⟩ := hA.isBounded.exists_pos_norm_le
  refine ⟨Real.toNNReal R, LipschitzWith.of_le_add_mul' R (fun u u' => ?_)⟩
  refine hsupp_le hne (fun v hv => ?_)
  have h1 : ⟪v, u⟫ = ⟪v, u'⟫ + ⟪v, u - u'⟫ := by rw [← inner_add_right]; simp
  have h2 : ⟪v, u - u'⟫ ≤ R * dist u u' := by
    rw [dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hR v hv) (norm_nonneg _))
  have h3 := le_hsupp hA hv u'
  linarith

lemma continuous_hsupp {A : Set E} (hA : IsCompact A) (hne : A.Nonempty) :
    Continuous (hsupp A) := by
  obtain ⟨K, hK⟩ := hsupp_lipschitz hA hne
  exact hK.continuous

lemma hsupp_mono {A B : Set E} (hB : IsCompact B) (hne : A.Nonempty) (h : A ⊆ B) (u : E) :
    hsupp A u ≤ hsupp B u :=
  hsupp_le hne (fun _ hv => le_hsupp hB (h hv) u)

/-- `C₀ = conv (C ∪ {0})`. -/
def hull0 (C : Set E) : Set E := convexHull ℝ (insert 0 C)

lemma hull0_eq {C : Set E} (hCc : Convex ℝ C) (hCne : C.Nonempty) :
    hull0 C = (fun x : ℝ × E => x.1 • x.2) '' (Icc (0 : ℝ) 1 ×ˢ C) := by
  unfold hull0
  apply Set.Subset.antisymm
  · rw [convexHull_insert hCne, hCc.convexHull_eq]
    intro θ hθ
    obtain ⟨a, ha, b, hb, hseg⟩ := mem_convexJoin.mp hθ
    rw [mem_singleton_iff] at ha
    subst ha
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hseg
    refine ⟨(t, b), ⟨⟨ht, by linarith⟩, hb⟩, by simp⟩
  · rintro _ ⟨⟨t, θ⟩, ⟨⟨ht0, ht1⟩, hθ⟩, rfl⟩
    have h0 : (0 : E) ∈ convexHull ℝ (insert 0 C) := subset_convexHull ℝ _ (mem_insert _ _)
    have h1 : θ ∈ convexHull ℝ (insert 0 C) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ hθ)
    have := (convex_convexHull ℝ (insert (0 : E) C)) h0 h1 (sub_nonneg.mpr ht1) ht0
      (by ring)
    simpa using this

lemma isCompact_hull0 {C : Set E} (hC : IsCompact C) (hCc : Convex ℝ C) (hCne : C.Nonempty) :
    IsCompact (hull0 C) := by
  rw [hull0_eq hCc hCne]
  exact (isCompact_Icc.prod hC).image (by fun_prop)

lemma hull0_nonempty (C : Set E) : (hull0 C).Nonempty :=
  ⟨0, subset_convexHull ℝ _ (mem_insert _ _)⟩

lemma subset_hull0 (C : Set E) : C ⊆ hull0 C :=
  fun _ h => subset_convexHull ℝ _ (mem_insert_of_mem _ h)

/-- `K_ε(C) = {u : h_{C₀}(u) ≤ ε}`. -/
def Keps (C : Set E) (ε : ℝ) : Set E := {u | hsupp (hull0 C) u ≤ ε}

/-- Worst-case regret over `C` of the retained feature set `P_a` against `P`:
`R_C(a) = sup_{θ ∈ C} [max_{q ∈ P} ⟨q, θ⟩ - max_{p ∈ P_a} ⟨p, θ⟩]`. -/
noncomputable def RC (P Pa C : Set E) : ℝ :=
  sSup ((fun θ => hsupp P θ - hsupp Pa θ) '' C)

/-- **A minimax step by finite subcover and separation.**  If every point of a compact convex
set `D` is strictly above level `c` in some direction of a convex set `Θ`, a single direction
of `Θ` works for all of `D`. -/
theorem exists_dominating {D Θ : Set E} (hD : IsCompact D) (hDc : Convex ℝ D)
    (hΘc : Convex ℝ Θ) (hΘne : Θ.Nonempty) {c : ℝ}
    (h : ∀ d ∈ D, ∃ θ ∈ Θ, c < ⟪d, θ⟫) : ∃ θ ∈ Θ, ∀ d ∈ D, c < ⟪d, θ⟫ := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · obtain ⟨θ, hθ⟩ := hΘne
    exact ⟨θ, hθ, fun d hd => absurd hd (notMem_empty d)⟩
  choose! θf hθf using h
  have hopen : ∀ d ∈ D, IsOpen {x : E | c < ⟪x, θf d⟫} := fun d _ =>
    isOpen_lt continuous_const (by fun_prop)
  have hcover : D ⊆ ⋃ d ∈ D, {x : E | c < ⟪x, θf d⟫} := fun d hd =>
    mem_iUnion₂.mpr ⟨d, hd, (hθf d hd).2⟩
  obtain ⟨b, hbD, hbfin, hbcover⟩ := hD.elim_finite_subcover_image hopen hcover
  set T : Finset E := hbfin.toFinset with hT
  have hTD : ∀ i : T, (i : E) ∈ D := fun i => hbD (hbfin.mem_toFinset.mp i.2)
  -- the evaluation map into `ℝ^T`
  let Ψ : E →ₗ[ℝ] (T → ℝ) := LinearMap.pi (fun i => (innerSL ℝ (θf i)).toLinearMap)
  have hΨ : ∀ d (i : T), Ψ d i = ⟪d, θf i⟫ := fun d i => by
    simp [Ψ, real_inner_comm]
  have hΨc : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  set B : Set (T → ℝ) := {x | ∀ i, x i ≤ c} with hB
  have hBcl : IsClosed B := by
    have : B = ⋂ i, {x : T → ℝ | x i ≤ c} := by ext x; simp [hB]
    rw [this]
    exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
  have hBc : Convex ℝ B := by
    intro x hx y hy a b' ha hb hab i
    have h1 := hx i
    have h2 := hy i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : a * c + b' * c = c := by rw [← add_mul, hab, one_mul]
    have e1 := mul_le_mul_of_nonneg_left h1 ha
    have e2 := mul_le_mul_of_nonneg_left h2 hb
    linarith
  have hdisj : Disjoint (Ψ '' D) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨d, hd, rfl⟩ hmem
    obtain ⟨i, hi, hci⟩ := mem_iUnion₂.mp (hbcover hd)
    have := hmem ⟨i, hbfin.mem_toFinset.mpr hi⟩
    rw [hΨ] at this
    exact absurd hci (not_lt.mpr this)
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (hDc.linear_image Ψ) (hD.image hΨc) hBc hBcl hdisj
  set lam : T → ℝ := fun i => f (Pi.single i 1) with hlam
  have hf : ∀ x : T → ℝ, f x = ∑ i, x i * lam i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : (Pi.single i (x i) : T → ℝ) = x i • Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this, map_smul, smul_eq_mul]
  have hx0 : (fun _ : T => c) ∈ B := fun i => le_rfl
  have hlam0 : ∀ i, lam i ≤ 0 := by
    intro i
    by_contra hpos
    push Not at hpos
    have hgap := hfv _ hx0
    set N := (f (fun _ : T => c) - v) / lam i with hN
    have hN0 : 0 ≤ N := div_nonneg (by linarith) hpos.le
    have hmem : (fun _ : T => c) - N • (Pi.single i 1 : T → ℝ) ∈ B := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      · simp [hj]
    have h1 := hfv _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at h1
    have h2 : N * f (Pi.single i 1) = f (fun _ : T => c) - v := by
      rw [hN]
      exact div_mul_cancel₀ _ hpos.ne'
    linarith
  -- the separating combination
  have hkey : ∀ d ∈ D, 0 < ∑ i : T, (-lam i) * (⟪d, θf i⟫ - c) := by
    intro d hd
    have h1 := hfu _ ⟨d, hd, rfl⟩
    have h2 := hfv _ hx0
    rw [hf] at h1 h2
    have h3 : ∑ i : T, (-lam i) * (⟪d, θf i⟫ - c) =
        ∑ i : T, c * lam i - ∑ i : T, Ψ d i * lam i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hΨ]
      ring
    rw [h3]
    linarith
  set s := ∑ i : T, (-lam i) with hs
  have hs0 : 0 < s := by
    obtain ⟨d0, hd0⟩ := hDne
    have h1 := hkey d0 hd0
    by_contra hneg
    push Not at hneg
    have hall : ∀ i ∈ (Finset.univ : Finset T), -lam i = 0 := by
      have hnn : ∀ i ∈ (Finset.univ : Finset T), 0 ≤ -lam i := fun i _ => by
        have := hlam0 i; linarith
      have hz : ∑ i : T, (-lam i) = 0 := le_antisymm hneg (Finset.sum_nonneg hnn)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    have : ∑ i : T, (-lam i) * (⟪d0, θf i⟫ - c) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hall i hi, zero_mul])
    linarith
  refine ⟨∑ i : T, (-lam i / s) • θf i, ?_, fun d hd => ?_⟩
  · refine hΘc.sum_mem (fun i _ => div_nonneg (by have := hlam0 i; linarith) hs0.le) ?_
      (fun i _ => (hθf i (hTD i)).1)
    rw [← Finset.sum_div, div_self hs0.ne']
  · have h1 := hkey d hd
    have h2 : ⟪d, ∑ i : T, (-lam i / s) • θf i⟫ - c =
        (∑ i : T, (-lam i) * (⟪d, θf i⟫ - c)) / s := by
      rw [inner_sum, Finset.sum_div]
      have h3 : c = ∑ i : T, (-lam i) * c / s := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← hs]
        field_simp
      conv_lhs => rw [h3]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_smul_right]
      ring
    have h4 : 0 < ⟪d, ∑ i : T, (-lam i / s) • θf i⟫ - c := by
      rw [h2]
      exact div_pos h1 hs0
    linarith

variable {P Pa C : Set E}

/-- The inner minimum `min_{p ∈ P_a} h_{C₀}(q - p)` is attained. -/
lemma exists_inner_min (hPa : IsCompact Pa) (hPane : Pa.Nonempty) (hC : IsCompact C)
    (hCc : Convex ℝ C) (hCne : C.Nonempty) (q : E) :
    ∃ p ∈ Pa, IsLeast ((fun p => hsupp (hull0 C) (q - p)) '' Pa) (hsupp (hull0 C) (q - p)) := by
  have hcont : Continuous fun p : E => hsupp (hull0 C) (q - p) :=
    (continuous_hsupp (isCompact_hull0 hC hCc hCne) (hull0_nonempty C)).comp (by fun_prop)
  obtain ⟨p, hp, hmin⟩ := hPa.exists_isMinOn hPane hcont.continuousOn
  exact ⟨p, hp, ⟨p, hp, rfl⟩, by rintro _ ⟨p', hp', rfl⟩; exact hmin hp'⟩

lemma regret_nonneg' (hP : IsCompact P) (hPane : Pa.Nonempty) (hsub : Pa ⊆ P) (θ : E) :
    0 ≤ hsupp P θ - hsupp Pa θ :=
  sub_nonneg.mpr (hsupp_mono hP hPane hsub θ)

lemma continuous_regret (hP : IsCompact P) (hPne : P.Nonempty) (hPa : IsCompact Pa)
    (hPane : Pa.Nonempty) : Continuous fun θ : E => hsupp P θ - hsupp Pa θ :=
  (continuous_hsupp hP hPne).sub (continuous_hsupp hPa hPane)

lemma regret_le_RC (hP : IsCompact P) (hPne : P.Nonempty) (hPa : IsCompact Pa)
    (hPane : Pa.Nonempty) (hC : IsCompact C) {θ : E} (hθ : θ ∈ C) :
    hsupp P θ - hsupp Pa θ ≤ RC P Pa C :=
  le_csSup (hC.image (continuous_regret hP hPne hPa hPane)).bddAbove ⟨θ, hθ, rfl⟩

/-- Adjoining `0` to the convex set `C` does not increase maximum regret. -/
lemma regret_hull0_le_RC (hP : IsCompact P) (hPne : P.Nonempty) (hPa : IsCompact Pa)
    (hPane : Pa.Nonempty) (hsub : Pa ⊆ P) (hC : IsCompact C) (hCc : Convex ℝ C)
    (hCne : C.Nonempty) {θ : E} (hθ : θ ∈ hull0 C) :
    hsupp P θ - hsupp Pa θ ≤ RC P Pa C := by
  rw [hull0_eq hCc hCne] at hθ
  obtain ⟨⟨t, θ'⟩, ⟨⟨ht0, ht1⟩, hθ'⟩, rfl⟩ := hθ
  simp only
  rw [hsupp_smul hP hPne ht0, hsupp_smul hPa hPane ht0, ← mul_sub]
  have h1 := regret_nonneg' hP hPane hsub θ'
  have h2 := regret_le_RC hP hPne hPa hPane hC hθ'
  nlinarith

/-- Each inner minimum is at most the worst-case regret (the minimax direction). -/
lemma inner_min_le_RC (hP : IsCompact P) (hPa : IsCompact Pa) (hPac : Convex ℝ Pa)
    (hPane : Pa.Nonempty) (hsub : Pa ⊆ P) (hC : IsCompact C) (hCc : Convex ℝ C)
    (hCne : C.Nonempty) {q : E} (hq : q ∈ P) {p0 : E}
    (hmin : ∀ p ∈ Pa, hsupp (hull0 C) (q - p0) ≤ hsupp (hull0 C) (q - p)) :
    hsupp (hull0 C) (q - p0) ≤ RC P Pa C := by
  have hPne : P.Nonempty := hPane.mono hsub
  have hC0 := isCompact_hull0 hC hCc hCne
  refine le_of_forall_lt_imp_le_of_dense (fun c hc => ?_)
  have hDc : Convex ℝ ((fun p => q - p) '' Pa) := by
    rintro _ ⟨p1, hp1, rfl⟩ _ ⟨p2, hp2, rfl⟩ a b ha hb hab
    refine ⟨a • p1 + b • p2, hPac hp1 hp2 ha hb hab, ?_⟩
    simp only [smul_sub]
    rw [← add_sub_add_comm, ← add_smul, hab, one_smul]
  obtain ⟨θ, hθ, hall⟩ := exists_dominating (hPa.image (by fun_prop : Continuous fun p : E => q - p))
    hDc (convex_convexHull ℝ (insert (0 : E) C)) (hull0_nonempty C) (c := c) (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨v, hv, hvu⟩ := exists_hsupp hC0 (hull0_nonempty C) (q - p)
      refine ⟨v, hv, ?_⟩
      rw [real_inner_comm, ← hvu]
      exact hc.trans_le (hmin p hp))
  obtain ⟨ps, hps, hpsu⟩ := exists_hsupp hPa hPane θ
  have h1 := hall _ ⟨ps, hps, rfl⟩
  rw [inner_sub_left, ← hpsu] at h1
  have h2 := le_hsupp hP hq θ
  have h3 := regret_hull0_le_RC hP hPne hPa hPane hsub hC hCc hCne hθ
  linarith

/-- The regret at a parameter of `C` is at most the inner minimum at a maximising feature. -/
lemma regret_le_inner (hP : IsCompact P) (hPa : IsCompact Pa) (hPane : Pa.Nonempty)
    (hsub : Pa ⊆ P) (hC : IsCompact C) (hCc : Convex ℝ C) (hCne : C.Nonempty) {θ : E}
    (hθ : θ ∈ C) : ∃ q ∈ P, ∀ p ∈ Pa, hsupp P θ - hsupp Pa θ ≤ hsupp (hull0 C) (q - p) := by
  obtain ⟨q, hq, hqu⟩ := exists_hsupp hP (hPane.mono hsub) θ
  refine ⟨q, hq, fun p hp => ?_⟩
  have h1 := le_hsupp hPa hp θ
  have h2 := le_hsupp (isCompact_hull0 hC hCc hCne) (subset_hull0 C hθ) (q - p)
  rw [real_inner_comm, inner_sub_left] at h2
  linarith

/-- **Directed containment, value identity** (`eq:general-directed-containment`, first part):
`R_C(a) = max_{q ∈ P} min_{p ∈ P_a} h_{C₀}(q - p)`, the outer maximum being attained (the
inner minima are attained by `exists_inner_min`). -/
theorem directed_containment_value (hP : IsCompact P) (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa) (hPane : Pa.Nonempty) (hsub : Pa ⊆ P) (hC : IsCompact C)
    (hCc : Convex ℝ C) (hCne : C.Nonempty) :
    IsGreatest ((fun q => sInf ((fun p => hsupp (hull0 C) (q - p)) '' Pa)) '' P)
      (RC P Pa C) := by
  have hPne : P.Nonempty := hPane.mono hsub
  have hval : ∀ q ∈ P, sInf ((fun p => hsupp (hull0 C) (q - p)) '' Pa) ≤ RC P Pa C := by
    intro q hq
    obtain ⟨p0, -, hleast⟩ := exists_inner_min hPa hPane hC hCc hCne q
    rw [hleast.csInf_eq]
    exact inner_min_le_RC hP hPa hPac hPane hsub hC hCc hCne hq
      (fun p hp => hleast.2 ⟨p, hp, rfl⟩)
  refine ⟨?_, by rintro _ ⟨q, hq, rfl⟩; exact hval q hq⟩
  obtain ⟨θ, hθ, hmax⟩ := hC.exists_isMaxOn hCne
    (continuous_regret hP hPne hPa hPane).continuousOn
  have hRC : RC P Pa C = hsupp P θ - hsupp Pa θ :=
    le_antisymm (csSup_le (hCne.image _) (by rintro _ ⟨θ', hθ', rfl⟩; exact hmax hθ'))
      (regret_le_RC hP hPne hPa hPane hC hθ)
  obtain ⟨q, hq, hall⟩ := regret_le_inner hP hPa hPane hsub hC hCc hCne hθ
  refine ⟨q, hq, le_antisymm (hval q hq) ?_⟩
  rw [hRC]
  exact le_csInf (hPane.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hall p hp)

/-- **Directed containment, certificate form** (`eq:general-directed-containment`, second
part): `R_C(a) ≤ ε ⟺ P ⊆ P_a + K_ε(C)`. -/
theorem directed_containment_iff (hP : IsCompact P) (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa) (hPane : Pa.Nonempty) (hsub : Pa ⊆ P) (hC : IsCompact C)
    (hCc : Convex ℝ C) (hCne : C.Nonempty) (ε : ℝ) :
    RC P Pa C ≤ ε ↔ P ⊆ Pa + Keps C ε := by
  constructor
  · intro h q hq
    obtain ⟨p0, hp0, hleast⟩ := exists_inner_min hPa hPane hC hCc hCne q
    have h1 := inner_min_le_RC hP hPa hPac hPane hsub hC hCc hCne hq
      (fun p hp => hleast.2 ⟨p, hp, rfl⟩)
    exact ⟨p0, hp0, q - p0, h1.trans h, by simp⟩
  · intro h
    obtain ⟨⟨q, hq, hqR⟩, -⟩ := directed_containment_value hP hPa hPac hPane hsub hC hCc hCne
    obtain ⟨p, hp, u, hu, rfl⟩ := h hq
    rw [← hqR]
    obtain ⟨p0, hp0, hleast⟩ := exists_inner_min hPa hPane hC hCc hCne (p + u)
    have hbdd : BddBelow ((fun p' => hsupp (hull0 C) (p + u - p')) '' Pa) := ⟨_, hleast.2⟩
    exact (csInf_le hbdd ⟨p, hp, rfl⟩).trans (by simpa [Keps] using hu)

/-- The sublevel set `K_ε(C)` is closed and convex, and a cone when `ε = 0`. -/
theorem Keps_closed_convex (hC : IsCompact C) (hCc : Convex ℝ C) (hCne : C.Nonempty) (ε : ℝ) :
    IsClosed (Keps C ε) ∧ Convex ℝ (Keps C ε) ∧
      (ε = 0 → ∀ u ∈ Keps C ε, ∀ t : ℝ, 0 ≤ t → t • u ∈ Keps C ε) := by
  have hC0 := isCompact_hull0 hC hCc hCne
  have hne := hull0_nonempty C
  refine ⟨isClosed_le (continuous_hsupp hC0 hne) continuous_const, ?_, ?_⟩
  · intro u hu u' hu' a b ha hb hab
    have h1 := hsupp_add_le hC0 hne (a • u) (b • u')
    rw [hsupp_smul hC0 hne ha, hsupp_smul hC0 hne hb] at h1
    have hu1 : hsupp (hull0 C) u ≤ ε := hu
    have hu2 : hsupp (hull0 C) u' ≤ ε := hu'
    show hsupp (hull0 C) (a • u + b • u') ≤ ε
    have e : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    have e1 := mul_le_mul_of_nonneg_left hu1 ha
    have e2 := mul_le_mul_of_nonneg_left hu2 hb
    linarith
  · rintro rfl u hu t ht
    show hsupp (hull0 C) (t • u) ≤ 0
    rw [hsupp_smul hC0 hne ht]
    exact mul_nonpos_of_nonneg_of_nonpos ht hu

/-- The Minkowski sum `P_a + K_ε(C)` is closed and convex. -/
theorem sum_closed_convex (hPa : IsCompact Pa) (hPac : Convex ℝ Pa) (hC : IsCompact C)
    (hCc : Convex ℝ C) (hCne : C.Nonempty) (ε : ℝ) :
    IsClosed (Pa + Keps C ε) ∧ Convex ℝ (Pa + Keps C ε) :=
  ⟨(Keps_closed_convex hC hCc hCne ε).1.add_left_of_isCompact hPa,
    hPac.add (Keps_closed_convex hC hCc hCne ε).2.1⟩

/-- **Only extreme global features need be checked.**  For a compact convex `P` (in
particular a polytope), `P ⊆ P_a + K_ε(C)` iff the extreme points of `P` lie in
`P_a + K_ε(C)`; and if `P` is the convex hull of a set `F` (e.g. the vertices of a polytope),
iff `F ⊆ P_a + K_ε(C)`. -/
theorem containment_extreme (hP : IsCompact P) (hPc : Convex ℝ P) (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa) (hC : IsCompact C) (hCc : Convex ℝ C) (hCne : C.Nonempty) (ε : ℝ) :
    (P ⊆ Pa + Keps C ε ↔ P.extremePoints ℝ ⊆ Pa + Keps C ε) ∧
      ∀ F : Set E, P = convexHull ℝ F → (P ⊆ Pa + Keps C ε ↔ F ⊆ Pa + Keps C ε) := by
  obtain ⟨hcl, hcv⟩ := sum_closed_convex hPa hPac hC hCc hCne ε
  refine ⟨⟨fun h => extremePoints_subset.trans h, fun h => ?_⟩, ?_⟩
  · rw [← closure_convexHull_extremePoints hP hPc]
    exact closure_minimal (convexHull_min h hcv) hcl
  · rintro F rfl
    exact ⟨fun h => (subset_convexHull ℝ F).trans h, fun h => convexHull_min h hcv⟩

/-- **Proposition `prop:directed-containment` (Directed containment).**  For nonempty compact
convex attainable feature sets `P_a ⊆ P` and a nonempty compact convex uncertainty set `C`,
and every `ε` (in particular `ε ≥ 0`):

* `R_C(a) = max_{q ∈ P} min_{p ∈ P_a} h_{C₀}(q - p)`, both optima attained;
* `R_C(a) ≤ ε ⟺ P ⊆ P_a + K_ε(C)`;
* `K_ε(C)` is closed and convex, and a cone when `ε = 0`; `P_a + K_ε(C)` is closed;
* only extreme global features need be checked: `R_C(a) ≤ ε` iff the extreme points of `P`
  lie in `P_a + K_ε(C)`, and iff `F ⊆ P_a + K_ε(C)` whenever `P = conv F`. -/
theorem directed_containment (hP : IsCompact P) (hPc : Convex ℝ P) (hPa : IsCompact Pa)
    (hPac : Convex ℝ Pa) (hPane : Pa.Nonempty) (hsub : Pa ⊆ P) (hC : IsCompact C)
    (hCc : Convex ℝ C) (hCne : C.Nonempty) (ε : ℝ) :
    IsGreatest ((fun q => sInf ((fun p => hsupp (hull0 C) (q - p)) '' Pa)) '' P)
        (RC P Pa C) ∧
      (∀ q, ∃ p ∈ Pa,
        IsLeast ((fun p => hsupp (hull0 C) (q - p)) '' Pa) (hsupp (hull0 C) (q - p))) ∧
      (RC P Pa C ≤ ε ↔ P ⊆ Pa + Keps C ε) ∧
      IsClosed (Keps C ε) ∧ Convex ℝ (Keps C ε) ∧
      (ε = 0 → ∀ u ∈ Keps C ε, ∀ t : ℝ, 0 ≤ t → t • u ∈ Keps C ε) ∧
      IsClosed (Pa + Keps C ε) ∧
      (RC P Pa C ≤ ε ↔ P.extremePoints ℝ ⊆ Pa + Keps C ε) ∧
      ∀ F : Set E, P = convexHull ℝ F → (RC P Pa C ≤ ε ↔ F ⊆ Pa + Keps C ε) := by
  have hiff := directed_containment_iff hP hPa hPac hPane hsub hC hCc hCne ε
  obtain ⟨hK1, hK2, hK3⟩ := Keps_closed_convex hC hCc hCne ε
  obtain ⟨hE1, hE2⟩ := containment_extreme hP hPc hPa hPac hC hCc hCne ε
  exact ⟨directed_containment_value hP hPa hPac hPane hsub hC hCc hCne,
    fun q => exists_inner_min hPa hPane hC hCc hCne q, hiff, hK1, hK2, hK3,
    (sum_closed_convex hPa hPac hC hCc hCne ε).1, hiff.trans hE1,
    fun F hF => hiff.trans (hE2 F hF)⟩

end Containment

/-! ## `thm:minmax-complete` -/

section MinMaxTree

open Finset

/-- A finite MIN--MAX game tree with terminals labelled in `Z` (the unfolding of a finite
MIN--MAX DAG: values and winning/blocking families depend only on the unfolding).
`node true` is a MAX node, `node false` a MIN node; a node has `n + 1 ≥ 1` children. -/
inductive GT (Z : Type*) : Type _
  | leaf : Z → GT Z
  | node : Bool → (n : ℕ) → (Fin (n + 1) → GT Z) → GT Z

variable {Z : Type*}

/-- The exact DP value `V_f(u)` under terminal payoffs `f`. -/
noncomputable def GT.val (f : Z → ℝ) : GT Z → ℝ
  | .leaf z => f z
  | .node b _ c =>
    if b then univ.sup' univ_nonempty (fun i => GT.val f (c i))
    else univ.inf' univ_nonempty (fun i => GT.val f (c i))

lemma GT.val_max (f : Z → ℝ) (n : ℕ) (c : Fin (n + 1) → GT Z) :
    GT.val f (.node true n c) = univ.sup' univ_nonempty (fun i => GT.val f (c i)) := by
  simp [GT.val]

lemma GT.val_min (f : Z → ℝ) (n : ℕ) (c : Fin (n + 1) → GT Z) :
    GT.val f (.node false n c) = univ.inf' univ_nonempty (fun i => GT.val f (c i)) := by
  simp [GT.val]

variable [DecidableEq Z]

/-- The inclusion-minimal members `min_⊆ F` of a family. -/
def minF (F : Finset (Finset Z)) : Finset (Finset Z) :=
  F.filter (fun W => ∀ W' ∈ F, W' ⊆ W → W' = W)

/-- `⋃_c F_c`. -/
def unionF {n : ℕ} (c : Fin (n + 1) → Finset (Finset Z)) : Finset (Finset Z) :=
  univ.biUnion c

/-- `{⋃_c W_c : W_c ∈ F_c}`. -/
def prodF {n : ℕ} (c : Fin (n + 1) → Finset (Finset Z)) : Finset (Finset Z) :=
  (Fintype.piFinset c).image (fun g => univ.biUnion g)

lemma minF_subset (F : Finset (Finset Z)) : minF F ⊆ F := filter_subset _ _

lemma exists_minF_subset {F : Finset (Finset Z)} {W : Finset Z} (hW : W ∈ F) :
    ∃ W' ∈ minF F, W' ⊆ W := by
  obtain ⟨W', hW', hmin⟩ := (F.filter (· ⊆ W)).exists_min_image Finset.card
    ⟨W, by simp [hW]⟩
  rw [mem_filter] at hW'
  refine ⟨W', mem_filter.mpr ⟨hW'.1, fun W'' hW'' hsub => ?_⟩, hW'.2⟩
  exact eq_of_subset_of_card_le hsub (hmin W'' (mem_filter.mpr ⟨hW'', hsub.trans hW'.2⟩))

lemma mem_unionF {n : ℕ} {c : Fin (n + 1) → Finset (Finset Z)} {W : Finset Z} :
    W ∈ unionF c ↔ ∃ i, W ∈ c i := by
  simp [unionF]

lemma mem_prodF {n : ℕ} {c : Fin (n + 1) → Finset (Finset Z)} {W : Finset Z} :
    W ∈ prodF c ↔ ∃ g : Fin (n + 1) → Finset Z, (∀ i, g i ∈ c i) ∧ univ.biUnion g = W := by
  simp [prodF, Fintype.mem_piFinset]

/-- The inclusion-minimal winning-set family (`k = true`) and blocking-set family
(`k = false`) of `app:minmax-theory`: at a terminal `{{z}}`; at a node of the own kind
(MAX for winning, MIN for blocking) the minimal members of the union of the children's
families; at a node of the other kind the minimal members of the unions of one member per
child. -/
def GT.fam (k : Bool) : GT Z → Finset (Finset Z)
  | .leaf z => {{z}}
  | .node b _ c =>
    if b = k then minF (unionF fun i => GT.fam k (c i))
    else minF (prodF fun i => GT.fam k (c i))

/-- The winning-set family `𝒲_u`. -/
abbrev GT.win (u : GT Z) : Finset (Finset Z) := GT.fam true u

/-- The blocking-set family `ℋ_u`. -/
abbrev GT.block (u : GT Z) : Finset (Finset Z) := GT.fam false u

/-- **DNF identity** `V(u) = max_{W ∈ 𝒲_u} min_{z ∈ W} f(z)`: some winning set has all its
payoffs at least `V(u)`, and every winning set has a payoff at most `V(u)`. -/
theorem win_spec (f : Z → ℝ) (u : GT Z) :
    (∃ W ∈ u.win, ∀ z ∈ W, u.val f ≤ f z) ∧ (∀ W ∈ u.win, ∃ z ∈ W, f z ≤ u.val f) := by
  induction u with
  | leaf z => simp [GT.win, GT.fam, GT.val]
  | node b n c ih =>
    cases b
    · -- MIN node: product family, value `inf'`
      have hfam : GT.win (.node false n c) = minF (prodF fun i => GT.fam true (c i)) := by
        simp [GT.win, GT.fam]
      rw [hfam, GT.val_min]
      constructor
      · choose g hg hgz using fun i => (ih i).1
        obtain ⟨W', hW', hsub⟩ := exists_minF_subset
          (mem_prodF.mpr ⟨g, hg, rfl⟩ : univ.biUnion g ∈ prodF fun i => GT.fam true (c i))
        refine ⟨W', hW', fun z hz => ?_⟩
        obtain ⟨i, -, hi⟩ := mem_biUnion.mp (hsub hz)
        exact (inf'_le _ (mem_univ i)).trans (hgz i z hi)
      · intro W hW
        obtain ⟨g, hg, rfl⟩ := mem_prodF.mp (minF_subset _ hW)
        obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => GT.val f (c i))
        obtain ⟨z, hz, hfz⟩ := (ih i).2 (g i) (hg i)
        exact ⟨z, mem_biUnion.mpr ⟨i, mem_univ i, hz⟩, by rw [hi]; exact hfz⟩
    · -- MAX node: union family, value `sup'`
      have hfam : GT.win (.node true n c) = minF (unionF fun i => GT.fam true (c i)) := by
        simp [GT.win, GT.fam]
      rw [hfam, GT.val_max]
      constructor
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => GT.val f (c i))
        obtain ⟨W, hW, hWz⟩ := (ih i).1
        obtain ⟨W', hW', hsub⟩ := exists_minF_subset
          (mem_unionF.mpr ⟨i, hW⟩ : W ∈ unionF fun i => GT.fam true (c i))
        exact ⟨W', hW', fun z hz => by rw [hi]; exact hWz z (hsub hz)⟩
      · intro W hW
        obtain ⟨i, hi⟩ := mem_unionF.mp (minF_subset _ hW)
        obtain ⟨z, hz, hfz⟩ := (ih i).2 W hi
        exact ⟨z, hz, hfz.trans (le_sup' (fun i => GT.val f (c i)) (mem_univ i))⟩

/-- **CNF identity** `V(u) = min_{H ∈ ℋ_u} max_{y ∈ H} f(y)`: some blocking set has all its
payoffs at most `V(u)`, and every blocking set has a payoff at least `V(u)`. -/
theorem block_spec (f : Z → ℝ) (u : GT Z) :
    (∃ H ∈ u.block, ∀ y ∈ H, f y ≤ u.val f) ∧ (∀ H ∈ u.block, ∃ y ∈ H, u.val f ≤ f y) := by
  induction u with
  | leaf z => simp [GT.block, GT.fam, GT.val]
  | node b n c ih =>
    cases b
    · -- MIN node: union family, value `inf'`
      have hfam : GT.block (.node false n c) = minF (unionF fun i => GT.fam false (c i)) := by
        simp [GT.block, GT.fam]
      rw [hfam, GT.val_min]
      constructor
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => GT.val f (c i))
        obtain ⟨W, hW, hWz⟩ := (ih i).1
        obtain ⟨W', hW', hsub⟩ := exists_minF_subset
          (mem_unionF.mpr ⟨i, hW⟩ : W ∈ unionF fun i => GT.fam false (c i))
        exact ⟨W', hW', fun z hz => by rw [hi]; exact hWz z (hsub hz)⟩
      · intro W hW
        obtain ⟨i, hi⟩ := mem_unionF.mp (minF_subset _ hW)
        obtain ⟨z, hz, hfz⟩ := (ih i).2 W hi
        exact ⟨z, hz, (inf'_le (fun i => GT.val f (c i)) (mem_univ i)).trans hfz⟩
    · -- MAX node: product family, value `sup'`
      have hfam : GT.block (.node true n c) = minF (prodF fun i => GT.fam false (c i)) := by
        simp [GT.block, GT.fam]
      rw [hfam, GT.val_max]
      constructor
      · choose g hg hgz using fun i => (ih i).1
        obtain ⟨W', hW', hsub⟩ := exists_minF_subset
          (mem_prodF.mpr ⟨g, hg, rfl⟩ : univ.biUnion g ∈ prodF fun i => GT.fam false (c i))
        refine ⟨W', hW', fun z hz => ?_⟩
        obtain ⟨i, -, hi⟩ := mem_biUnion.mp (hsub hz)
        exact (hgz i z hi).trans (le_sup' (fun i => GT.val f (c i)) (mem_univ i))
      · intro W hW
        obtain ⟨g, hg, rfl⟩ := mem_prodF.mp (minF_subset _ hW)
        obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => GT.val f (c i))
        obtain ⟨z, hz, hfz⟩ := (ih i).2 (g i) (hg i)
        exact ⟨z, mem_biUnion.mpr ⟨i, mem_univ i, hz⟩, by rw [hi]; exact hfz⟩

lemma win_nonempty (u : GT Z) {W : Finset Z} (hW : W ∈ u.win) : W.Nonempty := by
  obtain ⟨z, hz, -⟩ := (win_spec (fun _ => (0 : ℝ)) u).2 W hW
  exact ⟨z, hz⟩

lemma block_nonempty (u : GT Z) {H : Finset Z} (hH : H ∈ u.block) : H.Nonempty := by
  obtain ⟨z, hz, -⟩ := (block_spec (fun _ => (0 : ℝ)) u).2 H hH
  exact ⟨z, hz⟩

/-- **Theorem `thm:minmax-complete`(a): winning--blocking decomposition and exact label
cancellation.**  For nodes `b`, `a` and every payoff vector `f` (in the manuscript
`f(z) = φ_zᵀθ`),
`V_f(b) - V_f(a) = max_{W ∈ 𝒲_b} max_{H ∈ ℋ_a} min_{z ∈ W, y ∈ H} (f z - f y)`
(`eq:minmax-wb`), and every intersecting pair has inner minimum at most `0`. -/
theorem minmax_wb (f : Z → ℝ) (b a : GT Z) :
    IsGreatest {v | ∃ W ∈ b.win, ∃ H ∈ a.block,
        IsLeast {x | ∃ z ∈ W, ∃ y ∈ H, x = f z - f y} v} (b.val f - a.val f) ∧
      ∀ W H : Finset Z, (W ∩ H).Nonempty → ∀ v,
        IsLeast {x | ∃ z ∈ W, ∃ y ∈ H, x = f z - f y} v → v ≤ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨W, hW, hWz⟩ := (win_spec f b).1
    obtain ⟨z0, hz0, hfz0⟩ := (win_spec f b).2 W hW
    obtain ⟨H, hH, hHy⟩ := (block_spec f a).1
    obtain ⟨y0, hy0, hfy0⟩ := (block_spec f a).2 H hH
    refine ⟨W, hW, H, hH, ⟨z0, hz0, y0, hy0, ?_⟩, ?_⟩
    · have := hWz z0 hz0
      have := hHy y0 hy0
      linarith
    · rintro _ ⟨z, hz, y, hy, rfl⟩
      have := hWz z hz
      have := hHy y hy
      linarith
  · rintro v ⟨W, hW, H, hH, hv⟩
    obtain ⟨z, hz, hfz⟩ := (win_spec f b).2 W hW
    obtain ⟨y, hy, hfy⟩ := (block_spec f a).2 H hH
    have := hv.2 ⟨z, hz, y, hy, rfl⟩
    linarith
  · rintro W H ⟨z, hz⟩ v hv
    rw [mem_inter] at hz
    have := hv.2 ⟨z, hz.1, z, hz.2, rfl⟩
    linarith

/-- The inner minimum `min_{z ∈ W, y ∈ H} (f z - f y)`. -/
noncomputable def pairMin (f : Z → ℝ) (W H : Finset Z) (hW : W.Nonempty) (hH : H.Nonempty) : ℝ :=
  (W ×ˢ H).inf' (hW.product hH) (fun x => f x.1 - f x.2)

lemma pairMin_isLeast (f : Z → ℝ) (W H : Finset Z) (hW : W.Nonempty) (hH : H.Nonempty) :
    IsLeast {x | ∃ z ∈ W, ∃ y ∈ H, x = f z - f y} (pairMin f W H hW hH) := by
  constructor
  · obtain ⟨x, hx, hxe⟩ := exists_mem_eq_inf' (hW.product hH) (fun x : Z × Z => f x.1 - f x.2)
    rw [mem_product] at hx
    exact ⟨x.1, hx.1, x.2, hx.2, hxe⟩
  · rintro _ ⟨z, hz, y, hy, rfl⟩
    exact inf'_le (fun x : Z × Z => f x.1 - f x.2) (show (z, y) ∈ W ×ˢ H from mem_product.mpr ⟨hz, hy⟩)

lemma pairMin_le (f : Z → ℝ) {W H : Finset Z} (hW : W.Nonempty) (hH : H.Nonempty) {z y : Z}
    (hz : z ∈ W) (hy : y ∈ H) : pairMin f W H hW hH ≤ f z - f y :=
  (pairMin_isLeast f W H hW hH).2 ⟨z, hz, y, hy, rfl⟩

lemma le_pairMin (f : Z → ℝ) {W H : Finset Z} (hW : W.Nonempty) (hH : H.Nonempty) {c : ℝ}
    (h : ∀ z ∈ W, ∀ y ∈ H, c ≤ f z - f y) : c ≤ pairMin f W H hW hH := by
  obtain ⟨z, hz, y, hy, he⟩ := (pairMin_isLeast f W H hW hH).1
  rw [he]
  exact h z hz y hy

end MinMaxTree

/-! ### Opposing-mixture duality, abstract form -/

section OppAbstract

open Finset
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The opposing-mixture dual objective
`∑ p_i b_i - ∑ q_k b'_k + β ‖∑ p_i c_i - ∑ q_k c'_k‖`. -/
noncomputable def oppObj (bz : ι → ℝ) (bY : κ → ℝ) (cz : ι → F) (cy : κ → F) (β : ℝ)
    (p : ι → ℝ) (q : κ → ℝ) : ℝ :=
  (∑ i, p i * bz i - ∑ k, q k * bY k) + β * ‖∑ i, p i • cz i - ∑ k, q k • cy k‖

lemma avg_ge {p : ι → ℝ} (hp : p ∈ simplex ι) {x : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ x i) :
    c ≤ ∑ i, p i * x i := by
  have : ∑ i, p i * c ≤ ∑ i, p i * x i :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i))
  rwa [← sum_mul, hp.2, one_mul] at this

lemma avg_le {p : ι → ℝ} (hp : p ∈ simplex ι) {x : ι → ℝ} {c : ℝ} (h : ∀ i, x i ≤ c) :
    ∑ i, p i * x i ≤ c := by
  have : ∑ i, p i * x i ≤ ∑ i, p i * c :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i))
  rwa [← sum_mul, hp.2, one_mul] at this

lemma avg_eq {p : ι → ℝ} (hp : p ∈ simplex ι) {x : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ x i)
    (he : ∑ i, p i * x i = c) : ∀ i, 0 < p i → x i = c := by
  intro i hi
  have hzero : ∑ i, p i * (x i - c) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [he, ← sum_mul, hp.2, one_mul, sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp.1 i) (sub_nonneg.mpr (h i)))).mp hzero i (mem_univ i)
  rcases mul_eq_zero.mp h0 with h' | h'
  · exact absurd h' hi.ne'
  · linarith

lemma avg_eq' {p : ι → ℝ} (hp : p ∈ simplex ι) {x : ι → ℝ} {c : ℝ} (h : ∀ i, x i ≤ c)
    (he : ∑ i, p i * x i = c) : ∀ i, 0 < p i → x i = c := by
  intro i hi
  have := avg_eq hp (x := fun i => -x i) (c := -c) (fun i => neg_le_neg (h i))
    (by simp only [mul_neg, sum_neg_distrib, he]) i hi
  linarith

lemma two_avg {p : ι → ℝ} (hp : p ∈ simplex ι) {q : κ → ℝ} (hq : q ∈ simplex κ)
    {x : ι → ℝ} {y : κ → ℝ} {D : ℝ} (h : ∀ i k, D ≤ x i - y k) :
    D ≤ ∑ i, p i * x i - ∑ k, q k * y k := by
  have h1 : ∀ k, y k ≤ ∑ i, p i * x i - D := fun k => by
    have := avg_ge hp (x := x) (c := D + y k) (fun i => by have := h i k; linarith)
    linarith
  have := avg_le hq h1
  linarith

/-- Weak duality for opposing mixtures. -/
lemma opp_mixed_le (bz : ι → ℝ) (bY : κ → ℝ) (cz : ι → F) (cy : κ → F) {β : ℝ} {u : F}
    (hu : ‖u‖ ≤ β) (p : ι → ℝ) (q : κ → ℝ) :
    ∑ i, p i * (bz i + ⟪cz i, u⟫) - ∑ k, q k * (bY k + ⟪cy k, u⟫) ≤
      oppObj bz bY cz cy β p q := by
  rw [sum_mul_payoff, sum_mul_payoff, oppObj]
  have h1 : ⟪∑ i, p i • cz i - ∑ k, q k • cy k, u⟫ ≤
      ‖∑ i, p i • cz i - ∑ k, q k • cy k‖ * ‖u‖ := real_inner_le_norm _ _
  have h2 : ‖∑ i, p i • cz i - ∑ k, q k • cy k‖ * ‖u‖ ≤
      β * ‖∑ i, p i • cz i - ∑ k, q k • cy k‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  rw [inner_sub_left] at h1
  linarith

/-- A saddle pair is optimal among all opposing mixtures. -/
lemma opp_min (bz : ι → ℝ) (bY : κ → ℝ) (cz : ι → F) (cy : κ → F) {β D : ℝ} {u : F}
    (hu : ‖u‖ ≤ β) (hall : ∀ i k, D ≤ (bz i + ⟪cz i, u⟫) - (bY k + ⟪cy k, u⟫))
    {p : ι → ℝ} (hp : p ∈ simplex ι) {q : κ → ℝ} (hq : q ∈ simplex κ) :
    D ≤ oppObj bz bY cz cy β p q :=
  (two_avg hp hq hall).trans (opp_mixed_le bz bY cz cy hu p q)

variable [FiniteDimensional ℝ F]

/-- **Strong duality for opposing mixtures**: a pair of mixtures and a point of the ball at
which every pair payoff is at least the dual objective. -/
theorem opp_strong [Nonempty ι] [Nonempty κ] (bz : ι → ℝ) (bY : κ → ℝ) (cz : ι → F)
    (cy : κ → F) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ p ∈ simplex ι, ∃ q ∈ simplex κ, ∃ u : F, ‖u‖ ≤ β ∧
      ∀ i k, oppObj bz bY cz cy β p q ≤ (bz i + ⟪cz i, u⟫) - (bY k + ⟪cy k, u⟫) := by
  obtain ⟨π, hπ, u, hu, -, hall⟩ := strong_duality
    (fun x : ι × κ => bz x.1 - bY x.2) (fun x : ι × κ => cz x.1 - cy x.2) hβ
  refine ⟨fun i => ∑ k, π (i, k), ⟨fun i => sum_nonneg (fun k _ => hπ.1 _), ?_⟩,
    fun k => ∑ i, π (i, k), ⟨fun k => sum_nonneg (fun i _ => hπ.1 _), ?_⟩, u, hu, ?_⟩
  · rw [← hπ.2, Fintype.sum_prod_type]
  · rw [← hπ.2, Fintype.sum_prod_type_right]
  · have hobj : dualObj (fun x : ι × κ => bz x.1 - bY x.2) (fun x : ι × κ => cz x.1 - cy x.2)
        β π = oppObj bz bY cz cy β (fun i => ∑ k, π (i, k)) (fun k => ∑ i, π (i, k)) := by
      unfold dualObj oppObj
      have e1 : ∑ x : ι × κ, π x * (bz x.1 - bY x.2) =
          ∑ i, (∑ k, π (i, k)) * bz i - ∑ k, (∑ i, π (i, k)) * bY k := by
        simp only [mul_sub, sum_sub_distrib, sum_mul]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      have e2 : ∑ x : ι × κ, π x • (cz x.1 - cy x.2) =
          ∑ i, (∑ k, π (i, k)) • cz i - ∑ k, (∑ i, π (i, k)) • cy k := by
        simp only [smul_sub, sum_sub_distrib, sum_smul]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      rw [e1, e2]
    intro i k
    have := hall (i, k)
    rw [hobj] at this
    simp only [inner_sub_left] at this
    linarith

/-- **`r + 2` sparsity of opposing witnesses.**  If all uncertainty-space vectors lie in a
subspace `W`, a saddle pair can be replaced by one with the same objective and total support
at most `dim W + 2`. -/
theorem opp_sparse [DecidableEq ι] [DecidableEq κ] (bz : ι → ℝ) (bY : κ → ℝ) (cz : ι → F)
    (cy : κ → F) {β : ℝ} (W : Submodule ℝ F) (hWz : ∀ i, cz i ∈ W) (hWy : ∀ k, cy k ∈ W)
    {p : ι → ℝ} (hp : p ∈ simplex ι) {q : κ → ℝ} (hq : q ∈ simplex κ) {u : F} (hu : ‖u‖ ≤ β)
    (hall : ∀ i k, oppObj bz bY cz cy β p q ≤ (bz i + ⟪cz i, u⟫) - (bY k + ⟪cy k, u⟫)) :
    ∃ p' ∈ simplex ι, ∃ q' ∈ simplex κ,
      oppObj bz bY cz cy β p' q' = oppObj bz bY cz cy β p q ∧
      (univ.filter (fun i => p' i ≠ 0)).card + (univ.filter (fun k => q' k ≠ 0)).card ≤
        Module.finrank ℝ W + 2 := by
  classical
  set D := oppObj bz bY cz cy β p q with hD
  set f : ι → ℝ := fun i => bz i + ⟪cz i, u⟫ with hf
  set g : κ → ℝ := fun k => bY k + ⟪cy k, u⟫ with hg
  set A := ∑ i, p i * f i with hA
  set B := ∑ k, q k * g k with hB
  have hAB : A - B ≤ D := opp_mixed_le bz bY cz cy hu p q
  have hg_le : ∀ k, g k ≤ A - D := fun k => by
    have := avg_ge hp (x := f) (c := D + g k) (fun i => by have := hall i k; linarith)
    linarith
  have hBeq : B = A - D := le_antisymm (avg_le hq hg_le) (by linarith)
  have hg_eq : ∀ k, 0 < q k → g k = B := fun k hk => by
    rw [hBeq]; exact avg_eq' hq hg_le hBeq k hk
  have hf_ge : ∀ i, A ≤ f i := fun i => by
    have := avg_le hq (x := g) (c := f i - D) (fun k => by have := hall i k; linarith)
    linarith
  have hf_eq : ∀ i, 0 < p i → f i = A := fun i hi => avg_eq hp hf_ge rfl i hi
  -- the uncertainty-space contrast
  set w : F := ∑ i, p i • cz i - ∑ k, q k • cy k with hw
  -- points of `W × ℝ`
  let a : ι ⊕ κ → W × ℝ :=
    Sum.elim (fun i => (⟨cz i, hWz i⟩, 1)) (fun k => (⟨-cy k, W.neg_mem (hWy k)⟩, 0))
  let wgt : ι ⊕ κ → ℝ := Sum.elim (fun i => p i / 2) (fun k => q k / 2)
  let Act : Set (ι ⊕ κ) := {s | 0 < wgt s}
  have hwgt0 : ∀ s, 0 ≤ wgt s := by
    rintro (i | k)
    · exact div_nonneg (hp.1 i) (by norm_num)
    · exact div_nonneg (hq.1 k) (by norm_num)
  have hwgt1 : ∑ s, wgt s = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [wgt, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_div, ← sum_div, hp.2, hq.2]
    norm_num
  set x : W × ℝ := ∑ s, wgt s • a s with hx
  have hmem : x ∈ convexHull ℝ (a '' Act) := by
    have h1 : ∑ s ∈ univ.filter (fun s => 0 < wgt s), wgt s • a s = x := by
      rw [hx]
      refine sum_filter_of_ne (fun s _ hne => ?_)
      have : wgt s ≠ 0 := fun h => hne (by rw [h, zero_smul])
      exact lt_of_le_of_ne (hwgt0 s) (Ne.symm this)
    have h2 : ∑ s ∈ univ.filter (fun s => 0 < wgt s), wgt s = 1 := by
      rw [← hwgt1]
      exact sum_filter_of_ne (fun s _ hne => lt_of_le_of_ne (hwgt0 s) (Ne.symm hne))
    rw [← h1]
    refine (convex_convexHull ℝ (a '' Act)).sum_mem (fun s _ => hwgt0 s) h2 (fun s hs => ?_)
    exact subset_convexHull ℝ _ ⟨s, (mem_filter.mp hs).2, rfl⟩
  obtain ⟨κ', _, z, wt, hrange, haff, hpos, hone, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hch : ∀ k', ∃ s, 0 < wgt s ∧ a s = z k' := fun k' => hrange ⟨k', rfl⟩
  choose j hjA hjz using hch
  let r : ι ⊕ κ → ℝ := fun s => ∑ k', if j k' = s then wt k' else 0
  have hr0 : ∀ s, 0 ≤ r s := fun s =>
    sum_nonneg (fun k' _ => by split_ifs <;> [exact (hpos k').le; exact le_rfl])
  have hract : ∀ s, r s ≠ 0 → 0 < wgt s := by
    intro s hs
    by_contra hn
    apply hs
    refine sum_eq_zero (fun k' _ => ?_)
    have hne : j k' ≠ s := by
      rintro rfl
      exact hn (hjA k')
    simp [hne]
  have hr1 : ∑ s, r s = 1 := by
    have := sum_push_smul j wt (fun _ : ι ⊕ κ => (1 : ℝ))
    simpa [smul_eq_mul, hone] using this
  have hra : ∑ s, r s • a s = x := by
    rw [sum_push_smul j wt a, ← hcomb]
    exact sum_congr rfl (fun k' _ => by rw [hjz k'])
  -- components of the two representations of `x`
  have hx1 : ((x.1 : W) : F) = (1 / 2 : ℝ) • w := by
    rw [hx, Fintype.sum_sum_type]
    simp only [wgt, a, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, hw, smul_neg, sum_neg_distrib]
    rw [smul_sub, smul_sum, smul_sum]
    simp only [smul_smul]
    rw [sub_eq_add_neg]
    congr 1
    · exact sum_congr rfl (fun i _ => by rw [div_eq_mul_inv, mul_comm]; norm_num)
    · congr 1
      exact sum_congr rfl (fun k _ => by rw [div_eq_mul_inv, mul_comm]; norm_num)
  have hx2 : x.2 = 1 / 2 := by
    rw [hx, Fintype.sum_sum_type]
    simp only [wgt, a, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero, sum_const_zero, add_zero]
    rw [← sum_div, hp.2]
  have hr_fst : ∑ i, r (Sum.inl i) • cz i - ∑ k, r (Sum.inr k) • cy k = (1 / 2 : ℝ) • w := by
    rw [← hx1, ← hra, Fintype.sum_sum_type]
    simp only [a, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, smul_neg, sum_neg_distrib]
    rw [sub_eq_add_neg]
  have hr_snd : ∑ i, r (Sum.inl i) = 1 / 2 := by
    rw [← hx2, ← hra, Fintype.sum_sum_type]
    simp only [a, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero, sum_const_zero, add_zero]
  have hr_snd' : ∑ k, r (Sum.inr k) = 1 / 2 := by
    rw [Fintype.sum_sum_type, hr_snd] at hr1
    linarith
  -- the new pair
  refine ⟨fun i => 2 * r (Sum.inl i), ⟨fun i => mul_nonneg (by norm_num) (hr0 _), ?_⟩,
    fun k => 2 * r (Sum.inr k), ⟨fun k => mul_nonneg (by norm_num) (hr0 _), ?_⟩, ?_, ?_⟩
  · rw [← mul_sum, hr_snd]; norm_num
  · rw [← mul_sum, hr_snd']; norm_num
  · -- same objective
    have hvec : ∑ i, (2 * r (Sum.inl i)) • cz i - ∑ k, (2 * r (Sum.inr k)) • cy k = w := by
      have : ∑ i, (2 * r (Sum.inl i)) • cz i - ∑ k, (2 * r (Sum.inr k)) • cy k =
          (2 : ℝ) • (∑ i, r (Sum.inl i) • cz i - ∑ k, r (Sum.inr k) • cy k) := by
        rw [smul_sub, smul_sum, smul_sum]
        simp only [smul_smul]
      rw [this, hr_fst, smul_smul]
      norm_num
    have hlin_z : ∑ i, (2 * r (Sum.inl i)) * bz i =
        A - 2 * ⟪∑ i, r (Sum.inl i) • cz i, u⟫ := by
      have h1 : ∀ i, (2 * r (Sum.inl i)) * bz i =
          2 * (r (Sum.inl i) * A) - 2 * (r (Sum.inl i) * ⟪cz i, u⟫) := by
        intro i
        by_cases h0 : r (Sum.inl i) = 0
        · simp [h0]
        · have hpi : 0 < p i := by
            have := hract _ h0
            simp only [wgt, Sum.elim_inl] at this
            linarith
          have := hf_eq i hpi
          simp only [hf] at this
          have hb : bz i = A - ⟪cz i, u⟫ := by linarith
          rw [hb]; ring
      simp only [h1, sum_sub_distrib]
      rw [← mul_sum, ← mul_sum, ← sum_mul, hr_snd, sum_inner]
      simp only [real_inner_smul_left]
      ring
    have hlin_y : ∑ k, (2 * r (Sum.inr k)) * bY k =
        B - 2 * ⟪∑ k, r (Sum.inr k) • cy k, u⟫ := by
      have h1 : ∀ k, (2 * r (Sum.inr k)) * bY k =
          2 * (r (Sum.inr k) * B) - 2 * (r (Sum.inr k) * ⟪cy k, u⟫) := by
        intro k
        by_cases h0 : r (Sum.inr k) = 0
        · simp [h0]
        · have hqk : 0 < q k := by
            have := hract _ h0
            simp only [wgt, Sum.elim_inr] at this
            linarith
          have := hg_eq k hqk
          simp only [hg] at this
          have hb : bY k = B - ⟪cy k, u⟫ := by linarith
          rw [hb]; ring
      simp only [h1, sum_sub_distrib]
      rw [← mul_sum, ← mul_sum, ← sum_mul, hr_snd', sum_inner]
      simp only [real_inner_smul_left]
      ring
    have horig : ∑ i, p i * bz i - ∑ k, q k * bY k = A - B - ⟪w, u⟫ := by
      rw [hA, hB]
      simp only [hf, hg]
      rw [sum_mul_payoff, sum_mul_payoff, hw, inner_sub_left]
      ring
    have hnew : ∑ i, (2 * r (Sum.inl i)) * bz i - ∑ k, (2 * r (Sum.inr k)) * bY k =
        A - B - ⟪w, u⟫ := by
      rw [hlin_z, hlin_y]
      have : ⟪w, u⟫ = 2 * ⟪∑ i, r (Sum.inl i) • cz i - ∑ k, r (Sum.inr k) • cy k, u⟫ := by
        rw [hr_fst, real_inner_smul_left]; ring
      rw [this, inner_sub_left]
      ring
    rw [hD]
    unfold oppObj
    rw [hvec, hnew, horig]
  · -- support count
    have hsub : (univ.filter (fun i => 2 * r (Sum.inl i) ≠ 0)).disjSum
        (univ.filter (fun k => 2 * r (Sum.inr k) ≠ 0)) ⊆ univ.image j := by
      intro s hs
      have hrs : r s ≠ 0 := by
        rcases mem_disjSum.mp hs with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
        · exact fun h => (mem_filter.mp hi).2 (by rw [h, mul_zero])
        · exact fun h => (mem_filter.mp hk).2 (by rw [h, mul_zero])
      by_contra hni
      apply hrs
      refine sum_eq_zero (fun k' _ => ?_)
      have hne : j k' ≠ s := by
        rintro rfl
        exact hni (mem_image_of_mem j (mem_univ k'))
      simp [hne]
    have hcard : Fintype.card κ' ≤ Module.finrank ℝ W + 2 := by
      have h1 := haff.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (W × ℝ) :=
        Submodule.finrank_le _
      rw [Module.finrank_prod, Module.finrank_self] at h2
      omega
    calc (univ.filter (fun i => 2 * r (Sum.inl i) ≠ 0)).card +
          (univ.filter (fun k => 2 * r (Sum.inr k) ≠ 0)).card
        = ((univ.filter (fun i => 2 * r (Sum.inl i) ≠ 0)).disjSum
            (univ.filter (fun k => 2 * r (Sum.inr k) ≠ 0))).card := (card_disjSum _ _).symm
      _ ≤ (univ.image j).card := card_le_card hsub
      _ ≤ (univ : Finset κ').card := card_image_le
      _ = Fintype.card κ' := card_univ
      _ ≤ Module.finrank ℝ W + 2 := hcard

end OppAbstract

/-! ### Opposing-mixture duality over the ellipsoid, the regret value, and the relaxation -/

section MinMaxEllipsoid

open Finset
open scoped RealInnerProductSpace

variable {Z : Type*} [DecidableEq Z]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The linear payoffs `f_θ(z) = ⟨φ_z, θ⟩`. -/
def lin (φ : Z → E) (θ : E) : Z → ℝ := fun z => ⟪φ z, θ⟫

/-- The opposing contrast `g_{p,q} = ∑_{z ∈ W} p_z φ_z - ∑_{y ∈ H} q_y φ_y`. -/
def oppG (φ : Z → E) (W H : Finset Z) (p : W → ℝ) (q : H → ℝ) : E :=
  ∑ z, p z • φ z - ∑ y, q y • φ y

/-- The opposing-mixture dual objective `g_{p,q}ᵀ m + β ‖Lᵀ g_{p,q}‖₂` of
`eq:opposing-conic-dual`. -/
noncomputable def oppObjE (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E) (β : ℝ) (W H : Finset Z)
    (p : W → ℝ) (q : H → ℝ) : ℝ :=
  ⟪oppG φ W H p q, m⟫ + β * ‖LinearMap.adjoint L (oppG φ W H p q)‖

lemma oppObjE_eq (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E) (β : ℝ) (W H : Finset Z)
    (p : W → ℝ) (q : H → ℝ) :
    oppObjE φ m L β W H p q =
      oppObj (fun z : W => ⟪φ z, m⟫) (fun y : H => ⟪φ y, m⟫)
        (fun z : W => LinearMap.adjoint L (φ z)) (fun y : H => LinearMap.adjoint L (φ y))
        β p q := by
  unfold oppObjE oppObj oppG
  simp only [inner_sub_left, sum_inner, real_inner_smul_left, map_sub, map_sum, map_smul]

lemma lin_ell (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E) (z : Z) (u : F) :
    lin φ (m + L u) z = ⟪φ z, m⟫ + ⟪LinearMap.adjoint L (φ z), u⟫ := by
  simp [lin, inner_add_right, LinearMap.adjoint_inner_left]

lemma isCompact_ellipsoid (m : E) (L : F →ₗ[ℝ] E) (β : ℝ) : IsCompact (ellipsoid m L β) :=
  (isCompact_closedBall 0 β).image
    (continuous_const.add L.continuous_of_finiteDimensional)

lemma ellipsoid_nonempty (m : E) (L : F →ₗ[ℝ] E) {β : ℝ} (hβ : 0 ≤ β) :
    (ellipsoid m L β).Nonempty :=
  ⟨m + L 0, ⟨0, by simpa using hβ, rfl⟩⟩

/-- **Theorem `thm:minmax-complete`(b), duality and sparsity.**  For nonempty terminal sets
`W`, `H` (in particular every disjoint winning--blocking pair) and the ellipsoid
`C = {m + L u : ‖u‖ ≤ β}`,
`D_C(W, H) = max_{θ ∈ C} min_{z ∈ W, y ∈ H} (φ_z - φ_y)ᵀθ
  = min_{p ∈ Δ(W), q ∈ Δ(H)} [g_{p,q}ᵀ m + β ‖Lᵀ g_{p,q}‖]` (`eq:opposing-conic-dual`), both
optima attained, and an optimal opposing witness pair exists with
`|supp p| + |supp q| ≤ rank(L) + 2`. -/
theorem minmax_opposing_duality {W H : Finset Z} (hW : W.Nonempty) (hH : H.Nonempty)
    {β : ℝ} (hβ : 0 ≤ β) (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E) :
    ∃ D : ℝ,
      IsGreatest ((fun θ => pairMin (lin φ θ) W H hW hH) '' ellipsoid m L β) D ∧
      IsLeast {v | ∃ p ∈ simplex W, ∃ q ∈ simplex H, v = oppObjE φ m L β W H p q} D ∧
      ∃ p ∈ simplex W, ∃ q ∈ simplex H, oppObjE φ m L β W H p q = D ∧
        (univ.filter (fun z => p z ≠ 0)).card + (univ.filter (fun y => q y ≠ 0)).card ≤
          Module.finrank ℝ (LinearMap.range L) + 2 := by
  have : Nonempty W := hW.to_subtype
  have : Nonempty H := hH.to_subtype
  obtain ⟨p, hp, q, hq, u, hu, hall⟩ := opp_strong (fun z : W => ⟪φ z, m⟫)
    (fun y : H => ⟪φ y, m⟫) (fun z : W => LinearMap.adjoint L (φ z))
    (fun y : H => LinearMap.adjoint L (φ y)) hβ
  have hupper : ∀ u' : F, ‖u'‖ ≤ β →
      pairMin (lin φ (m + L u')) W H hW hH ≤ oppObjE φ m L β W H p q := by
    intro u' hu'
    rw [oppObjE_eq]
    refine (two_avg hp hq (fun (i : W) (k : H) => ?_)).trans
      (opp_mixed_le _ _ _ _ hu' p q)
    have := pairMin_le (lin φ (m + L u')) hW hH i.2 k.2
    rwa [lin_ell, lin_ell] at this
  refine ⟨oppObjE φ m L β W H p q, ⟨⟨m + L u, ⟨u, by simpa using hu, rfl⟩, ?_⟩, ?_⟩,
    ⟨⟨p, hp, q, hq, rfl⟩, ?_⟩, ?_⟩
  · refine le_antisymm (hupper u hu) (le_pairMin _ hW hH (fun z hz y hy => ?_))
    rw [lin_ell, lin_ell, oppObjE_eq]
    exact hall ⟨z, hz⟩ ⟨y, hy⟩
  · rintro _ ⟨θ, ⟨u', hu', rfl⟩, rfl⟩
    exact hupper u' (by simpa using hu')
  · rintro _ ⟨p', hp', q', hq', rfl⟩
    rw [oppObjE_eq, oppObjE_eq]
    exact opp_min _ _ _ _ hu hall hp' hq'
  · obtain ⟨p', hp', q', hq', hobj, hcard⟩ := opp_sparse (fun z : W => ⟪φ z, m⟫)
      (fun y : H => ⟪φ y, m⟫) (fun z : W => LinearMap.adjoint L (φ z))
      (fun y : H => LinearMap.adjoint L (φ y)) (LinearMap.range (LinearMap.adjoint L))
      (fun z => LinearMap.mem_range_self _ _) (fun y => LinearMap.mem_range_self _ _)
      hp hq hu hall
    refine ⟨p', hp', q', hq', ?_, by rwa [finrank_range_adjoint] at hcard⟩
    rw [oppObjE_eq, oppObjE_eq]
    exact hobj

lemma continuous_val (φ : Z → E) (u : GT Z) : Continuous fun θ => u.val (lin φ θ) := by
  induction u with
  | leaf z =>
    simp only [GT.val, lin]
    fun_prop
  | node b n c ih =>
    cases b
    · simp only [GT.val_min]
      exact Continuous.finset_inf'_apply _ (fun i _ => ih i)
    · simp only [GT.val_max]
      exact Continuous.finset_sup'_apply _ (fun i _ => ih i)

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The value of the MAX root over the root actions, `V_f(r) = max_b V_f(b)`. -/
noncomputable def rootVal (act : A → GT Z) (f : Z → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun b => (act b).val f)

/-- The root regret `r_f(a) = V_f(r) - V_f(a)`. -/
noncomputable def rootReg (act : A → GT Z) (f : Z → ℝ) (a : A) : ℝ :=
  rootVal act f - (act a).val f

lemma rootReg_nonneg (act : A → GT Z) (f : Z → ℝ) (a : A) : 0 ≤ rootReg act f a :=
  sub_nonneg.mpr (le_sup' (fun b => (act b).val f) (mem_univ a))

lemma continuous_rootReg (φ : Z → E) (act : A → GT Z) (a : A) :
    Continuous fun θ => rootReg act (lin φ θ) a := by
  unfold rootReg rootVal
  exact (Continuous.finset_sup'_apply _ (fun b _ => continuous_val φ (act b))).sub
    (continuous_val φ (act a))

/-- **Theorem `thm:minmax-complete`(b), the regret value.**
`R_C(a) = max_{θ ∈ C} (V_θ(r) - V_θ(a))` is attained and equals
`[max_{b ≠ a} max_{W ∈ 𝒲_b, H ∈ ℋ_a, W ∩ H = ∅} D_C(W, H)]_+`: it is the greatest element of
`{0}` together with the values `D_C(W, H)` of the disjoint winning--blocking pairs of the
rivals. -/
theorem minmax_regret_value {β : ℝ} (hβ : 0 ≤ β) (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E)
    (act : A → GT Z) (a : A) :
    ∃ R : ℝ,
      IsGreatest ((fun θ => rootReg act (lin φ θ) a) '' ellipsoid m L β) R ∧
      IsGreatest (insert 0 {D | ∃ b, b ≠ a ∧ ∃ W ∈ (act b).win, ∃ H ∈ (act a).block,
        ∃ (hW : W.Nonempty) (hH : H.Nonempty), Disjoint W H ∧
          IsGreatest ((fun θ => pairMin (lin φ θ) W H hW hH) '' ellipsoid m L β) D}) R := by
  obtain ⟨θs, hθs, hmax⟩ := (isCompact_ellipsoid m L β).exists_isMaxOn
    (ellipsoid_nonempty m L hβ) (continuous_rootReg φ act a).continuousOn
  have hR : IsGreatest ((fun θ => rootReg act (lin φ θ) a) '' ellipsoid m L β)
      (rootReg act (lin φ θs) a) :=
    ⟨⟨θs, hθs, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ⟩
  refine ⟨_, hR, ?_, ?_⟩
  · rcases (rootReg_nonneg act (lin φ θs) a).eq_or_lt with h0 | hpos
    · rw [← h0]; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ?_
      obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty (fun b => (act b).val (lin φ θs))
      have hreg : rootReg act (lin φ θs) a = (act b).val (lin φ θs) - (act a).val (lin φ θs) := by
        unfold rootReg rootVal
        rw [hb]
      have hba : b ≠ a := by
        rintro rfl
        rw [hreg, sub_self] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨⟨W, hW, H, hH, hleast⟩, -⟩ := (minmax_wb (lin φ θs) (act b) (act a)).1
      have hWne := win_nonempty _ hW
      have hHne := block_nonempty _ hH
      have hpm : pairMin (lin φ θs) W H hWne hHne = rootReg act (lin φ θs) a := by
        rw [hreg]
        exact (pairMin_isLeast _ W H hWne hHne).unique hleast
      have hdisj : Disjoint W H := by
        rw [disjoint_iff_inter_eq_empty]
        by_contra hne
        have := (minmax_wb (lin φ θs) (act b) (act a)).2 W H
          (nonempty_iff_ne_empty.mpr hne) _ hleast
        rw [← hreg] at this
        exact absurd hpos (not_lt.mpr this)
      obtain ⟨D, hD, -⟩ := minmax_opposing_duality hWne hHne hβ φ m L
      have h1 : rootReg act (lin φ θs) a ≤ D := by
        rw [← hpm]; exact hD.2 ⟨θs, hθs, rfl⟩
      have h2 : D ≤ rootReg act (lin φ θs) a := by
        obtain ⟨θ, hθ, rfl⟩ := hD.1
        refine le_trans ?_ (hmax hθ)
        obtain ⟨z, hz, hfz⟩ := (win_spec (lin φ θ) (act b)).2 W hW
        obtain ⟨y, hy, hfy⟩ := (block_spec (lin φ θ) (act a)).2 H hH
        have h3 := pairMin_le (lin φ θ) hWne hHne hz hy
        have h4 : (act b).val (lin φ θ) ≤ rootVal act (lin φ θ) :=
          le_sup' (fun b => (act b).val (lin φ θ)) (mem_univ b)
        simp only [rootReg]
        linarith
      rw [le_antisymm h1 h2]
      exact ⟨b, hba, W, hW, H, hH, hWne, hHne, hdisj, hD⟩
  · rintro D (rfl | ⟨b, -, W, hW, H, hH, hWne, hHne, -, hD⟩)
    · exact rootReg_nonneg act (lin φ θs) a
    · obtain ⟨θ, hθ, rfl⟩ := hD.1
      refine le_trans ?_ (hmax hθ)
      obtain ⟨z, hz, hfz⟩ := (win_spec (lin φ θ) (act b)).2 W hW
      obtain ⟨y, hy, hfy⟩ := (block_spec (lin φ θ) (act a)).2 H hH
      have h3 := pairMin_le (lin φ θ) hWne hHne hz hy
      have h4 : (act b).val (lin φ θ) ≤ rootVal act (lin φ θ) :=
        le_sup' (fun b => (act b).val (lin φ θ)) (mem_univ b)
      simp only [rootReg]
      linarith

/-- The leaf sets of pure strategies: of the MAX player for `k = true` (one child at each MAX
node, all children at MIN nodes), of the MIN player for `k = false`.  These are the winning
(blocking) families without inclusion-minimisation. -/
def GT.strat (k : Bool) : GT Z → Finset (Finset Z)
  | .leaf z => {{z}}
  | .node b _ c =>
    if b = k then unionF fun i => GT.strat k (c i) else prodF fun i => GT.strat k (c i)

/-- Every pure MAX strategy lower-bounds the value: its leaf set has a payoff at most
`V(u)`. -/
theorem strat_max_spec (f : Z → ℝ) (u : GT Z) :
    ∀ W ∈ u.strat true, ∃ z ∈ W, f z ≤ u.val f := by
  induction u with
  | leaf z => simp [GT.strat, GT.val]
  | node b n c ih =>
    cases b
    · have hfam : GT.strat true (.node false n c) = prodF fun i => GT.strat true (c i) := by
        simp [GT.strat]
      rw [hfam, GT.val_min]
      intro W hW
      obtain ⟨g, hg, rfl⟩ := mem_prodF.mp hW
      obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => GT.val f (c i))
      obtain ⟨z, hz, hfz⟩ := ih i (g i) (hg i)
      exact ⟨z, mem_biUnion.mpr ⟨i, mem_univ i, hz⟩, by rw [hi]; exact hfz⟩
    · have hfam : GT.strat true (.node true n c) = unionF fun i => GT.strat true (c i) := by
        simp [GT.strat]
      rw [hfam, GT.val_max]
      intro W hW
      obtain ⟨i, hi⟩ := mem_unionF.mp hW
      obtain ⟨z, hz, hfz⟩ := ih i W hi
      exact ⟨z, hz, hfz.trans (le_sup' (fun i => GT.val f (c i)) (mem_univ i))⟩

/-- Every pure MIN strategy upper-bounds the value: its leaf set has a payoff at least
`V(u)`. -/
theorem strat_min_spec (f : Z → ℝ) (u : GT Z) :
    ∀ H ∈ u.strat false, ∃ y ∈ H, u.val f ≤ f y := by
  induction u with
  | leaf z => simp [GT.strat, GT.val]
  | node b n c ih =>
    cases b
    · have hfam : GT.strat false (.node false n c) = unionF fun i => GT.strat false (c i) := by
        simp [GT.strat]
      rw [hfam, GT.val_min]
      intro W hW
      obtain ⟨i, hi⟩ := mem_unionF.mp hW
      obtain ⟨z, hz, hfz⟩ := ih i W hi
      exact ⟨z, hz, (inf'_le (fun i => GT.val f (c i)) (mem_univ i)).trans hfz⟩
    · have hfam : GT.strat false (.node true n c) = prodF fun i => GT.strat false (c i) := by
        simp [GT.strat]
      rw [hfam, GT.val_max]
      intro W hW
      obtain ⟨g, hg, rfl⟩ := mem_prodF.mp hW
      obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => GT.val f (c i))
      obtain ⟨z, hz, hfz⟩ := ih i (g i) (hg i)
      exact ⟨z, mem_biUnion.mpr ⟨i, mem_univ i, hz⟩, by rw [hi]; exact hfz⟩

/-- **Theorem `thm:minmax-complete`(d): sound relaxation.**  Fix a pure defender (MAX)
strategy under `a` with leaf set `W_def` and, for each rival `b ≠ a`, a pure rival (MIN)
strategy under `b` with leaf set `H_riv b`.  Then every `B ≥ 0` bounding the pairwise
ellipsoidal terms `(φ_z - φ_y)ᵀ m + β ‖Lᵀ(φ_z - φ_y)‖` over `z ∈ H_riv b`, `y ∈ W_def`,
`z ≠ y` (so every `B ≥ R̃_C(a)`, in particular `B = R̃_C(a)`) bounds the regret of `a`
throughout the ellipsoid: `R_C(a) ≤ R̃_C(a)`.  Shared leaves (`z = y`) need no term.  (The
NP-hardness remark and the polynomial running time are not formalised.) -/
theorem minmax_relaxation {β : ℝ} (φ : Z → E) (m : E) (L : F →ₗ[ℝ] E)
    (act : A → GT Z) (a : A) (Wdef : Finset Z) (hWdef : Wdef ∈ (act a).strat true)
    (Hriv : A → Finset Z) (hHriv : ∀ b, b ≠ a → Hriv b ∈ (act b).strat false)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ b, b ≠ a → ∀ z ∈ Hriv b, ∀ y ∈ Wdef, z ≠ y →
      ⟪φ z - φ y, m⟫ + β * ‖LinearMap.adjoint L (φ z - φ y)‖ ≤ B) :
    ∀ θ ∈ ellipsoid m L β, rootReg act (lin φ θ) a ≤ B := by
  rintro _ ⟨u, hu, rfl⟩
  have hu' : ‖u‖ ≤ β := by simpa using hu
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty
    (fun b => (act b).val (lin φ (m + L u)))
  have hreg : rootReg act (lin φ (m + L u)) a =
      (act b).val (lin φ (m + L u)) - (act a).val (lin φ (m + L u)) := by
    unfold rootReg rootVal
    rw [hb]
  rw [hreg]
  by_cases hba : b = a
  · subst hba; rw [sub_self]; exact hB0
  obtain ⟨y, hy, hfy⟩ := strat_max_spec (lin φ (m + L u)) (act a) Wdef hWdef
  obtain ⟨z, hz, hfz⟩ := strat_min_spec (lin φ (m + L u)) (act b) (Hriv b) (hHriv b hba)
  by_cases hzy : z = y
  · subst hzy; linarith
  have h1 := hB b hba z hz y hy hzy
  have h2 : lin φ (m + L u) z - lin φ (m + L u) y =
      ⟪φ z - φ y, m⟫ + ⟪LinearMap.adjoint L (φ z - φ y), u⟫ := by
    rw [lin_ell, lin_ell, map_sub, inner_sub_left, inner_sub_left]
    ring
  have h3 : ⟪LinearMap.adjoint L (φ z - φ y), u⟫ ≤
      β * ‖LinearMap.adjoint L (φ z - φ y)‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
  linarith

/-- Winning sets are leaf sets of pure MAX strategies and blocking sets of pure MIN
strategies, so the minimal families may be used in `minmax_relaxation`. -/
theorem fam_subset_strat (k : Bool) (u : GT Z) : u.fam k ⊆ u.strat k := by
  induction u with
  | leaf z => simp [GT.fam, GT.strat]
  | node b n c ih =>
    by_cases hbk : b = k
    · simp only [GT.fam, GT.strat, hbk, ↓reduceIte]
      intro W hW
      obtain ⟨i, hi⟩ := mem_unionF.mp (minF_subset _ hW)
      exact mem_unionF.mpr ⟨i, ih i hi⟩
    · simp only [GT.fam, GT.strat, hbk, ↓reduceIte]
      intro W hW
      obtain ⟨g, hg, rfl⟩ := mem_prodF.mp (minF_subset _ hW)
      exact mem_prodF.mpr ⟨g, fun i => ih i (hg i), rfl⟩

end MinMaxEllipsoid

/-! ### The exact planar oracle, `thm:minmax-complete`(c) -/

section Planar

open Finset Filter Topology
open scoped RealInnerProductSpace

variable {Z : Type*}

/-- Two payoff vectors order the terminals in the same way. -/
def SameOrd (f f' : Z → ℝ) : Prop := ∀ k l, f k < f l ↔ f' k < f' l

/-- The DP value is the payoff of a terminal that depends only on the order of the terminal
payoffs. -/
lemma val_select (f : Z → ℝ) (u : GT Z) :
    ∃ i, u.val f = f i ∧ ∀ f', SameOrd f f' → u.val f' = f' i := by
  induction u with
  | leaf z => exact ⟨z, by simp [GT.val], fun _ _ => by simp [GT.val]⟩
  | node b n c ih =>
    choose sel hsel hsel' using ih
    cases b
    · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => GT.val f (c i))
      refine ⟨sel i, by rw [GT.val_min, hi, hsel i], fun f' hf' => ?_⟩
      rw [GT.val_min]
      apply le_antisymm
      · rw [← hsel' i f' hf']
        exact inf'_le (fun i => GT.val f' (c i)) (mem_univ i)
      · refine le_inf' _ _ (fun j _ => ?_)
        rw [hsel' j f' hf']
        have h1 : f (sel i) ≤ f (sel j) := by
          rw [← hsel i, ← hsel j, ← hi]
          exact inf'_le (fun i => GT.val f (c i)) (mem_univ j)
        exact not_lt.mp (fun h => absurd ((hf' _ _).mpr h) (not_lt.mpr h1))
    · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => GT.val f (c i))
      refine ⟨sel i, by rw [GT.val_max, hi, hsel i], fun f' hf' => ?_⟩
      rw [GT.val_max]
      apply le_antisymm
      · refine sup'_le _ _ (fun j _ => ?_)
        rw [hsel' j f' hf']
        have h1 : f (sel j) ≤ f (sel i) := by
          rw [← hsel i, ← hsel j, ← hi]
          exact le_sup' (fun i => GT.val f (c i)) (mem_univ j)
        exact not_lt.mp (fun h => absurd ((hf' _ _).mpr h) (not_lt.mpr h1))
      · rw [← hsel' i f' hf']
        exact le_sup' (fun i => GT.val f' (c i)) (mem_univ i)

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The root regret is a difference of two terminal payoffs selected by the order alone. -/
lemma rootReg_select (act : A → GT Z) (a : A) (f : Z → ℝ) :
    ∃ i j, rootReg act f a = f i - f j ∧
      ∀ f', SameOrd f f' → rootReg act f' a = f' i - f' j := by
  choose sel hsel hsel' using fun b => val_select f (act b)
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty (fun b => (act b).val f)
  refine ⟨sel b, sel a, by unfold rootReg rootVal; rw [hb, hsel b, hsel a], fun f' hf' => ?_⟩
  unfold rootReg rootVal
  rw [hsel' a f' hf']
  congr 1
  apply le_antisymm
  · refine sup'_le _ _ (fun j _ => ?_)
    rw [hsel' j f' hf']
    have h1 : f (sel j) ≤ f (sel b) := by
      rw [← hsel b, ← hsel j, ← hb]
      exact le_sup' (fun b => (act b).val f) (mem_univ j)
    exact not_lt.mp (fun h => absurd ((hf' _ _).mpr h) (not_lt.mpr h1))
  · rw [← hsel' b f' hf']
    exact le_sup' (fun b => (act b).val f') (mem_univ b)

/-- Positive homogeneity of the DP value. -/
lemma val_smul {t : ℝ} (ht : 0 ≤ t) (f : Z → ℝ) (u : GT Z) :
    u.val (fun z => t * f z) = t * u.val f := by
  induction u with
  | leaf z => simp [GT.val]
  | node b n c ih =>
    cases b
    · rw [GT.val_min, GT.val_min]
      simp only [ih]
      apply le_antisymm
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => GT.val f (c i))
        rw [hi]
        exact inf'_le (fun i => t * GT.val f (c i)) (mem_univ i)
      · exact le_inf' _ _ (fun i _ => mul_le_mul_of_nonneg_left
          (inf'_le (fun i => GT.val f (c i)) (mem_univ i)) ht)
    · rw [GT.val_max, GT.val_max]
      simp only [ih]
      apply le_antisymm
      · exact sup'_le _ _ (fun i _ => mul_le_mul_of_nonneg_left
          (le_sup' (fun i => GT.val f (c i)) (mem_univ i)) ht)
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => GT.val f (c i))
        rw [hi]
        exact le_sup' (fun i => t * GT.val f (c i)) (mem_univ i)

/-- Positive homogeneity of the root regret, `r_{tθ}(a) = t r_θ(a)`. -/
lemma rootReg_smul {t : ℝ} (ht : 0 ≤ t) (act : A → GT Z) (a : A) (f : Z → ℝ) :
    rootReg act (fun z => t * f z) a = t * rootReg act f a := by
  unfold rootReg rootVal
  simp only [val_smul ht]
  rw [mul_sub]
  congr 1
  apply le_antisymm
  · exact sup'_le _ _ (fun i _ => mul_le_mul_of_nonneg_left
      (le_sup' (fun b => (act b).val f) (mem_univ i)) ht)
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun b => (act b).val f)
    rw [hi]
    exact le_sup' (fun b => t * (act b).val f) (mem_univ i)

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The rotation `J₀ a = (-a₂, a₁)`. -/
def J0 (a : E2) : E2 := !₂[-a 1, a 0]

lemma J0_zero (a : E2) : (J0 a) 0 = -a 1 := by simp [J0]

lemma J0_one (a : E2) : (J0 a) 1 = a 0 := by simp [J0]

lemma inner_E2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma normsq_E2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]
  ring

lemma E2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Decomposition of a vector of the plane along `a` and `J₀ a`. -/
lemma decomp_E2 (a w : E2) : (‖a‖ ^ 2) • w = ⟪a, w⟫ • a + ⟪J0 a, w⟫ • J0 a := by
  apply E2_ext
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, normsq_E2, inner_E2, J0_zero,
      J0_one]
    ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, normsq_E2, inner_E2, J0_zero,
      J0_one]
    ring

/-- Lagrange's identity in the plane. -/
lemma lagrange_E2 (a w : E2) : ‖a‖ ^ 2 * ‖w‖ ^ 2 = ⟪a, w⟫ ^ 2 + ⟪J0 a, w⟫ ^ 2 := by
  simp only [normsq_E2, inner_E2, J0_zero, J0_one]
  ring

lemma normsq_comb (a : E2) (x y : ℝ) : ‖x • a + y • J0 a‖ ^ 2 = (x ^ 2 + y ^ 2) * ‖a‖ ^ 2 := by
  simp only [normsq_E2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, J0_zero, J0_one]
  ring

attribute [local instance] Classical.propDecidable

/-- The candidates contributed by one terminal pair with `a = Lᵀ(φ_i - φ_j) ≠ 0` and
`c = -mᵀ(φ_i - φ_j)`: the stationary points `±(β/‖a‖) a` and, when `β²‖a‖² ≥ c²`, the two
circle--line crossings `(c/‖a‖²) a ± (√(β²‖a‖² - c²)/‖a‖²) J₀ a`. -/
noncomputable def cand (β : ℝ) (a : E2) (c : ℝ) : Finset E2 :=
  if a = 0 then ∅ else
    ({(β / ‖a‖) • a, -((β / ‖a‖) • a)} : Finset E2) ∪
      (if c ^ 2 ≤ β ^ 2 * ‖a‖ ^ 2 then
        ({(c / ‖a‖ ^ 2) • a + (Real.sqrt (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) / ‖a‖ ^ 2) • J0 a,
          (c / ‖a‖ ^ 2) • a + (-(Real.sqrt (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) / ‖a‖ ^ 2)) • J0 a} :
            Finset E2)
       else ∅)

lemma cand_card_le (β : ℝ) (a : E2) (c : ℝ) : (cand β a c).card ≤ 4 := by
  unfold cand
  split_ifs
  · simp
  · exact (card_union_le _ _).trans (add_le_add card_le_two card_le_two)
  · exact (card_union_le _ _).trans (by
      have := card_le_two (a := (β / ‖a‖) • a) (b := -((β / ‖a‖) • a))
      simp only [card_empty, add_zero]
      omega)

lemma cand_norm {β : ℝ} (hβ : 0 ≤ β) {a : E2} {c : ℝ} {w : E2} (hw : w ∈ cand β a c) :
    ‖w‖ = β := by
  unfold cand at hw
  split_ifs at hw with ha hc
  · simp at hw
  · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hv : ‖(β / ‖a‖) • a‖ = β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ hna.le),
        div_mul_cancel₀ _ hna.ne']
    have hcomb : ∀ y : ℝ, y ^ 2 = (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) / (‖a‖ ^ 2) ^ 2 →
        ‖(c / ‖a‖ ^ 2) • a + y • J0 a‖ = β := by
      intro y hy
      have h1 := normsq_comb a (c / ‖a‖ ^ 2) y
      rw [hy] at h1
      have h2 : ((c / ‖a‖ ^ 2) ^ 2 + (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) / (‖a‖ ^ 2) ^ 2) * ‖a‖ ^ 2 =
          β ^ 2 := by
        field_simp
        ring
      rw [h2] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) hβ).mp h1
    have hsq : (Real.sqrt (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) / ‖a‖ ^ 2) ^ 2 =
        (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) / (‖a‖ ^ 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
    simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (rfl | rfl) | (rfl | rfl)
    · exact hv
    · rw [norm_neg]; exact hv
    · exact hcomb _ hsq
    · exact hcomb _ (by rw [neg_sq]; exact hsq)
  · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hv : ‖(β / ‖a‖) • a‖ = β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ hna.le),
        div_mul_cancel₀ _ hna.ne']
    simp only [union_empty, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hv
    · rw [norm_neg]; exact hv

/-- A point of the circle on the line `⟨a, w⟩ = c` is one of the two crossings. -/
lemma mem_cand_of_crossing {β : ℝ} {a : E2} (ha : a ≠ 0) {c : ℝ} {w : E2} (hw : ‖w‖ = β)
    (hc : ⟪a, w⟫ = c) : w ∈ cand β a c := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hs : 0 < ‖a‖ ^ 2 := by positivity
  have hL := lagrange_E2 a w
  rw [hw, hc] at hL
  have hτ : ⟪J0 a, w⟫ ^ 2 = β ^ 2 * ‖a‖ ^ 2 - c ^ 2 := by linarith
  have hcond : c ^ 2 ≤ β ^ 2 * ‖a‖ ^ 2 := by nlinarith [sq_nonneg ⟪J0 a, w⟫]
  have hdec := decomp_E2 a w
  rw [hc] at hdec
  have hw' : w = (c / ‖a‖ ^ 2) • a + (⟪J0 a, w⟫ / ‖a‖ ^ 2) • J0 a := by
    have : w = (‖a‖ ^ 2)⁻¹ • ((‖a‖ ^ 2) • w) := by
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    calc w = (‖a‖ ^ 2)⁻¹ • ((‖a‖ ^ 2) • w) := this
      _ = (c / ‖a‖ ^ 2) • a + (⟪J0 a, w⟫ / ‖a‖ ^ 2) • J0 a := by
        rw [hdec, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
  have habs : Real.sqrt (β ^ 2 * ‖a‖ ^ 2 - c ^ 2) = |⟪J0 a, w⟫| := by
    rw [← hτ, Real.sqrt_sq_eq_abs]
  simp only [cand, ha, hcond, ↓reduceIte, mem_union, mem_insert, mem_singleton]
  right
  rcases abs_choice ⟪J0 a, w⟫ with h | h
  · left
    rw [habs, h]
    exact hw'
  · right
    rw [habs, h, neg_div, neg_neg]
    exact hw'

/-- A point of the circle orthogonal to `J₀ a` is one of the two stationary points. -/
lemma mem_cand_of_stationary {β : ℝ} {a : E2} (ha : a ≠ 0) (c : ℝ) {w : E2} (hw : ‖w‖ = β)
    (hJ : ⟪J0 a, w⟫ = 0) : w ∈ cand β a c := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hs : 0 < ‖a‖ ^ 2 := by positivity
  have hL := lagrange_E2 a w
  rw [hw, hJ] at hL
  have hdec := decomp_E2 a w
  rw [hJ, zero_smul, add_zero] at hdec
  have hw' : w = (⟪a, w⟫ / ‖a‖ ^ 2) • a := by
    have : w = (‖a‖ ^ 2)⁻¹ • ((‖a‖ ^ 2) • w) := by
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    calc w = (‖a‖ ^ 2)⁻¹ • ((‖a‖ ^ 2) • w) := this
      _ = (⟪a, w⟫ / ‖a‖ ^ 2) • a := by rw [hdec, smul_smul, inv_mul_eq_div]
  have hsq : ⟪a, w⟫ ^ 2 = (‖a‖ * β) ^ 2 := by
    rw [mul_pow]; linarith
  have hmem : w = (β / ‖a‖) • a ∨ w = -((β / ‖a‖) • a) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left
      rw [hw', h]
      congr 1
      field_simp
    · right
      rw [hw', h, ← neg_smul]
      congr 1
      field_simp
  simp only [cand, ha, ↓reduceIte, mem_union, mem_insert, mem_singleton]
  exact Or.inl hmem

variable [Fintype Z] [LinearOrder Z]

/-- **The finite candidate list `𝒦`** of `thm:minmax-complete`(c): the fallback point
`w₀ = (β, 0)` and, for every terminal pair `i < j` with `a_ij = Lᵀ(φ_i - φ_j) ≠ 0`, the two
stationary points and (when real) the two circle--line crossings. -/
noncomputable def planarK (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) (β : ℝ) : Finset E2 :=
  insert (!₂[β, 0] : E2) ((univ.filter (fun x : Z × Z => x.1 < x.2)).biUnion
    (fun x => cand β (LinearMap.adjoint L (φ x.1 - φ x.2)) (-⟪φ x.1 - φ x.2, m⟫)))

lemma norm_w0 {β : ℝ} (hβ : 0 ≤ β) : ‖(!₂[β, 0] : E2)‖ = β := by
  have h := normsq_E2 (!₂[β, 0] : E2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) hβ).mp h

lemma planarK_norm (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) {β : ℝ} (hβ : 0 ≤ β) {w : E2}
    (hw : w ∈ planarK φ m L β) : ‖w‖ = β := by
  unfold planarK at hw
  rcases mem_insert.mp hw with rfl | hw
  · exact norm_w0 hβ
  · obtain ⟨x, -, hx⟩ := mem_biUnion.mp hw
    exact cand_norm hβ hx

/-- `|𝒦| ≤ 1 + 2M(M - 1)`. -/
lemma planarK_card (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) (β : ℝ) :
    (planarK φ m L β).card ≤ 1 + 2 * (Fintype.card Z * (Fintype.card Z - 1)) := by
  obtain ⟨Plt, hPlt⟩ : ∃ P : Finset (Z × Z), P = univ.filter (fun x : Z × Z => x.1 < x.2) :=
    ⟨_, rfl⟩
  have h1 : (planarK φ m L β).card ≤ 1 + 4 * Plt.card := by
    unfold planarK
    rw [← hPlt]
    refine (card_insert_le _ _).trans ?_
    have := (card_biUnion_le (s := Plt)
      (t := fun x => cand β (LinearMap.adjoint L (φ x.1 - φ x.2)) (-⟪φ x.1 - φ x.2, m⟫))).trans
      (sum_le_card_nsmul _ _ 4 (fun x _ => cand_card_le _ _ _))
    rw [smul_eq_mul] at this
    omega
  have h2 : 2 * Plt.card ≤ Fintype.card Z * (Fintype.card Z - 1) := by
    have hdisj : Disjoint Plt (Plt.image Prod.swap) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      rw [hPlt, mem_filter] at hx hy
      exact lt_asymm hx.2 hy.2
    have hsub : Plt ∪ Plt.image Prod.swap ⊆ (univ : Finset Z).offDiag := by
      intro x hx
      rw [mem_offDiag]
      refine ⟨mem_univ _, mem_univ _, ?_⟩
      rcases mem_union.mp hx with hx | hx
      · rw [hPlt, mem_filter] at hx
        exact ne_of_lt hx.2
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        rw [hPlt, mem_filter] at hy
        exact ne_of_gt hy.2
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective,
      offDiag_card, card_univ, ← Nat.mul_sub_one] at hc
    omega
  omega

lemma mem_planarK_of_pair (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) (β : ℝ) {w : E2}
    {k l : Z} (hkl : k ≠ l)
    (h1 : w ∈ cand β (LinearMap.adjoint L (φ k - φ l)) (-⟪φ k - φ l, m⟫))
    (h2 : w ∈ cand β (LinearMap.adjoint L (φ l - φ k)) (-⟪φ l - φ k, m⟫)) :
    w ∈ planarK φ m L β := by
  unfold planarK
  refine mem_insert_of_mem (mem_biUnion.mpr ?_)
  rcases lt_or_gt_of_ne hkl with h | h
  · exact ⟨(k, l), mem_filter.mpr ⟨mem_univ _, h⟩, h1⟩
  · exact ⟨(l, k), mem_filter.mpr ⟨mem_univ _, h⟩, h2⟩

omit [Fintype A] [Nonempty A] in
/-- Away from the circle--line crossings the order of the terminal payoffs is locally
constant. -/
lemma eventually_sameOrd (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) (w : E2)
    (hnc : ∀ k l, LinearMap.adjoint L (φ k - φ l) ≠ 0 →
      ⟪LinearMap.adjoint L (φ k - φ l), w⟫ ≠ -⟪φ k - φ l, m⟫) :
    ∀ᶠ w' in 𝓝 w, SameOrd (lin φ (m + L w)) (lin φ (m + L w')) := by
  unfold SameOrd
  rw [eventually_all]
  intro k
  rw [eventually_all]
  intro l
  have hd : ∀ w', lin φ (m + L w') l - lin φ (m + L w') k =
      ⟪φ l - φ k, m⟫ + ⟪LinearMap.adjoint L (φ l - φ k), w'⟫ := by
    intro w'
    rw [lin_ell, lin_ell, map_sub, inner_sub_left, inner_sub_left]
    ring
  have hcont : Continuous fun w' => lin φ (m + L w') l - lin φ (m + L w') k := by
    simp only [hd]
    fun_prop
  rcases lt_trichotomy (lin φ (m + L w) k) (lin φ (m + L w) l) with h | h | h
  · have := (hcont.tendsto w).eventually (lt_mem_nhds (sub_pos.mpr h))
    filter_upwards [this] with w' hw'
    exact ⟨fun _ => sub_pos.mp hw', fun _ => h⟩
  · have ha : LinearMap.adjoint L (φ l - φ k) = 0 := by
      by_contra hne
      apply hnc l k hne
      have := hd w
      rw [h, sub_self] at this
      linarith
    refine Eventually.of_forall (fun w' => ?_)
    have h1 := hd w
    have h2 := hd w'
    rw [ha, inner_zero_left, add_zero] at h1 h2
    have h3 : lin φ (m + L w') l = lin φ (m + L w') k := by linarith
    constructor
    · intro hlt; exact absurd hlt (by rw [h]; exact lt_irrefl _)
    · intro hlt; exact absurd hlt (by rw [h3]; exact lt_irrefl _)
  · have := (hcont.tendsto w).eventually (gt_mem_nhds (sub_neg.mpr h))
    filter_upwards [this] with w' hw'
    exact ⟨fun hlt => absurd hlt (not_lt.mpr h.le),
      fun hlt => absurd hlt (not_lt.mpr (sub_neg.mp hw').le)⟩

/-- **Reduction to the preimage circle.**  For `β ≥ 0` the maximum of the root regret over
the disc `‖w‖ ≤ β` is attained on the circle `‖w‖ = β`. -/
lemma exists_circle_max (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) {β : ℝ} (hβ : 0 ≤ β)
    (act : A → GT Z) (a : A) :
    ∃ w : E2, ‖w‖ = β ∧ ∀ w' : E2, ‖w'‖ ≤ β →
      rootReg act (lin φ (m + L w')) a ≤ rootReg act (lin φ (m + L w)) a := by
  have hcont : Continuous fun w : E2 => rootReg act (lin φ (m + L w)) a :=
    (continuous_rootReg φ act a).comp (continuous_const.add L.continuous_of_finiteDimensional)
  obtain ⟨w1, hw1, hmax⟩ := (isCompact_closedBall (0 : E2) β).exists_isMaxOn
    ⟨0, by simpa using hβ⟩ hcont.continuousOn
  have hw1' : ‖w1‖ ≤ β := by simpa using hw1
  have hmax' : ∀ w' : E2, ‖w'‖ ≤ β →
      rootReg act (lin φ (m + L w')) a ≤ rootReg act (lin φ (m + L w1)) a := fun w' hw' =>
    hmax (by simpa using hw')
  by_cases hinj : Function.Injective L
  · rcases hw1'.eq_or_lt with heq | hlt
    · exact ⟨w1, heq, hmax'⟩
    · rcases (rootReg_nonneg act (lin φ (m + L w1)) a).eq_or_lt with h0 | hpos
      · refine ⟨!₂[β, 0], norm_w0 hβ, fun w' hw' => ?_⟩
        have h1 := hmax' w' hw'
        have h2 := rootReg_nonneg act (lin φ (m + L (!₂[β, 0] : E2))) a
        linarith
      · exfalso
        obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (m + L w1)
        set t := 1 + (β - ‖w1‖) / (‖v‖ + 1) with ht
        have hv1 : 0 < ‖v‖ + 1 := by have := norm_nonneg v; linarith
        have ht1 : 1 < t := by
          have : 0 < (β - ‖w1‖) / (‖v‖ + 1) := div_pos (by linarith) hv1
          linarith
        have hnorm : ‖w1 + (t - 1) • v‖ ≤ β := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have h1 : (t - 1) * ‖v‖ ≤ β - ‖w1‖ := by
            have h2 : t - 1 = (β - ‖w1‖) / (‖v‖ + 1) := by rw [ht]; ring
            rw [h2, div_mul_eq_mul_div, div_le_iff₀ hv1]
            have := norm_nonneg v
            nlinarith
          linarith
        have hθ : m + L (w1 + (t - 1) • v) = t • (m + L w1) := by
          rw [map_add, map_smul, hv]
          module
        have hval : rootReg act (lin φ (m + L (w1 + (t - 1) • v))) a =
            t * rootReg act (lin φ (m + L w1)) a := by
          rw [hθ, ← rootReg_smul (by linarith : (0 : ℝ) ≤ t)]
          congr 1
          funext z
          simp only [lin]
          rw [inner_smul_right]
        have := hmax' _ hnorm
        rw [hval] at this
        nlinarith
  · have hex : ∃ k : E2, L k = 0 ∧ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hinj ((injective_iff_map_eq_zero L).mpr hcon)
    obtain ⟨k, hLk, hk⟩ := hex
    have hnk : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hc : Continuous fun s : ℝ => ‖w1 + s • k‖ := by fun_prop
    have hS : (0 : ℝ) ≤ (β + ‖w1‖) / ‖k‖ := div_nonneg (by have := norm_nonneg w1; linarith) hnk.le
    have hmem : β ∈ Set.Icc (‖w1 + (0 : ℝ) • k‖) (‖w1 + ((β + ‖w1‖) / ‖k‖) • k‖) := by
      refine ⟨by simpa using hw1', ?_⟩
      have h1 : ‖((β + ‖w1‖) / ‖k‖) • k‖ = β + ‖w1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hS, div_mul_cancel₀ _ hnk.ne']
      have h2 := norm_sub_norm_le (((β + ‖w1‖) / ‖k‖) • k) (-w1)
      rw [norm_neg, sub_neg_eq_add, h1, add_comm _ w1] at h2
      linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hS hc.continuousOn hmem
    refine ⟨w1 + s • k, hs, fun w' hw' => ?_⟩
    rw [map_add, map_smul, hLk, smul_zero, add_zero]
    exact hmax' w' hw'

/-- **Theorem `thm:minmax-complete`(c): exact planar oracle.**  In the plane (`d = 2`), for
`β > 0` and any `L` (of any rank), with `r_θ(a) = V_θ(r) - V_θ(a)`:

* `R_C(a) = max_{θ ∈ C} r_θ(a)` is attained and equals the maximum of `r_{m + L w}(a)` over
  the preimage circle `‖w‖ = β`;
* it equals the maximum of `r_{m + L w}(a)` over the finite candidate list `𝒦`
  (`planarK`), without winning--blocking enumeration;
* `|𝒦| ≤ 1 + 2M(M - 1)` and `𝒦` lies on the circle.

(The decidability in exact surd arithmetic and the cited code are not formalised.) -/
theorem minmax_planar (φ : Z → E2) (m : E2) (L : E2 →ₗ[ℝ] E2) {β : ℝ} (hβ : 0 < β)
    (act : A → GT Z) (a : A) :
    ∃ R : ℝ,
      IsGreatest ((fun θ => rootReg act (lin φ θ) a) '' ellipsoid m L β) R ∧
      IsGreatest ((fun w => rootReg act (lin φ (m + L w)) a) '' Metric.sphere (0 : E2) β) R ∧
      IsGreatest ((fun w => rootReg act (lin φ (m + L w)) a) '' (planarK φ m L β : Set E2)) R ∧
      (planarK φ m L β).card ≤ 1 + 2 * (Fintype.card Z * (Fintype.card Z - 1)) ∧
      (planarK φ m L β : Set E2) ⊆ Metric.sphere (0 : E2) β := by
  set f : E2 → ℝ := fun w => rootReg act (lin φ (m + L w)) a with hf
  have hcont : Continuous f :=
    (continuous_rootReg φ act a).comp (continuous_const.add L.continuous_of_finiteDimensional)
  obtain ⟨ws, hws, hmax⟩ := exists_circle_max φ m L hβ.le act a
  have hKS : (planarK φ m L β : Set E2) ⊆ Metric.sphere (0 : E2) β := fun w hw => by
    simpa using planarK_norm φ m L hβ.le hw
  have hSle : ∀ w ∈ Metric.sphere (0 : E2) β, f w ≤ f ws := fun w hw =>
    hmax w (by simpa using (le_of_eq (mem_sphere_zero_iff_norm.mp hw)))
  -- a candidate attains the maximum over the circle
  have hK : ∃ w ∈ planarK φ m L β, f w = f ws := by
    by_contra hcon
    push Not at hcon
    have hconn : ConnectedSpace (Metric.sphere (0 : E2) β) := by
      refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 hβ.le)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    let Amax : Set (Metric.sphere (0 : E2) β) := {x | f x = f ws}
    have hclosed : IsClosed Amax :=
      isClosed_eq (hcont.comp continuous_subtype_val) continuous_const
    have hopen : IsOpen Amax := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hxn : ‖(x : E2)‖ = β := mem_sphere_zero_iff_norm.mp x.2
      have hxf : f x = f ws := hx
      -- `x` is not on a crossing line
      have hnc : ∀ k l, LinearMap.adjoint L (φ k - φ l) ≠ 0 →
          ⟪LinearMap.adjoint L (φ k - φ l), (x : E2)⟫ ≠ -⟪φ k - φ l, m⟫ := by
        intro k l hne heq
        have hkl : k ≠ l := by
          rintro rfl
          exact hne (by simp)
        refine hcon x (mem_planarK_of_pair φ m L β hkl
          (mem_cand_of_crossing hne hxn heq) (mem_cand_of_crossing ?_ hxn ?_)) hxf
        · intro h0
          apply hne
          have : φ k - φ l = -(φ l - φ k) := by abel
          rw [this, map_neg, h0, neg_zero]
        · have e : φ l - φ k = -(φ k - φ l) := by abel
          rw [e, map_neg, inner_neg_left, inner_neg_left, heq]
      have hev := eventually_sameOrd φ m L (x : E2) hnc
      obtain ⟨i, j, hij, hsel⟩ := rootReg_select act a (lin φ (m + L (x : E2)))
      have hform : ∀ w', lin φ (m + L w') i - lin φ (m + L w') j =
          ⟪φ i - φ j, m⟫ + ⟪LinearMap.adjoint L (φ i - φ j), w'⟫ := by
        intro w'
        rw [lin_ell, lin_ell, map_sub, inner_sub_left, inner_sub_left]
        ring
      have hloc : ∀ᶠ w' in 𝓝 (x : E2),
          f w' = ⟪φ i - φ j, m⟫ + ⟪LinearMap.adjoint L (φ i - φ j), w'⟫ := by
        filter_upwards [hev] with w' hw'
        rw [← hform]
        exact hsel _ hw'
      have hxval : f x = ⟪φ i - φ j, m⟫ + ⟪LinearMap.adjoint L (φ i - φ j), (x : E2)⟫ := by
        rw [← hform]; exact hij
      have ha0 : LinearMap.adjoint L (φ i - φ j) = 0 := by
        by_contra hne
        set aa := LinearMap.adjoint L (φ i - φ j) with haa
        -- the rotation path through `x`
        let γ : ℝ → E2 := fun t => Real.cos t • (x : E2) + Real.sin t • J0 (x : E2)
        have hγ0 : γ 0 = x := by simp [γ]
        have hγc : Continuous γ := by fun_prop
        have hγn : ∀ t, ‖γ t‖ = β := by
          intro t
          have h1 := normsq_comb (x : E2) (Real.cos t) (Real.sin t)
          rw [Real.cos_sq_add_sin_sq, one_mul, hxn] at h1
          exact (sq_eq_sq₀ (norm_nonneg _) hβ.le).mp h1
        have hlm : IsLocalMax (fun t : ℝ => Real.cos t * ⟪aa, (x : E2)⟫ +
            Real.sin t * ⟪aa, J0 (x : E2)⟫) 0 := by
          have h1 : ∀ᶠ t in 𝓝 (0 : ℝ),
              f (γ t) = ⟪φ i - φ j, m⟫ + ⟪aa, γ t⟫ :=
            (hγc.tendsto 0).eventually (by rw [hγ0]; exact hloc)
          filter_upwards [h1] with t ht
          have h2 := hSle (γ t) (mem_sphere_zero_iff_norm.mpr (hγn t))
          rw [ht, ← hxf, hxval] at h2
          have h3 : ⟪aa, γ t⟫ = Real.cos t * ⟪aa, (x : E2)⟫ +
              Real.sin t * ⟪aa, J0 (x : E2)⟫ := by
            simp only [γ, inner_add_right, inner_smul_right]
          simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
          linarith
        have hderiv : HasDerivAt (fun t : ℝ => Real.cos t * ⟪aa, (x : E2)⟫ +
            Real.sin t * ⟪aa, J0 (x : E2)⟫) ⟪aa, J0 (x : E2)⟫ 0 := by
          have h := ((Real.hasDerivAt_cos 0).mul_const ⟪aa, (x : E2)⟫).add
            ((Real.hasDerivAt_sin 0).mul_const ⟪aa, J0 (x : E2)⟫)
          have e : -Real.sin 0 * ⟪aa, (x : E2)⟫ + Real.cos 0 * ⟪aa, J0 (x : E2)⟫ =
              ⟪aa, J0 (x : E2)⟫ := by simp
          rw [e] at h
          exact h
        have hz := hlm.hasDerivAt_eq_zero hderiv
        have hJ : ⟪J0 aa, (x : E2)⟫ = 0 := by
          have : ⟪J0 aa, (x : E2)⟫ = -⟪aa, J0 (x : E2)⟫ := by
            simp only [inner_E2, J0_zero, J0_one]; ring
          rw [this, hz, neg_zero]
        have hij' : i ≠ j := by
          rintro rfl
          exact hne (by simp [haa])
        refine hcon x (mem_planarK_of_pair φ m L β hij'
          (mem_cand_of_stationary hne _ hxn hJ) (mem_cand_of_stationary ?_ _ hxn ?_)) hxf
        · intro h0
          apply hne
          have : φ i - φ j = -(φ j - φ i) := by abel
          rw [haa, this, map_neg, h0, neg_zero]
        · have e : φ j - φ i = -(φ i - φ j) := by abel
          rw [e, map_neg]
          have : ⟪J0 (-aa), (x : E2)⟫ = -⟪J0 aa, (x : E2)⟫ := by
            simp only [inner_E2, J0_zero, J0_one, PiLp.neg_apply]; ring
          rw [this, hJ, neg_zero]
      -- hence the regret is locally constant on the circle near `x`
      have hpull : ∀ᶠ y : Metric.sphere (0 : E2) β in 𝓝 x,
          f y = ⟪φ i - φ j, m⟫ + ⟪LinearMap.adjoint L (φ i - φ j), (y : E2)⟫ :=
        (continuous_subtype_val.tendsto x).eventually hloc
      filter_upwards [hpull] with y hy
      show f y = f ws
      rw [hy, ha0, inner_zero_left, ← hxf, hxval, ha0, inner_zero_left]
    have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
      ⟨⟨ws, mem_sphere_zero_iff_norm.mpr hws⟩, rfl⟩
    have hw0 : (⟨!₂[β, 0], mem_sphere_zero_iff_norm.mpr (norm_w0 hβ.le)⟩ :
        Metric.sphere (0 : E2) β) ∈ Amax := by rw [huniv]; exact Set.mem_univ _
    exact hcon _ (by unfold planarK; exact mem_insert_self _ _) hw0
  obtain ⟨wk, hwk, hwkf⟩ := hK
  refine ⟨f ws, ⟨⟨m + L ws, ⟨ws, by simpa using hws.le, rfl⟩, rfl⟩, ?_⟩,
    ⟨⟨ws, mem_sphere_zero_iff_norm.mpr hws, rfl⟩, ?_⟩,
    ⟨⟨wk, hwk, hwkf⟩, ?_⟩, planarK_card φ m L β, hKS⟩
  · rintro _ ⟨θ, ⟨w', hw', rfl⟩, rfl⟩
    exact hmax w' (by simpa using hw')
  · rintro _ ⟨w, hw, rfl⟩
    exact hSle w hw
  · rintro _ ⟨w, hw, rfl⟩
    exact hSle w (hKS hw)

end Planar

/-! ## `prop:main-summed-tails` / `thm:main-df-lcv`: the deterministic localisation step -/

section Localise

open Finset

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- **A violation requires an outsider exceeding every retained mixture by more than `ε`**
(first clause of `prop:main-summed-tails`; the "truly offending outsider" of the proof of
`thm:main-df-lcv`).  If the regret of a support exceeds `ε ≥ 0`, some excluded terminal `z`
has `f z - ∑_y p_y f y > ε` for every mixture `p ∈ Δ(S)`. -/
theorem violation_exceeds_mixture {S : Finset Z} (hS : S.Nonempty) (f : Z → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ε < regret S hS f) :
    ∃ z, z ∉ S ∧ ∀ p ∈ simplex S, ε < f z - ∑ y : S, p y * f y := by
  obtain ⟨z, -, hz⟩ := exists_mem_eq_sup' univ_nonempty f
  have hg : gmax f = f z := hz
  unfold regret at h
  refine ⟨z, fun hzS => ?_, fun p hp => ?_⟩
  · have := le_val hS f hzS
    linarith
  · have := avg_le hp (x := fun y : S => f y) (c := val S hS f) (fun y => le_val hS f y.2)
    linarith

end Localise

end JointRootCert.NewMain
