/-
Audit round 3, closing pass for Section "Adaptive Contrast Acquisition and Mixture
Complexity" (`app:margin-aware`).  Builds on `NewMA.lean`.

* `lem:ma-equivalence`: the regret form for a singular covariance `Σ = L Lᵀ`
  (`ma_equivalence_regret_singular`).
* `thm:lma-properties`(c): the final "Hence … > 0" chain as one theorem
  (`lma_final_chain`), with the nonzero-projection hypothesis explicit, and the case in
  which the text's argument does establish that hypothesis
  (`cd_maximiser_proj_ne_zero`, `lma_final_chain_single`).
* `prop:ma-jensen-drag`(b): the option value is strictly positive exactly when two pool
  witnesses have distinct slopes (`option_value_pos`, `option_value_eq_of_slopes_eq`,
  `option_value_pos_iff`, `option_value_pos_of_perturbed`); (a) the "near-tied" sentence
  with an explicit threshold (`jensen_drag_near_tied`).
* `thm:adaptive-smooth-cd`(a): the Taylor expansion `eq:smooth-lse-taylor` with an explicit
  `O(r⁴)` remainder (`smooth_lse_taylor`) and the positivity corollary for `κ > 1/(2h)`
  (`smooth_lse_pos`, `smooth_lse_pos_eventually`).
-/
import JointRootCert.NewMA

set_option linter.unusedSectionVars false

namespace JointRootCert.CloseMA

open Finset Matrix MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewMA

/-! ## `lem:ma-equivalence`: regret form for a singular covariance -/

section Equivalence

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- **Lemma `lem:ma-equivalence`, as stated, for an arbitrary (possibly singular) positive
semidefinite covariance `Σ_t = L_t L_tᵀ`** (`eq:ma-equiv`).  The ellipsoid of
`eq:bay-main-dual` is `{m + L u : ‖u‖₂ ≤ β}`.  For a nonempty support, `β ≥ 0` and
`ε ≥ 0`: the exact ellipsoidal regret bound `R_t(a) = sup_θ regret` over this ellipsoid is
at most `ε` if and only if `H_t(a) ≥ β`.

This closes the clause left open by `NewMA.ma_equivalence_regret` (which is the case
`Σ = V⁻¹` nonsingular); it composes `NewMA.ma_equivalence` (dual form, any PSD `Σ`) with
`ellipsoid_certificate_iff` (Theorem `thm:bay-main-dual` for a general linear map `L`). -/
theorem ma_equivalence_regret_singular (L : Matrix n κ ℝ) {S : Finset Z} (hS : S.Nonempty)
    {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (ψ : Z → n → ℝ) (m : n → ℝ) :
    (∀ u : κ → ℝ, u ⬝ᵥ u ≤ β ^ 2 →
        regret S hS (fun z => ψ z ⬝ᵥ (m + L *ᵥ u)) ≤ ε) ↔
      (β : EReal) ≤ actionMargin (L * Lᵀ) ψ m ε S := by
  have hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (L * Lᵀ) *ᵥ v := by
    intro v
    have h := cvar_mul_transpose L v
    unfold cvar at h
    rw [h]
    exact dotProduct_self_nonneg' _
  rw [← ma_equivalence hpsd ψ m ε β S]
  have key := ellipsoid_certificate_iff (ε := ε) hS hβ (fun z => WithLp.toLp 2 (ψ z))
    (WithLp.toLp 2 m) (Matrix.toEuclideanLin L)
  have henv : ∀ θ : EuclideanSpace ℝ n,
      env (fun z => WithLp.toLp 2 (ψ z)) θ = fun z => ψ z ⬝ᵥ θ.ofLp := by
    intro θ
    funext z
    simp [env, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hobj : ∀ z (p : S → ℝ),
      ellObj (fun z => WithLp.toLp 2 (ψ z)) S (WithLp.toLp 2 m) (Matrix.toEuclideanLin L) β z p =
        cdContrast ψ S z p ⬝ᵥ m + β * Real.sqrt (cvar (L * Lᵀ) (cdContrast ψ S z p)) := by
    intro z p
    rw [sqrt_cvar_eq_norm, ← contrast_ofLp ψ S z p, ellObj,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  simp only [hobj] at key
  constructor
  · intro h
    refine (key.mp ?_).2
    rintro θ ⟨u, hu, rfl⟩
    rw [henv]
    refine h u.ofLp ?_
    have hu' : ‖u‖ ≤ β := by simpa using hu
    have h2 := pow_le_pow_left₀ (norm_nonneg u) hu' 2
    have h3 := norm_toLp_sq (κ := κ) u.ofLp
    simp only [WithLp.toLp_ofLp] at h3
    rw [← h3]
    exact h2
  · intro h u hu
    have hmem : WithLp.toLp 2 m + Matrix.toEuclideanLin L (WithLp.toLp 2 u) ∈
        ellipsoid (WithLp.toLp 2 m) (Matrix.toEuclideanLin L) β := by
      refine ⟨WithLp.toLp 2 u, ?_, rfl⟩
      have h1 : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ κ)‖ ^ 2 ≤ β ^ 2 := by
        rw [norm_toLp_sq]
        exact hu
      have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) hβ two_ne_zero).mp h1
      simpa using h2
    have h4 := (key.mpr ⟨hε, h⟩) _ hmem
    rw [henv] at h4
    exact h4

end Equivalence

/-! ## `thm:lma-properties`(c): the final chain -/

section LMAChain

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*}

/-- Standard deviations `s_{z,w} = √(g_{z,w}ᵀ Σ g_{z,w})` of the pool contrasts in the
fixed-feature model `Σ = V⁻¹`. -/
noncomputable def poolSd {B W : Type*} (V : Matrix n n ℝ) (g : B → W → n → ℝ) : B → W → ℝ :=
  fun z w => Real.sqrt (qinv V (g z w))

/-- Fantasy projections `q_{g,x} = gᵀ v_x = gᵀ Σ φ_x / √(1 + φ_xᵀ Σ φ_x)` of the pool
contrasts on a query with feature `φx` (unit noise, `Σ = V⁻¹`), as in `eq:ma-rank1`. -/
noncomputable def poolProj {B W : Type*} (V : Matrix n n ℝ) (g : B → W → n → ℝ)
    (φx : n → ℝ) : B → W → ℝ :=
  fun z w => (g z w ⬝ᵥ V⁻¹ *ᵥ φx) / Real.sqrt (1 + qinv V φx)

/-- **Theorem `thm:lma-properties`(c), the final "Hence … > 0" chain, as one statement.**

Fixed-feature unit-noise model (`Σ_t = V_t⁻¹`, `V_t` coercive), pool contrasts `g z w`
with `g_{z,w}ᵀ Σ g_{z,w} > 0`, numerators `d z w = ε - g_{z,w}ᵀ m_t`, current pool
maximisers `w_z^*`, costs `0 < c_x ≤ c_max`, a candidate set `C` containing `x^CD`, and the
selected query `xsel ∈ C` maximising `α^LMA` over `C`.  Suppose `h_z ≥ 0` on the active
challengers and some active challenger `z₀` (`λ(z₀) > 0`) has `h_{z₀} > 0` **and a nonzero
projection of its pool-maximiser contrast on `x^CD`** (`hproj`).  Then

`α^LMA(xsel) ≥ α^LMA(x^CD) ≥ λ(z₀) h_{z₀} r²_{z₀,x^CD} / (2 c_max) > 0`,

and the selected query has strictly positive information-determinant gain
`log (det V_{t+1} / det V_t) = -log (1 - a_{xsel}) > 0`.

The hypothesis `hproj` is exactly what the text's "Hence" needs and does not justify in
general (audit, manuscript issue 6): the CD maximiser has a nonzero projection on the
safeguarded CD contrast, which may differ from `g_{z₀, w^*_{z₀}}`.  The correlation and
boundedness hypotheses of `NewMA.lma_nonstall` are discharged here (`fantasy_corr_le`,
finiteness of the pool).  Assembled from `NewMA.lma_lower`/`lma_pos`,
`NewMA.lma_pos_forces_info` (via `lma_nonstall`) and `NewMA.logdet_gain`.  See
`lma_final_chain_single` for the case in which `hproj` is derived. -/
theorem lma_final_chain {B W : Type*} [Fintype B] [Fintype W] [Nonempty W]
    {V : Matrix n n ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax β : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax)
    (g : B → W → n → ℝ) (d : B → W → ℝ) (hg : ∀ z w, 0 < qinv V (g z w))
    (wstar : B → W)
    (hstar : ∀ z w, d z w / poolSd V g z w ≤ d z (wstar z) / poolSd V g z (wstar z))
    (hact : ∀ z, 0 < lmaWeight β (poolMargin d (poolSd V g)) z →
      0 ≤ d z (wstar z) / poolSd V g z (wstar z))
    (C : Finset X) (xcd xsel : X) (hxcd : xcd ∈ C)
    (hmax : ∀ x ∈ C, lmaAcq (cost x) β d (poolSd V g) (poolProj V g (φ x)) ≤
      lmaAcq (cost xsel) β d (poolSd V g) (poolProj V g (φ xsel)))
    (z₀ : B) (hw : 0 < lmaWeight β (poolMargin d (poolSd V g)) z₀)
    (hh : 0 < d z₀ (wstar z₀) / poolSd V g z₀ (wstar z₀))
    (hproj : g z₀ (wstar z₀) ⬝ᵥ V⁻¹ *ᵥ φ xcd ≠ 0) :
    lmaAcq (cost xcd) β d (poolSd V g) (poolProj V g (φ xcd)) ≤
        lmaAcq (cost xsel) β d (poolSd V g) (poolProj V g (φ xsel)) ∧
      lmaWeight β (poolMargin d (poolSd V g)) z₀ *
          (d z₀ (wstar z₀) / poolSd V g z₀ (wstar z₀)) / (2 * cmax) *
          (|poolProj V g (φ xcd) z₀ (wstar z₀)| / poolSd V g z₀ (wstar z₀)) ^ 2 ≤
        lmaAcq (cost xcd) β d (poolSd V g) (poolProj V g (φ xcd)) ∧
      0 < lmaWeight β (poolMargin d (poolSd V g)) z₀ *
          (d z₀ (wstar z₀) / poolSd V g z₀ (wstar z₀)) / (2 * cmax) *
          (|poolProj V g (φ xcd) z₀ (wstar z₀)| / poolSd V g z₀ (wstar z₀)) ^ 2 ∧
      Real.log ((V + vecMulVec (φ xsel) (φ xsel)).det / V.det) =
        -Real.log (1 - qinv V (φ xsel) / (1 + qinv V (φ xsel))) ∧
      0 < Real.log ((V + vecMulVec (φ xsel) (φ xsel)).det / V.det) := by
  have hsymm : (V⁻¹)ᵀ = V⁻¹ := by rw [Matrix.transpose_nonsing_inv, hV.symm]
  have hpsd : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ V⁻¹ *ᵥ v := fun v => hV.qinv_nonneg hlam v
  have hs : ∀ z w, 0 < poolSd V g z w := fun z w => Real.sqrt_pos.mpr (hg z w)
  have hs2 : ∀ z w, poolSd V g z w ^ 2 = qinv V (g z w) := fun z w =>
    Real.sq_sqrt (hg z w).le
  -- correlation bound for every query
  have hcorr : ∀ x : X, 0 ≤ qinv V (φ x) / (1 + qinv V (φ x)) ∧
      qinv V (φ x) / (1 + qinv V (φ x)) < 1 ∧
      ∀ z w, poolProj V g (φ x) z w ^ 2 ≤
        qinv V (φ x) / (1 + qinv V (φ x)) * poolSd V g z w ^ 2 := by
    intro x
    obtain ⟨h0, h1, -⟩ := fantasy_corr_le hsymm hpsd (φ x) (φ x) (σ2 := 1) one_pos
    refine ⟨h0, h1, fun z w => ?_⟩
    rw [hs2]
    exact (fantasy_corr_le hsymm hpsd (g z w) (φ x) (σ2 := 1) one_pos).2.2
  have hqlt : ∀ x : X, ∀ z w, poolProj V g (φ x) z w ^ 2 < poolSd V g z w ^ 2 := by
    intro x z w
    obtain ⟨h0, h1, h2⟩ := hcorr x
    have hpos : 0 < poolSd V g z w ^ 2 := by have := hs z w; positivity
    nlinarith [h2 z w]
  -- a bound on the pool margins
  obtain ⟨Hbar, hHbar, hH⟩ : ∃ Hbar : ℝ, 0 ≤ Hbar ∧
      ∀ z w, |d z w / poolSd V g z w| ≤ Hbar := by
    refine ⟨∑ z, ∑ w, |d z w / poolSd V g z w|,
      sum_nonneg (fun z _ => sum_nonneg (fun w _ => abs_nonneg _)), fun z w => ?_⟩
    have h1 : |d z w / poolSd V g z w| ≤ ∑ w', |d z w' / poolSd V g z w'| :=
      single_le_sum (f := fun w' => |d z w' / poolSd V g z w'|)
        (fun w' _ => abs_nonneg _) (mem_univ w)
    have h2 : ∑ w', |d z w' / poolSd V g z w'| ≤
        ∑ z', ∑ w', |d z' w' / poolSd V g z' w'| :=
      single_le_sum (f := fun z' => ∑ w', |d z' w' / poolSd V g z' w'|)
        (fun z' _ => sum_nonneg (fun w' _ => abs_nonneg _)) (mem_univ z)
    exact h1.trans h2
  have hc := (hcost xcd).1
  have hcmax : 0 < cmax := hc.trans_le (hcost xcd).2
  have hlow := lma_lower (β := β) hc d (poolSd V g) (poolProj V g (φ xcd)) hs wstar hstar
    (fun z => hqlt xcd z (wstar z)) hact z₀
  have hqne : poolProj V g (φ xcd) z₀ (wstar z₀) ≠ 0 := by
    unfold poolProj
    exact div_ne_zero hproj
      (Real.sqrt_pos.mpr (by have := hV.qinv_nonneg hlam (φ xcd); linarith)).ne'
  have hr : 0 < |poolProj V g (φ xcd) z₀ (wstar z₀)| / poolSd V g z₀ (wstar z₀) :=
    div_pos (abs_pos.mpr hqne) (hs z₀ (wstar z₀))
  have hLpos : 0 < lmaWeight β (poolMargin d (poolSd V g)) z₀ *
      (d z₀ (wstar z₀) / poolSd V g z₀ (wstar z₀)) / (2 * cmax) *
      (|poolProj V g (φ xcd) z₀ (wstar z₀)| / poolSd V g z₀ (wstar z₀)) ^ 2 := by
    positivity
  have hLle : lmaWeight β (poolMargin d (poolSd V g)) z₀ *
      (d z₀ (wstar z₀) / poolSd V g z₀ (wstar z₀)) / (2 * cmax) *
      (|poolProj V g (φ xcd) z₀ (wstar z₀)| / poolSd V g z₀ (wstar z₀)) ^ 2 ≤
      lmaAcq (cost xcd) β d (poolSd V g) (poolProj V g (φ xcd)) := by
    refine le_trans ?_ hlow
    have hK : 0 ≤ lmaWeight β (poolMargin d (poolSd V g)) z₀ *
        (d z₀ (wstar z₀) / poolSd V g z₀ (wstar z₀)) *
        ((|poolProj V g (φ xcd) z₀ (wstar z₀)| / poolSd V g z₀ (wstar z₀)) ^ 2 / 2) := by
      positivity
    have h1 : 1 / cmax ≤ 1 / cost xcd := one_div_le_one_div_of_le hc (hcost xcd).2
    have h2 := mul_le_mul_of_nonneg_right h1 hK
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have hsel := hmax xcd hxcd
  have hpos : 0 < lmaAcq (cost xsel) β d (poolSd V g) (poolProj V g (φ xsel)) :=
    hLpos.trans_le (hLle.trans hsel)
  obtain ⟨ha0, ha1, hq⟩ := hcorr xsel
  have hinfo := lma_pos_forces_info (β := β) (hcost xsel).1 ha0 ha1 hHbar d (poolSd V g)
    (poolProj V g (φ xsel)) hs hq hH hpos
  obtain ⟨hlog, hgain⟩ := logdet_gain hV hlam (φ xsel)
  exact ⟨hsel, hLle, hLpos, hlog, hgain hinfo⟩

/-- **The nonzero-projection hypothesis in the case the text's argument covers.**  If the
contrast `g` lies in the dictionary span, has positive width `gᵀ V⁻¹ g > 0`, and `x^CD`
maximises the contrast score `α^CD(·)` *of that same contrast* `g` over the dictionary,
then `gᵀ V⁻¹ φ_{x^CD} ≠ 0`, i.e. `r_{g, x^CD} > 0`.  (Otherwise every score vanishes, so
`g` is `V⁻¹`-orthogonal to the whole dictionary, hence to itself.) -/
theorem cd_maximiser_proj_ne_zero [Fintype X] {V : Matrix n n ℝ} {lam : ℝ}
    (hV : Coercive V lam) (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    (hcost : ∀ x, 0 < cost x) (g : n → ℝ) (a : X → ℝ) (hga : g = ∑ x, a x • φ x)
    (hQ : 0 < qinv V g) (xcd : X)
    (hcd : ∀ x, cdScore V φ cost g x ≤ cdScore V φ cost g xcd) :
    g ⬝ᵥ V⁻¹ *ᵥ φ xcd ≠ 0 := by
  intro h0
  have hzero : ∀ x, g ⬝ᵥ V⁻¹ *ᵥ φ x = 0 := by
    intro x
    have h1 := hcd x
    unfold cdScore at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h1
    have hden : 0 < cost x * (1 + qinv V (φ x)) :=
      mul_pos (hcost x) (by have := hV.qinv_nonneg hlam (φ x); linarith)
    have h2 : (g ⬝ᵥ V⁻¹ *ᵥ φ x) ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := div_pos hcon hden
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h2 (sq_nonneg _))
  have hWg : V⁻¹ *ᵥ g = ∑ x, a x • (V⁻¹ *ᵥ φ x) := by
    conv_lhs => rw [hga]
    rw [mulVec_sum]
    exact sum_congr rfl (fun x _ => mulVec_smul _ _ _)
  have hQsum : qinv V g = ∑ x, a x * (g ⬝ᵥ V⁻¹ *ᵥ φ x) := by
    unfold qinv
    rw [hWg, dotProduct_sum]
    exact sum_congr rfl (fun x _ => by rw [dotProduct_smul, smul_eq_mul])
  rw [hQsum] at hQ
  simp only [hzero, mul_zero, sum_const_zero] at hQ
  exact lt_irrefl _ hQ

/-- **Theorem `thm:lma-properties`(c), final chain, in the case the text's argument
covers: a single uncertified challenger, pool `𝒲_t = {p_t^*}` and no safeguard override**
(so the pool contrast `g` *is* the CD contrast `g_t`, lying in the dictionary span).  With
`h_t = d / √(gᵀΣg) ∈ (0, β)`, `x^CD` a maximiser of `α^CD` over the dictionary, `x^CD ∈ C`
and `xsel` maximising `α^LMA` over `C`: `α^LMA(xsel) ≥ α^LMA(x^CD) > 0` and
`log (det V_{t+1} / det V_t) = -log (1 - a_{xsel}) > 0`.  Here the nonzero-projection
hypothesis of `lma_final_chain` is derived (`cd_maximiser_proj_ne_zero`), not assumed. -/
theorem lma_final_chain_single [Fintype X] {V : Matrix n n ℝ} {lam : ℝ}
    (hV : Coercive V lam) (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ) {cmax β : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (g : n → ℝ) (a : X → ℝ)
    (hga : g = ∑ x, a x • φ x) (hQ : 0 < qinv V g) (d : ℝ)
    (hh0 : 0 < d / Real.sqrt (qinv V g)) (hhβ : d / Real.sqrt (qinv V g) < β)
    (C : Finset X) (xcd xsel : X) (hxcd : xcd ∈ C)
    (hcd : ∀ x, cdScore V φ cost g x ≤ cdScore V φ cost g xcd)
    (hmax : ∀ x ∈ C,
      lmaAcq (cost x) β (fun (_ : Unit) (_ : Unit) => d)
          (poolSd V (fun (_ : Unit) (_ : Unit) => g))
          (poolProj V (fun (_ : Unit) (_ : Unit) => g) (φ x)) ≤
        lmaAcq (cost xsel) β (fun (_ : Unit) (_ : Unit) => d)
          (poolSd V (fun (_ : Unit) (_ : Unit) => g))
          (poolProj V (fun (_ : Unit) (_ : Unit) => g) (φ xsel))) :
    0 < lmaAcq (cost xcd) β (fun (_ : Unit) (_ : Unit) => d)
          (poolSd V (fun (_ : Unit) (_ : Unit) => g))
          (poolProj V (fun (_ : Unit) (_ : Unit) => g) (φ xcd)) ∧
      lmaAcq (cost xcd) β (fun (_ : Unit) (_ : Unit) => d)
          (poolSd V (fun (_ : Unit) (_ : Unit) => g))
          (poolProj V (fun (_ : Unit) (_ : Unit) => g) (φ xcd)) ≤
        lmaAcq (cost xsel) β (fun (_ : Unit) (_ : Unit) => d)
          (poolSd V (fun (_ : Unit) (_ : Unit) => g))
          (poolProj V (fun (_ : Unit) (_ : Unit) => g) (φ xsel)) ∧
      Real.log ((V + vecMulVec (φ xsel) (φ xsel)).det / V.det) =
        -Real.log (1 - qinv V (φ xsel) / (1 + qinv V (φ xsel))) ∧
      0 < Real.log ((V + vecMulVec (φ xsel) (φ xsel)).det / V.det) := by
  have hproj := cd_maximiser_proj_ne_zero hV hlam φ cost (fun x => (hcost x).1) g a hga hQ
    xcd hcd
  have hwt : lmaWeight β (poolMargin (fun (_ : Unit) (_ : Unit) => d)
      (poolSd V (fun (_ : Unit) (_ : Unit) => g))) () = 1 := by
    unfold lmaWeight poolMargin poolSd
    simp only [Finset.univ_unique, Finset.sup'_singleton, Finset.sum_singleton]
    rw [max_eq_left (by linarith), div_self (pow_ne_zero 2 (by linarith))]
  obtain ⟨h1, h2, h3, h4, h5⟩ := lma_final_chain (B := Unit) (W := Unit) hV hlam φ cost
    (β := β) hcost (fun _ _ => g) (fun _ _ => d) (fun _ _ => hQ) (fun _ => ())
    (fun _ _ => le_rfl) (fun _ _ => hh0.le) C xcd xsel hxcd hmax ()
    (by rw [hwt]; exact one_pos) hh0 hproj
  exact ⟨h3.trans_le h2, h1, h4, h5⟩

end LMAChain

/-! ## `prop:ma-jensen-drag`(b): strict option value -/

section OptionValue

/-- `E[(c ξ - δ)_+] > 0` for every slope `c ≠ 0`. -/
lemma integral_pos_part_affine_pos {c : ℝ} (hc : c ≠ 0) (δ : ℝ) :
    0 < ∫ ξ, max (c * ξ - δ) 0 ∂stdN := by
  have key : ∀ {c : ℝ}, 0 < c → ∀ δ : ℝ, 0 < ∫ ξ, max (c * ξ - δ) 0 ∂stdN := by
    intro c hc δ
    have h : ∀ ξ : ℝ, max (c * ξ - δ) 0 = c * max (ξ - δ / c) 0 := by
      intro ξ
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
      congr 1
      field_simp
    simp_rw [h]
    rw [integral_const_mul, integral_pos_part]
    exact mul_pos hc (pos_part_pos _)
  rcases lt_or_gt_of_ne hc with h | h
  · have e : ∀ ξ : ℝ, max (-c * ξ - δ) 0 = max (c * -ξ - δ) 0 := fun ξ => by
      congr 1
      ring
    have h2 := key (neg_pos.mpr h) δ
    simp_rw [e] at h2
    rw [← integral_comp_neg_stdN (fun ξ => max (c * ξ - δ) 0)]
    exact h2
  · exact key h δ

variable {W : Type*} [Fintype W] [Nonempty W]

lemma integrable_affine (i k : ℝ) : Integrable (fun ξ : ℝ => i - ξ * k) stdN :=
  (integrable_const _).sub (integrable_id_stdN.mul_const _)

lemma integral_affine (i k : ℝ) : ∫ ξ, (i - ξ * k) ∂stdN = i := by
  rw [integral_sub (integrable_const _) (integrable_id_stdN.mul_const _),
    integral_mul_const, integral_id_stdN]
  simp

/-- A finite family of affine functions `ξ ↦ i_w - ξ k_w` with two distinct slopes has
`E max_w > max_w E`. -/
lemma affine_family_strict (i k : W → ℝ) (w₁ w₂ : W) (hne : k w₁ ≠ k w₂) :
    univ.sup' univ_nonempty i <
      ∫ ξ, univ.sup' univ_nonempty (fun w => i w - ξ * k w) ∂stdN := by
  obtain ⟨ws, -, hws⟩ := Finset.exists_mem_eq_sup' univ_nonempty i
  have hmaxi : ∀ w, i w ≤ i ws := fun w => hws ▸ Finset.le_sup' i (mem_univ w)
  obtain ⟨w', hw'⟩ : ∃ w', k w' ≠ k ws := by
    by_contra hcon
    push Not at hcon
    exact hne ((hcon w₁).trans (hcon w₂).symm)
  rw [hws]
  have hsup : Integrable (fun ξ : ℝ => univ.sup' univ_nonempty (fun w => i w - ξ * k w))
      stdN :=
    integrable_sup' univ univ_nonempty (fun w ξ => i w - ξ * k w)
      (fun w _ => integrable_affine (i w) (k w))
  have hIm : Integrable (fun ξ : ℝ => max ((k ws - k w') * ξ - (i ws - i w')) 0) stdN :=
    ((integrable_id_stdN.const_mul (k ws - k w')).sub (integrable_const _)).pos_part
  have hpt : ∀ ξ : ℝ, (i ws - ξ * k ws) + max ((k ws - k w') * ξ - (i ws - i w')) 0 ≤
      univ.sup' univ_nonempty (fun w => i w - ξ * k w) := by
    intro ξ
    rcases le_total ((k ws - k w') * ξ - (i ws - i w')) 0 with h | h
    · rw [max_eq_right h, add_zero]
      exact Finset.le_sup' (fun w => i w - ξ * k w) (mem_univ ws)
    · rw [max_eq_left h]
      have h1 : i w' - ξ * k w' ≤ univ.sup' univ_nonempty (fun w => i w - ξ * k w) :=
        Finset.le_sup' (fun w => i w - ξ * k w) (mem_univ w')
      linarith
  have hIsum : Integrable (fun ξ : ℝ => (i ws - ξ * k ws) +
      max ((k ws - k w') * ξ - (i ws - i w')) 0) stdN := (integrable_affine (i ws) (k ws)).add hIm
  have hmono := integral_mono hIsum hsup hpt
  rw [integral_add (integrable_affine (i ws) (k ws)) hIm, integral_affine] at hmono
  have hpos := integral_pos_part_affine_pos (sub_ne_zero.mpr hw'.symm) (i ws - i w')
  linarith

/-- A finite family of affine functions with a common slope has `E max_w = max_w E`. -/
lemma affine_family_eq (i : W → ℝ) (k : ℝ) :
    ∫ ξ, univ.sup' univ_nonempty (fun w => i w - ξ * k) ∂stdN = univ.sup' univ_nonempty i := by
  have h : ∀ ξ : ℝ, univ.sup' univ_nonempty (fun w => i w - ξ * k) =
      univ.sup' univ_nonempty i - ξ * k := by
    intro ξ
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun w _ => ?_)
      have := Finset.le_sup' i (mem_univ w)
      linarith
    · obtain ⟨w0, -, hw0⟩ := Finset.exists_mem_eq_sup' univ_nonempty i
      rw [hw0]
      exact Finset.le_sup' (fun w => i w - ξ * k) (mem_univ w0)
  simp_rw [h]
  exact integral_affine _ _

/-- **Proposition `prop:ma-jensen-drag`(b), strict option value (corrected statement).**
If two pool witnesses have distinct post-observation slopes
`-q_w / √(s_w² - q_w²)`, the inner maximisation has strictly positive option value:
`E_ξ max_w H_{t+1}(z, w) > max_w E_ξ H_{t+1}(z, w) = max_w d_w / √(s_w² - q_w²)`.

The manuscript asserts strict positivity unconditionally, which is false (a single witness,
or equal slopes, gives equality: `option_value_eq_of_slopes_eq`).  This sharpens
`NewMA.option_value_nonneg` (`≥`) under the non-degeneracy condition. -/
theorem option_value_pos (d s q : W → ℝ) (w₁ w₂ : W)
    (hne : q w₁ / Real.sqrt (s w₁ ^ 2 - q w₁ ^ 2) ≠ q w₂ / Real.sqrt (s w₂ ^ 2 - q w₂ ^ 2)) :
    univ.sup' univ_nonempty (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2)) <
      ∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d w) (s w) (q w) ξ) ∂stdN := by
  simp_rw [postMargin_linear]
  exact affine_family_strict (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2))
    (fun w => q w / Real.sqrt (s w ^ 2 - q w ^ 2)) w₁ w₂ hne

/-- **Proposition `prop:ma-jensen-drag`(b), degenerate case.**  If all pool witnesses have
the same slope `q_w / √(s_w² - q_w²) = k` (in particular for a single witness, or when the
query perturbs no witness), the option value is exactly zero:
`E_ξ max_w H_{t+1}(z, w) = max_w d_w / √(s_w² - q_w²)`. -/
theorem option_value_eq_of_slopes_eq (d s q : W → ℝ) (k : ℝ)
    (hk : ∀ w, q w / Real.sqrt (s w ^ 2 - q w ^ 2) = k) :
    ∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d w) (s w) (q w) ξ) ∂stdN =
      univ.sup' univ_nonempty (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2)) := by
  simp_rw [postMargin_linear, hk]
  exact affine_family_eq (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2)) k

/-- **Proposition `prop:ma-jensen-drag`(b): the option value is strictly positive exactly
under the non-degeneracy condition** (two pool witnesses with distinct slopes). -/
theorem option_value_pos_iff (d s q : W → ℝ) :
    univ.sup' univ_nonempty (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2)) <
        ∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d w) (s w) (q w) ξ) ∂stdN ↔
      ∃ w₁ w₂, q w₁ / Real.sqrt (s w₁ ^ 2 - q w₁ ^ 2) ≠
        q w₂ / Real.sqrt (s w₂ ^ 2 - q w₂ ^ 2) := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have := option_value_eq_of_slopes_eq d s q _ (fun w => hcon w (Classical.arbitrary W))
    linarith
  · rintro ⟨w₁, w₂, hne⟩
    exact option_value_pos d s q w₁ w₂ hne

/-- **Proposition `prop:ma-jensen-drag`(b), the situation described in the text:** the
query perturbs one candidate witness `w₁` (`q_{w₁} ≠ 0`, `q_{w₁}² < s_{w₁}²`) and leaves
another pool witness `w₂` unperturbed (`q_{w₂} = 0`).  Then the option value is strictly
positive. -/
theorem option_value_pos_of_perturbed (d s q : W → ℝ) (w₁ w₂ : W) (hq₁ : q w₁ ≠ 0)
    (hqs : q w₁ ^ 2 < s w₁ ^ 2) (hq₂ : q w₂ = 0) :
    univ.sup' univ_nonempty (fun w => d w / Real.sqrt (s w ^ 2 - q w ^ 2)) <
      ∫ ξ, univ.sup' univ_nonempty (fun w => postMargin (d w) (s w) (q w) ξ) ∂stdN := by
  refine option_value_pos d s q w₁ w₂ ?_
  rw [hq₂, zero_div]
  exact div_ne_zero hq₁ (Real.sqrt_pos.mpr (by linarith)).ne'

end OptionValue

/-! ## `prop:ma-jensen-drag`(a): near-tied challengers -/

section NearTied

/-- `Ψ` is nondecreasing and `1/β`-Lipschitz: raising the second argument of the `min` by
`δ ≥ 0` raises `Ψ(min ·)` by at most `δ/β`. -/
lemma Psi_min_add_le {β : ℝ} (hβ : 0 < β) (a h : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Psi β (min a (h + δ)) ≤ Psi β (min a h) + δ / β := by
  have hmin : min a (h + δ) ≤ min a h + δ := by
    rcases le_total a h with hah | hah
    · rw [min_eq_left hah]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hah]
      exact min_le_right _ _
  have h1 : min a (h + δ) / β ≤ min a h / β + δ / β := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hmin hβ.le
  have hδβ : 0 ≤ δ / β := div_nonneg hδ hβ.le
  unfold Psi
  rcases le_total 1 (min a h / β) with h2 | h2
  · rw [min_eq_left h2]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h2]
    exact (min_le_right _ _).trans h1

lemma integrable_Psi_min (β d s q c : ℝ) :
    Integrable (fun ξ => Psi β (min (postMargin d s q ξ) c)) stdN := by
  unfold Psi
  exact (integrable_const (1 : ℝ)).inf
    (((integrable_postMargin d s q).inf (integrable_const c)).div_const β)

/-- **Proposition `prop:ma-jensen-drag`(a), the "near-tied" sentence made precise.**
Challenger `z₁` has the minimum margin `H_t(z₁, w) = h ∈ [0, β)` and contrast correlation
`r = |q₁| / s₁ ∈ (0, 1/2]` with the query; challenger `z₂` is orthogonal to the query and
has margin `H_t(z₂, w) = h + δ` with gap `δ ≥ 0`.  If

`δ < (r / √(2π)) · (1 - C r)`,  `C = √(2π) (h/4 + (1 + h)² r)`,

then the expected gain of `Ψ(min_z H)` is still strictly negative.  (The text's
"`δ < (r/√(2π))(1 + O(r))`" is this statement with the `O(r)` term made explicit.)

Proved from `NewMA.jensen_drag_tied` (exact tied value), `NewMA.jensen_drag_expansion`
(explicit small-`r` expansion of that value) and the `1/β`-Lipschitz monotonicity of `Ψ`. -/
theorem jensen_drag_near_tied {β h r δ d₁ s₁ q₁ d₂ s₂ : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h)
    (hhβ : h < β) (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hd₁ : d₁ / s₁ = h) (hd₂ : d₂ / s₂ = h + δ) (hq₁ : |q₁| = r * s₁) (hδ0 : 0 ≤ δ)
    (hδ : δ < r / Real.sqrt (2 * Real.pi) *
      (1 - Real.sqrt (2 * Real.pi) * (h / 4 + (1 + h) ^ 2 * r) * r)) :
    ∫ ξ, Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin d₂ s₂ 0 ξ)) ∂stdN -
      Psi β (min (d₁ / s₁) (d₂ / s₂)) < 0 := by
  have hr1 : r < 1 := by linarith
  obtain ⟨htied, -⟩ := jensen_drag_tied (d₂ := h) (s₂ := 1) hβ hhβ hr0 hr1 hs₁ one_pos hd₁
    (div_one h) hq₁
  have hexp := jensen_drag_expansion hβ hh0 hr0 hr
  rw [← htied] at hexp
  have hupper := (abs_le.mp hexp).2
  have hpt : ∀ ξ : ℝ, Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin d₂ s₂ 0 ξ)) ≤
      Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin h 1 0 ξ)) + δ / β := by
    intro ξ
    rw [postMargin_zero hs₂, postMargin_zero one_pos, hd₂, div_one]
    exact Psi_min_add_le hβ _ _ hδ0
  have hI1 : Integrable (fun ξ => Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin d₂ s₂ 0 ξ)))
      stdN := by
    simp_rw [postMargin_zero hs₂]
    exact integrable_Psi_min β d₁ s₁ q₁ _
  have hI2 : Integrable (fun ξ => Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin h 1 0 ξ)))
      stdN := by
    simp_rw [postMargin_zero (d := h) one_pos]
    exact integrable_Psi_min β d₁ s₁ q₁ _
  have hI3 : Integrable (fun ξ => Psi β (min (postMargin d₁ s₁ q₁ ξ) (postMargin h 1 0 ξ)) +
      δ / β) stdN := hI2.add (integrable_const (δ / β))
  have hmono := integral_mono hI1 hI3 hpt
  rw [integral_add hI2 (integrable_const _)] at hmono
  simp only [integral_const, probReal_univ, one_smul] at hmono
  rw [hd₁, hd₂, min_eq_left (by linarith)]
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hδ' : δ < r * (1 / Real.sqrt (2 * Real.pi)) - h * r ^ 2 / 4 - (1 + h) ^ 2 * r ^ 3 := by
    have e : r / Real.sqrt (2 * Real.pi) *
        (1 - Real.sqrt (2 * Real.pi) * (h / 4 + (1 + h) ^ 2 * r) * r) =
        r * (1 / Real.sqrt (2 * Real.pi)) - h * r ^ 2 / 4 - (1 + h) ^ 2 * r ^ 3 := by
      field_simp
      ring
    rw [e] at hδ
    exact hδ
  have hdiv : δ / β < (r * (1 / Real.sqrt (2 * Real.pi)) - h * r ^ 2 / 4 -
      (1 + h) ^ 2 * r ^ 3) / β := div_lt_div_of_pos_right hδ' hβ
  have e2 : (r * (1 / Real.sqrt (2 * Real.pi)) - h * r ^ 2 / 4 - (1 + h) ^ 2 * r ^ 3) / β =
      -(-r * (1 / Real.sqrt (2 * Real.pi)) / β + h * r ^ 2 / (4 * β)) -
        (1 + h) ^ 2 / β * r ^ 3 := by
    field_simp
    ring
  rw [e2] at hdiv
  linarith

/-- The threshold in `jensen_drag_near_tied` is strictly positive for small `r` (so the
theorem covers a nonempty range of gaps `δ`, including `δ = 0`). -/
lemma near_tied_threshold_pos {h r : ℝ} (hr0 : 0 < r)
    (hsmall : Real.sqrt (2 * Real.pi) * (h / 4 + (1 + h) ^ 2 * r) * r < 1) :
    0 < r / Real.sqrt (2 * Real.pi) *
      (1 - Real.sqrt (2 * Real.pi) * (h / 4 + (1 + h) ^ 2 * r) * r) :=
  mul_pos (div_pos hr0 (Real.sqrt_pos.mpr (by positivity))) (by linarith)

end NearTied

/-! ## `thm:adaptive-smooth-cd`(a): the Taylor expansion `eq:smooth-lse-taylor` -/

section Taylor

/-- `1 + y²/2 + y⁴/24 ≤ cosh y` (partial sum of the series with nonnegative terms). -/
lemma cosh_ge_quartic (y : ℝ) : 1 + y ^ 2 / 2 + y ^ 4 / 24 ≤ Real.cosh y := by
  have h := Real.hasSum_cosh y
  have h2 := sum_le_hasSum (Finset.range 3) (fun n _ => by
    have : (0 : ℝ) ≤ y ^ (2 * n) := by rw [pow_mul]; positivity
    positivity) h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

lemma sub_sq_le_one_sub_inv {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
  have hpos : 0 < 1 + t := by linarith
  have hmul : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ hpos.ne'
  have hu : (1 + t)⁻¹ ≤ 1 - t + t ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hpos
    rw [hmul]
    nlinarith [pow_nonneg ht 3]
  linarith

/-- `y²/2 - y⁴/4 ≤ log cosh y ≤ y²/2`. -/
lemma log_cosh_bounds (y : ℝ) :
    y ^ 2 / 2 - y ^ 4 / 4 ≤ Real.log (Real.cosh y) ∧ Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by
  constructor
  · have h1 : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
      have h0 := cosh_ge_quartic y
      have : 0 ≤ y ^ 4 / 24 := by positivity
      linarith
    have ht : 0 ≤ y ^ 2 / 2 := by positivity
    have hpos : 0 < 1 + y ^ 2 / 2 := by linarith
    have h2 := Real.log_le_log hpos h1
    have h3 := Real.one_sub_inv_le_log_of_pos hpos
    have h4 := sub_sq_le_one_sub_inv ht
    have e : (y ^ 2 / 2) ^ 2 = y ^ 4 / 4 := by ring
    rw [e] at h4
    linarith
  · have h := Real.cosh_le_exp_half_sq y
    have := Real.log_le_log (Real.cosh_pos y) h
    rwa [Real.log_exp] at this

/-! ### Gaussian moments -/

lemma cosh_eq_exp_mul (x : ℝ) : Real.cosh x = (Real.exp (1 * x) + Real.exp (-1 * x)) / 2 := by
  rw [Real.cosh_eq]
  simp

lemma integrable_exp_mul_stdN (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t * x)) stdN :=
  integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t

lemma integral_exp_mul_stdN (t : ℝ) : ∫ x, Real.exp (t * x) ∂stdN = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf, stdN] using h

lemma integrable_cosh_stdN : Integrable (fun x : ℝ => Real.cosh x) stdN := by
  simp_rw [cosh_eq_exp_mul]
  exact ((integrable_exp_mul_stdN 1).add (integrable_exp_mul_stdN (-1))).div_const 2

lemma integral_cosh_stdN : ∫ x, Real.cosh x ∂stdN = Real.exp (1 / 2) := by
  simp_rw [cosh_eq_exp_mul]
  rw [integral_div, integral_add (integrable_exp_mul_stdN 1) (integrable_exp_mul_stdN (-1)),
    integral_exp_mul_stdN, integral_exp_mul_stdN]
  norm_num

lemma integrable_sq_stdN : Integrable (fun x : ℝ => x ^ 2) stdN := by
  refine Integrable.mono' (integrable_cosh_stdN.const_mul 2)
    (continuous_pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have h0 := cosh_ge_quartic x
  have : 0 ≤ x ^ 4 / 24 := by positivity
  linarith

lemma integrable_pow_four_stdN : Integrable (fun x : ℝ => x ^ 4) stdN := by
  refine Integrable.mono' (integrable_cosh_stdN.const_mul 24)
    (continuous_pow 4).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h0 := cosh_ge_quartic x
  have : 0 ≤ x ^ 2 / 2 := by positivity
  linarith

/-- `E ξ² = 1`. -/
lemma integral_sq_stdN : ∫ x, x ^ 2 ∂stdN = 1 := by
  have hv : variance (fun x : ℝ => x) (gaussianReal 0 1) = ∫ x, x ^ 2 ∂(gaussianReal 0 1) :=
    variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal
  unfold stdN
  rw [← hv, variance_fun_id_gaussianReal]
  simp

lemma exp_half_le : Real.exp (1 / 2) ≤ 33 / 20 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 : Real.exp 1 < 27225 / 10000 := Real.exp_one_lt_d9.trans (by norm_num)
  by_contra hc
  push Not at hc
  nlinarith [Real.exp_pos (1 / 2)]

/-- `E ξ⁴ ≤ 18/5` (the exact value is `3`; this bound, obtained from
`ξ⁴/24 ≤ cosh ξ - 1 - ξ²/2` and `E cosh ξ = e^{1/2}`, suffices for the remainder). -/
lemma integral_pow_four_stdN_le : ∫ x, x ^ 4 ∂stdN ≤ 18 / 5 := by
  have hpt : ∀ x : ℝ, x ^ 4 ≤ 24 * Real.cosh x - 24 - 12 * x ^ 2 := fun x => by
    linarith [cosh_ge_quartic x]
  have hI1 : Integrable (fun x : ℝ => 24 * Real.cosh x - 24) stdN :=
    (integrable_cosh_stdN.const_mul 24).sub (integrable_const _)
  have hI : Integrable (fun x : ℝ => 24 * Real.cosh x - 24 - 12 * x ^ 2) stdN :=
    hI1.sub (integrable_sq_stdN.const_mul 12)
  have h := integral_mono integrable_pow_four_stdN hI hpt
  have i0 : ∫ _x : ℝ, (24 : ℝ) ∂stdN = 24 := by simp
  rw [integral_sub hI1 (integrable_sq_stdN.const_mul 12),
    integral_sub (integrable_cosh_stdN.const_mul 24) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_cosh_stdN, integral_sq_stdN, i0] at h
  linarith [exp_half_le]

/-! ### The two-challenger smooth margin -/

/-- Two-challenger log-sum-exp margin: `H^{(κ)}(a, b) = b + f(a - b)` with
`f(u) = -κ log ((1 + e^{-u/κ})/2) = u/2 - κ log cosh (u/(2κ))`. -/
lemma lse_pair {κ : ℝ} (hκ : 0 < κ) (a b : ℝ) :
    lseMargin κ ![a, b] =
      b + (a - b) / 2 - κ * Real.log (Real.cosh ((a - b) / (2 * κ))) := by
  have hc : 0 < Real.cosh ((a - b) / (2 * κ)) := Real.cosh_pos _
  have e1 : Real.exp (-a / κ) =
      Real.exp (-b / κ - (a - b) / (2 * κ)) * Real.exp (-((a - b) / (2 * κ))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-b / κ) =
      Real.exp (-b / κ - (a - b) / (2 * κ)) * Real.exp ((a - b) / (2 * κ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e : 1 / ((Fintype.card (Fin 2) : ℕ) : ℝ) *
      ∑ z, Real.exp (-(![a, b] : Fin 2 → ℝ) z / κ) =
      Real.exp (-b / κ - (a - b) / (2 * κ)) * Real.cosh ((a - b) / (2 * κ)) := by
    rw [Real.cosh_eq, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e1, e2]
    push_cast
    ring
  unfold lseMargin
  rw [e, Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  field_simp
  ring

/-- Gaussian expectation of `f(A - b ξ)`, `f(u) = u/2 - κ log cosh (u/(2κ))`, to second
order with an explicit fourth-order remainder. -/
lemma lse_quad_integral {κ : ℝ} (hκ : 0 < κ) (A b : ℝ) :
    A / 2 - (A ^ 2 + b ^ 2) / (8 * κ) ≤
        ∫ ξ, ((A - b * ξ) / 2 - κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) ∂stdN ∧
      ∫ ξ, ((A - b * ξ) / 2 - κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) ∂stdN ≤
        A / 2 - (A ^ 2 + b ^ 2) / (8 * κ) + (A ^ 4 + 18 / 5 * b ^ 4) / (8 * κ ^ 3) := by
  have hR : ∀ ξ : ℝ,
      0 ≤ (A - b * ξ) ^ 2 / (8 * κ) - κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ))) ∧
      (A - b * ξ) ^ 2 / (8 * κ) - κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ))) ≤
        (A ^ 4 + b ^ 4 * ξ ^ 4) / (8 * κ ^ 3) := by
    intro ξ
    obtain ⟨hl, hu⟩ := log_cosh_bounds ((A - b * ξ) / (2 * κ))
    have e1 : κ * (((A - b * ξ) / (2 * κ)) ^ 2 / 2) = (A - b * ξ) ^ 2 / (8 * κ) := by
      field_simp
      ring
    have e2 : κ * (((A - b * ξ) / (2 * κ)) ^ 4 / 4) = (A - b * ξ) ^ 4 / 8 / (8 * κ ^ 3) := by
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_left hu hκ.le
    have h2 := mul_le_mul_of_nonneg_left hl hκ.le
    rw [mul_sub, e1, e2] at h2
    rw [e1] at h1
    have h3 : (A - b * ξ) ^ 4 / 8 / (8 * κ ^ 3) ≤ (A ^ 4 + b ^ 4 * ξ ^ 4) / (8 * κ ^ 3) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg ((A + b * ξ) ^ 2), sq_nonneg (A ^ 2 - (b * ξ) ^ 2)]
    constructor <;> linarith
  have hGeq : (fun ξ : ℝ => (A - b * ξ) / 2 -
        κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) =
      fun ξ => ((A / 2 - A ^ 2 / (8 * κ)) + (-(b / 2) + A * b / (4 * κ)) * ξ +
          (-(b ^ 2 / (8 * κ))) * ξ ^ 2) +
        ((A - b * ξ) ^ 2 / (8 * κ) - κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) := by
    funext ξ
    ring
  have hP01 : Integrable (fun ξ : ℝ => (A / 2 - A ^ 2 / (8 * κ)) +
      (-(b / 2) + A * b / (4 * κ)) * ξ) stdN :=
    (integrable_const _).add (integrable_id_stdN.const_mul _)
  have hP2 : Integrable (fun ξ : ℝ => (-(b ^ 2 / (8 * κ))) * ξ ^ 2) stdN :=
    integrable_sq_stdN.const_mul _
  have hP : Integrable (fun ξ : ℝ => (A / 2 - A ^ 2 / (8 * κ)) +
      (-(b / 2) + A * b / (4 * κ)) * ξ + (-(b ^ 2 / (8 * κ))) * ξ ^ 2) stdN := hP01.add hP2
  have hU : Integrable (fun ξ : ℝ => (A ^ 4 + b ^ 4 * ξ ^ 4) / (8 * κ ^ 3)) stdN :=
    ((integrable_const _).add (integrable_pow_four_stdN.const_mul _)).div_const _
  have hcont : Continuous (fun ξ : ℝ => (A - b * ξ) ^ 2 / (8 * κ) -
      κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) := by
    have hlin : Continuous (fun ξ : ℝ => A - b * ξ) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    refine Continuous.sub ((hlin.pow 2).div_const _) (continuous_const.mul ?_)
    exact (Real.continuous_cosh.comp (hlin.div_const _)).log (fun ξ => (Real.cosh_pos _).ne')
  have hRint : Integrable (fun ξ : ℝ => (A - b * ξ) ^ 2 / (8 * κ) -
      κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) stdN := by
    refine Integrable.mono' hU hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hR ξ).1]
    exact (hR ξ).2
  have i0 : ∀ c : ℝ, ∫ _x : ℝ, c ∂stdN = c := fun c => by simp
  have hPval : ∫ ξ, ((A / 2 - A ^ 2 / (8 * κ)) + (-(b / 2) + A * b / (4 * κ)) * ξ +
      (-(b ^ 2 / (8 * κ))) * ξ ^ 2) ∂stdN = A / 2 - (A ^ 2 + b ^ 2) / (8 * κ) := by
    rw [integral_add hP01 hP2, integral_add (integrable_const _)
      (integrable_id_stdN.const_mul _), integral_const_mul, integral_const_mul,
      integral_id_stdN, integral_sq_stdN, i0]
    ring
  have hUval : ∫ ξ, (A ^ 4 + b ^ 4 * ξ ^ 4) / (8 * κ ^ 3) ∂stdN ≤
      (A ^ 4 + 18 / 5 * b ^ 4) / (8 * κ ^ 3) := by
    rw [integral_div, integral_add (integrable_const _)
      (integrable_pow_four_stdN.const_mul _), integral_const_mul, i0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hb : 0 ≤ b ^ 4 := by positivity
    nlinarith [integral_pow_four_stdN_le]
  have hR0 : 0 ≤ ∫ ξ, ((A - b * ξ) ^ 2 / (8 * κ) -
      κ * Real.log (Real.cosh ((A - b * ξ) / (2 * κ)))) ∂stdN :=
    integral_nonneg (fun ξ => (hR ξ).1)
  have hR1 := integral_mono hRint hU (fun ξ => (hR ξ).2)
  rw [hGeq, integral_add hP hRint, hPval]
  constructor <;> linarith

/-- Algebraic core of `eq:smooth-lse-taylor` (`a = r²`, `v = 1/√(1 - r²) - 1`,
`b2 = r²/(1 - r²)`). -/
lemma taylor_alg {h κ a v b2 I : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    (hv0 : a / 2 ≤ v) (hv1 : v ≤ a / 2 + 2 * a ^ 2) (hb2 : b2 * (1 - a) = a)
    (hlo : h * v / 2 - ((h * v) ^ 2 + b2) / (8 * κ) ≤ I)
    (hup : I ≤ h * v / 2 - ((h * v) ^ 2 + b2) / (8 * κ) +
      ((h * v) ^ 4 + 18 / 5 * b2 ^ 2) / (8 * κ ^ 3)) :
    |I - 1 / 4 * (h - 1 / (2 * κ)) * a| ≤
      (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) * a ^ 2 := by
  have hva : v ≤ a := by nlinarith
  have hv0' : 0 ≤ v := by linarith
  have hX1a : 0 ≤ h * v / 2 - h * a / 4 := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hv0)]
  have hX1b : h * v / 2 - h * a / 4 ≤ h * a ^ 2 := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hv1)]
  have hb2nn : 0 ≤ b2 :=
    nonneg_of_mul_nonneg_left (by rw [hb2]; exact ha0) (by linarith)
  have hb2le : b2 ≤ 4 / 3 * a := by
    nlinarith [mul_nonneg hb2nn (by linarith : (0 : ℝ) ≤ 1 / 4 - a)]
  have hb2a : b2 - a = a * b2 := by linarith
  have hv2 : v ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hv0' hva 2
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hA2 : (h * v) ^ 2 ≤ h ^ 2 * a ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hv2 (sq_nonneg h)
  have hA4 : (h * v) ^ 4 ≤ h ^ 4 * a ^ 2 := by
    have e : (h * v) ^ 4 = h ^ 4 * (v ^ 2 * v ^ 2) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg v, sq_nonneg a]
  have hX2a : 0 ≤ (h * v) ^ 2 + b2 - a := by
    nlinarith [sq_nonneg (h * v), mul_nonneg ha0 hb2nn]
  have hX2b : (h * v) ^ 2 + b2 - a ≤ (h ^ 2 + 2) * a ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb2le ha0]
  have hb22 : b2 ^ 2 ≤ 16 / 9 * a ^ 2 := by nlinarith
  have hX3a : 0 ≤ (h * v) ^ 4 + 18 / 5 * b2 ^ 2 := by positivity
  have hX3b : (h * v) ^ 4 + 18 / 5 * b2 ^ 2 ≤ (h ^ 4 + 7) * a ^ 2 := by
    nlinarith [sq_nonneg a]
  have e1 : ((h * v) ^ 2 + b2 - a) / (8 * κ) ≤ (h ^ 2 + 2) * a ^ 2 / (8 * κ) :=
    div_le_div_of_nonneg_right hX2b (by positivity)
  have e1' : 0 ≤ ((h * v) ^ 2 + b2 - a) / (8 * κ) := div_nonneg hX2a (by positivity)
  have e2 : ((h * v) ^ 4 + 18 / 5 * b2 ^ 2) / (8 * κ ^ 3) ≤ (h ^ 4 + 7) * a ^ 2 / (8 * κ ^ 3) :=
    div_le_div_of_nonneg_right hX3b (by positivity)
  have e2' : 0 ≤ ((h * v) ^ 4 + 18 / 5 * b2 ^ 2) / (8 * κ ^ 3) :=
    div_nonneg hX3a (by positivity)
  have eid : h * v / 2 - ((h * v) ^ 2 + b2) / (8 * κ) =
      1 / 4 * (h - 1 / (2 * κ)) * a + (h * v / 2 - h * a / 4) -
        ((h * v) ^ 2 + b2 - a) / (8 * κ) := by
    field_simp
    ring
  have eC : (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) * a ^ 2 =
      h * a ^ 2 + (h ^ 2 + 2) * a ^ 2 / (8 * κ) + (h ^ 4 + 7) * a ^ 2 / (8 * κ ^ 3) := by
    ring
  rw [eC, abs_le]
  rw [eid] at hlo hup
  have hpos3 : 0 ≤ (h ^ 4 + 7) * a ^ 2 / (8 * κ ^ 3) := by positivity
  have hpos2 : 0 ≤ (h ^ 2 + 2) * a ^ 2 / (8 * κ) := by positivity
  have hpos1 : 0 ≤ h * a ^ 2 := by positivity
  constructor <;> linarith

/-- **Theorem `thm:adaptive-smooth-cd`(a), `eq:smooth-lse-taylor`: second-order expansion of
the smooth log-sum-exp margin on the tied-challenger configuration, with an explicit
remainder.**  Two challengers share the margin `H_t(z₁, w) = H_t(z₂, w) = h ≥ 0`
(`d_i / s_i = h`), the query has contrast correlation `r = |q₁| / s₁ ∈ (0, 1/2]` with `z₁`
and is orthogonal to `z₂`.  For every temperature `κ > 0`,

`| E_ξ [H^{(κ)}_{t+1}(x, ξ) - H^{(κ)}_t] - (1/4)(h - 1/(2κ)) r² |
    ≤ (h + (h² + 2)/(8κ) + (h⁴ + 7)/(8κ³)) r⁴`,

where `H^{(κ)}` is `NewMA.lseMargin` over the two challengers.  In particular there is no
first-order `O(r)` term.  This is the clause of `thm:adaptive-smooth-cd`(a) left open in
`NewMA` (which has `lse_bracket`, `lse_hasDerivAt`, `lse_contDiff`); the proof uses
`u²/2 - u⁴/4 ≤ log cosh u ≤ u²/2` and the Gaussian moments `E ξ = 0`, `E ξ² = 1`,
`E ξ⁴ ≤ 18/5`. -/
theorem smooth_lse_taylor {κ h r d₁ s₁ q₁ d₂ s₂ : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h)
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h) (hq₁ : |q₁| = r * s₁) :
    |∫ ξ, (lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
          lseMargin κ ![d₁ / s₁, d₂ / s₂]) ∂stdN -
        1 / 4 * (h - 1 / (2 * κ)) * r ^ 2| ≤
      (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) * r ^ 4 := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hra : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hw := sqrt_one_sub_sq_pos hr2
  have hwsq := sqrt_one_sub_sq_sq hr2
  obtain ⟨ρ, hq, hρ⟩ : ∃ ρ : ℝ, q₁ = ρ * s₁ ∧ ρ ^ 2 = r ^ 2 := by
    rcases signed_corr hr0 hs₁ hq₁ with h1 | h1
    · exact ⟨r, h1, rfl⟩
    · exact ⟨-r, h1, by ring⟩
  have hd₁' : d₁ = h * s₁ := by rw [← hd₁]; field_simp
  have e0 : lseMargin κ ![h, h] = h := by
    rw [lse_pair hκ]
    simp
  have hpt : ∀ ξ : ℝ, lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
      lseMargin κ ![d₁ / s₁, d₂ / s₂] =
      (h * (1 / Real.sqrt (1 - r ^ 2) - 1) - ρ / Real.sqrt (1 - r ^ 2) * ξ) / 2 -
        κ * Real.log (Real.cosh ((h * (1 / Real.sqrt (1 - r ^ 2) - 1) -
          ρ / Real.sqrt (1 - r ^ 2) * ξ) / (2 * κ))) := by
    intro ξ
    have e : (h - ρ * ξ) / Real.sqrt (1 - r ^ 2) - h =
        h * (1 / Real.sqrt (1 - r ^ 2) - 1) - ρ / Real.sqrt (1 - r ^ 2) * ξ := by
      field_simp
      ring
    rw [postMargin_zero hs₂, hd₂, hd₁, e0, hd₁', hq,
      postMargin_eq hs₁ (by rw [hρ]; exact hr2), hρ, lse_pair hκ, e]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  obtain ⟨hlo, hup⟩ := lse_quad_integral hκ (h * (1 / Real.sqrt (1 - r ^ 2) - 1))
    (ρ / Real.sqrt (1 - r ^ 2))
  have hb4 : (ρ / Real.sqrt (1 - r ^ 2)) ^ 4 = ((ρ / Real.sqrt (1 - r ^ 2)) ^ 2) ^ 2 := by
    ring
  rw [hb4] at hup
  have hb2 : (ρ / Real.sqrt (1 - r ^ 2)) ^ 2 * (1 - r ^ 2) = r ^ 2 := by
    rw [div_pow, hρ, hwsq]
    have : (1 : ℝ) - r ^ 2 ≠ 0 := by linarith
    field_simp
  have hv0 := inv_sqrt_sub_one_ge (sq_nonneg r) hr2
  have hv1 := inv_sqrt_sub_one_le (sq_nonneg r) (by linarith : r ^ 2 ≤ 3 / 4)
  have hfin := taylor_alg hκ hh (sq_nonneg r) hra hv0 hv1 hb2 hlo hup
  have e4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
  rw [e4]
  exact hfin

/-- **Theorem `thm:adaptive-smooth-cd`(a), positivity corollary (quantitative).**  In the
setting of `smooth_lse_taylor`, the expected change of the smooth margin is strictly
positive as soon as
`(h + (h² + 2)/(8κ) + (h⁴ + 7)/(8κ³)) r² < (1/4)(h - 1/(2κ))`
(which forces `h > 1/(2κ)`, i.e. `κ > 1/(2h)`). -/
theorem smooth_lse_pos {κ h r d₁ s₁ q₁ d₂ s₂ : ℝ} (hκ : 0 < κ) (hh : 0 ≤ h)
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hd₁ : d₁ / s₁ = h)
    (hd₂ : d₂ / s₂ = h) (hq₁ : |q₁| = r * s₁)
    (hsmall : (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3)) * r ^ 2 <
      1 / 4 * (h - 1 / (2 * κ))) :
    0 < ∫ ξ, (lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
        lseMargin κ ![d₁ / s₁, d₂ / s₂]) ∂stdN := by
  have h1 := (abs_le.mp (smooth_lse_taylor hκ hh hr0 hr hs₁ hs₂ hd₁ hd₂ hq₁)).1
  have h2 := mul_pos (pow_pos hr0 2) (sub_pos.mpr hsmall)
  nlinarith

/-- **Theorem `thm:adaptive-smooth-cd`(a), positivity corollary as stated:** if
`κ > 1/(2h)` (with `h > 0`), the expected change `eq:smooth-lse-taylor` of the smooth
log-sum-exp margin on the tied-challenger configuration is strictly positive for all
sufficiently small correlations `r > 0`. -/
theorem smooth_lse_pos_eventually {κ h : ℝ} (hκ : 0 < κ) (hh0 : 0 < h)
    (hκh : 1 / (2 * h) < κ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ d₁ s₁ q₁ d₂ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
      d₁ / s₁ = h → d₂ / s₂ = h → |q₁| = r * s₁ →
      0 < ∫ ξ, (lseMargin κ ![postMargin d₁ s₁ q₁ ξ, postMargin d₂ s₂ 0 ξ] -
        lseMargin κ ![d₁ / s₁, d₂ / s₂]) ∂stdN := by
  have hm : 0 < 1 / 4 * (h - 1 / (2 * κ)) := by
    have h1 : 1 / (2 * κ) < h := by
      rw [div_lt_iff₀ (by positivity)] at hκh ⊢
      nlinarith
    linarith
  have hC : 0 ≤ h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3) := by positivity
  refine ⟨min (1 / 2) (1 / 4 * (h - 1 / (2 * κ)) /
    (h + (h ^ 2 + 2) / (8 * κ) + (h ^ 4 + 7) / (8 * κ ^ 3) + 1)),
    lt_min (by norm_num) (div_pos hm (by linarith)), ?_⟩
  intro r hr0 hr d₁ s₁ q₁ d₂ s₂ hs₁ hs₂ hd₁ hd₂ hq₁
  have hr12 : r ≤ 1 / 2 := (hr.trans_le (min_le_left _ _)).le
  have hr2 := hr.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at hr2
  refine smooth_lse_pos hκ hh0.le hr0 hr12 hs₁ hs₂ hd₁ hd₂ hq₁ ?_
  have hrr : r ^ 2 ≤ r := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hrr hC]

end Taylor

end JointRootCert.CloseMA
