/-
New manuscript results, block V13b: information accounting in revealed decision-contrast
spaces (`v13-b-projector`, `v13-b-floor`, `v13-b-final-span`, `v13-b-termination`), raw-panel
cancellation (`prop:panel-confidence`, `thm:panel-complete`) and the projected determinant
gain (`thm:intrinsic-contrast-unified`).
-/
import JointRootCert.SelfNormalized

namespace JointRootCert.NewV13b

open Matrix Finset

set_option linter.unusedSectionVars false

/-! ### Contrast-space covariance geometry -/

section Geometry

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
  {k' : Type*} [Fintype k'] [DecidableEq k']

/-- `Σ_S(V) = Wᵀ V⁻¹ W`, the contrast covariance for a basis matrix `W` of `S = range W`. -/
noncomputable def sig (V : Matrix n n ℝ) (W : Matrix n k ℝ) : Matrix k k ℝ := Wᵀ * V⁻¹ * W

/-- `w_x = Wᵀ V⁻¹ φ_x`. -/
noncomputable def wvec (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) : k → ℝ :=
  Wᵀ *ᵥ (V⁻¹ *ᵥ φ)

/-- `η_S(x) = w_xᵀ Σ_S(V)⁻¹ w_x`. -/
noncomputable def eta (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) : ℝ :=
  wvec V W φ ⬝ᵥ (sig V W)⁻¹ *ᵥ wvec V W φ

/-- The contrast information increment `I_S(V, x) = log (det Σ_S(V) / det Σ_S(V⁺))` of
`eq. v13-b-rate`, for the actual update `V⁺ = V + φ φᵀ`.  For an empty index type (the zero
space) both determinants are `1` and the increment is `0`, matching the manuscript's
convention. -/
noncomputable def cinfo (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) : ℝ :=
  Real.log ((sig V W).det / (sig (V + vecMulVec φ φ) W).det)

/-- The contrast rate `J_S(V, x) = I_S(V, x) / c_x`. -/
noncomputable def crate (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) (c : ℝ) : ℝ :=
  cinfo V W φ / c

variable {V : Matrix n n ℝ} {lam : ℝ}

lemma qinv_pos (hV : Coercive V lam) (hlam : 0 < lam) {x : n → ℝ} (hx : x ≠ 0) :
    0 < qinv V x := by
  rw [hV.qinv_eq hlam]
  have hy : V⁻¹ *ᵥ x ≠ 0 := by
    intro h
    have := hV.mul_inv_mulVec hlam x
    rw [h, mulVec_zero] at this
    exact hx this.symm
  have h1 : 0 < (V⁻¹ *ᵥ x) ⬝ᵥ (V⁻¹ *ᵥ x) := by
    rcases (dotProduct_self_nonneg' (V⁻¹ *ᵥ x)).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_dotProduct_self_nonpos h.symm.le) hy
  exact (mul_pos hlam h1).trans_le (hV.coer _)

lemma sig_bilin (V : Matrix n n ℝ) (W : Matrix n k ℝ) (α β : k → ℝ) :
    α ⬝ᵥ sig V W *ᵥ β = (W *ᵥ α) ⬝ᵥ V⁻¹ *ᵥ (W *ᵥ β) := by
  unfold sig
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma wvec_dot (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) (α : k → ℝ) :
    α ⬝ᵥ wvec V W φ = (W *ᵥ α) ⬝ᵥ V⁻¹ *ᵥ φ := by
  unfold wvec
  rw [dotProduct_mulVec, vecMul_transpose]

lemma sig_symm (hV : Coercive V lam) (W : Matrix n k ℝ) : (sig V W)ᵀ = sig V W := by
  unfold sig
  rw [transpose_mul, transpose_mul, transpose_transpose, hV.inv_symm, Matrix.mul_assoc]

lemma sig_posDef (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) : (sig V W).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
  · show (sig V W)ᴴ = sig V W
    rw [conjTranspose_eq_transpose_of_trivial, sig_symm hV]
  · rw [star_trivial, sig_bilin]
    refine qinv_pos hV hlam (fun h => hx (hW ?_))
    rw [h, mulVec_zero]

lemma sig_det_pos (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) : 0 < (sig V W).det :=
  (sig_posDef hV hlam hW).det_pos

/-- Sherman--Morrison for the design update. -/
lemma inv_rank_one (hV : Coercive V lam) (hlam : 0 < lam) (φ : n → ℝ) :
    (V + vecMulVec φ φ)⁻¹ =
      V⁻¹ - (1 + qinv V φ)⁻¹ • vecMulVec (V⁻¹ *ᵥ φ) (V⁻¹ *ᵥ φ) := by
  have hν := hV.qinv_nonneg hlam φ
  have h1 : (1 + qinv V φ) ≠ 0 := by positivity
  apply Matrix.inv_eq_right_inv
  have hVi : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hV.isUnit_det hlam)
  have hu : φ ᵥ* V⁻¹ = V⁻¹ *ᵥ φ := by
    rw [← mulVec_transpose, hV.inv_symm]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hVi, Matrix.mul_smul, Matrix.mul_smul,
    mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, hu, hV.mul_inv_mulVec hlam]
  have hq : φ ⬝ᵥ V⁻¹ *ᵥ φ = qinv V φ := rfl
  rw [hq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, Pi.smul_apply]
  field_simp
  ring

/-- **Lemma `v13-b-projector`, first display**: `Σ_S(V⁺) = Σ_S(V) - w_x w_xᵀ / (1 + ν_x)`. -/
theorem sig_rank_one (hV : Coercive V lam) (hlam : 0 < lam) (W : Matrix n k ℝ) (φ : n → ℝ) :
    sig (V + vecMulVec φ φ) W =
      sig V W - (1 + qinv V φ)⁻¹ • vecMulVec (wvec V W φ) (wvec V W φ) := by
  unfold sig wvec
  rw [inv_rank_one hV hlam, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]


lemma row_mul_col (A : Matrix k k ℝ) (u v : k → ℝ) :
    (1 + replicateRow Unit v * A * replicateCol Unit u).det = 1 + v ⬝ᵥ A *ᵥ u := by
  rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc]
  simp [Matrix.mul_apply, dotProduct, mulVec]

/-- Determinant lemma on the contrast covariance:
`det Σ_S(V⁺) = det Σ_S(V) (1 - η_S / (1 + ν))`. -/
lemma sig_det_rank_one (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    (sig (V + vecMulVec φ φ) W).det =
      (sig V W).det * (1 - eta V W φ / (1 + qinv V φ)) := by
  rw [sig_rank_one hV hlam]
  have hunit : IsUnit (sig V W).det := (sig_det_pos hV hlam hW).ne'.isUnit
  have h1 : sig V W - (1 + qinv V φ)⁻¹ • vecMulVec (wvec V W φ) (wvec V W φ) =
      sig V W + replicateCol Unit (-((1 + qinv V φ)⁻¹ • wvec V W φ)) *
        replicateRow Unit (wvec V W φ) := by
    rw [← vecMulVec_eq Unit]
    ext i j
    simp [vecMulVec_apply, sub_eq_add_neg]
  rw [h1, det_add_replicateCol_mul_replicateRow hunit, row_mul_col]
  congr 1
  rw [mulVec_neg, mulVec_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  unfold eta
  ring

lemma sig_mul_inv_mulVec (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (x : k → ℝ) :
    sig V W *ᵥ ((sig V W)⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (sig_det_pos hV hlam hW).ne'.isUnit, one_mulVec]

lemma eta_eq_dot (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) :
    eta V W φ = (W *ᵥ ((sig V W)⁻¹ *ᵥ wvec V W φ)) ⬝ᵥ V⁻¹ *ᵥ φ := by
  rw [← wvec_dot, dotProduct_comm]
  rfl

lemma eta_eq_qinv (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    eta V W φ = qinv V (W *ᵥ ((sig V W)⁻¹ *ᵥ wvec V W φ)) := by
  unfold qinv
  rw [← sig_bilin, sig_mul_inv_mulVec hV hlam hW, dotProduct_comm]
  rfl

lemma eta_nonneg (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) : 0 ≤ eta V W φ := by
  rw [eta_eq_qinv hV hlam hW]
  exact hV.qinv_nonneg hlam _

/-- Cauchy--Schwarz in the `Σ_S` metric: for `u = W γ ∈ S`,
`(uᵀ V⁻¹ φ)² ≤ ‖u‖²_{V⁻¹} η_S(φ)`. -/
lemma dot_sq_le_eta (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) (γ : k → ℝ) :
    ((W *ᵥ γ) ⬝ᵥ V⁻¹ *ᵥ φ) ^ 2 ≤ qinv V (W *ᵥ γ) * eta V W φ := by
  have hcs := cauchy_schwarz_matrix (sig_symm hV W)
    (fun x => by rw [sig_bilin]; exact hV.qinv_nonneg hlam _) γ
    ((sig V W)⁻¹ *ᵥ wvec V W φ)
  rw [sig_mul_inv_mulVec hV hlam hW] at hcs
  have e1 : γ ⬝ᵥ wvec V W φ = (W *ᵥ γ) ⬝ᵥ V⁻¹ *ᵥ φ := wvec_dot V W φ γ
  have e2 : ((sig V W)⁻¹ *ᵥ wvec V W φ) ⬝ᵥ wvec V W φ = eta V W φ := dotProduct_comm _ _
  have e3 : γ ⬝ᵥ sig V W *ᵥ γ = qinv V (W *ᵥ γ) := sig_bilin V W γ γ
  rw [e1, e2, e3] at hcs
  exact hcs

lemma eta_le_nu (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) : eta V W φ ≤ qinv V φ := by
  have h : eta V W φ ^ 2 ≤ eta V W φ * qinv V φ := by
    have := hV.cauchy_schwarz_inv hlam (W *ᵥ ((sig V W)⁻¹ *ᵥ wvec V W φ)) φ
    rwa [← eta_eq_dot, ← eta_eq_qinv hV hlam hW] at this
  rcases (eta_nonneg hV hlam hW φ).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hV.qinv_nonneg hlam φ
  · exact le_of_mul_le_mul_left (by nlinarith) hpos

/-- Projection norms increase with the space: `S ⊆ S'` gives `η_S ≤ η_{S'}`. -/
lemma eta_mono (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) {W' : Matrix n k' ℝ}
    (hW' : Function.Injective W'.mulVec)
    (hSS : Set.range W.mulVec ⊆ Set.range W'.mulVec) (φ : n → ℝ) :
    eta V W φ ≤ eta V W' φ := by
  obtain ⟨γ, hγ⟩ := hSS ⟨(sig V W)⁻¹ *ᵥ wvec V W φ, rfl⟩
  have h : eta V W φ ^ 2 ≤ eta V W φ * eta V W' φ := by
    have := dot_sq_le_eta hV hlam hW' φ γ
    rwa [hγ, ← eta_eq_dot, ← eta_eq_qinv hV hlam hW] at this
  rcases (eta_nonneg hV hlam hW φ).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact eta_nonneg hV hlam hW' φ
  · exact le_of_mul_le_mul_left (by nlinarith) hpos

/-- **Lemma `v13-b-projector`, `eq. v13-b-rank-one`**:
`I_S(V, x) = log ((1 + ν_x) / (1 + ν_x - η_S(x)))`. -/
theorem cinfo_eq (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    cinfo V W φ = Real.log ((1 + qinv V φ) / (1 + qinv V φ - eta V W φ)) := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have hd := (sig_det_pos hV hlam hW).ne'
  have h1 : (1 + qinv V φ) ≠ 0 := by positivity
  have h2 : (1 + qinv V φ - eta V W φ) ≠ 0 := by
    have : 0 < 1 + qinv V φ - eta V W φ := by linarith
    exact this.ne'
  have e : 1 - eta V W φ / (1 + qinv V φ) = (1 + qinv V φ - eta V W φ) / (1 + qinv V φ) := by
    field_simp
  unfold cinfo
  rw [sig_det_rank_one hV hlam hW, e]
  congr 1
  field_simp

lemma cinfo_nonneg (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) : 0 ≤ cinfo V W φ := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have hη0 := eta_nonneg hV hlam hW φ
  rw [cinfo_eq hV hlam hW]
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma cinfo_mono_eta (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) {W' : Matrix n k' ℝ}
    (hW' : Function.Injective W'.mulVec) (φ : n → ℝ) (h : eta V W φ ≤ eta V W' φ) :
    cinfo V W φ ≤ cinfo V W' φ := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have hη' := eta_le_nu hV hlam hW' φ
  rw [cinfo_eq hV hlam hW, cinfo_eq hV hlam hW']
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- **Lemma `v13-b-projector`, `eq. v13-b-monotone`** (middle inequality): the increment is
monotone in the contrast space. -/
theorem cinfo_mono (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) {W' : Matrix n k' ℝ}
    (hW' : Function.Injective W'.mulVec)
    (hSS : Set.range W.mulVec ⊆ Set.range W'.mulVec) (φ : n → ℝ) :
    cinfo V W φ ≤ cinfo V W' φ :=
  cinfo_mono_eta hV hlam hW hW' φ (eta_mono hV hlam hW hW' hSS φ)

lemma cinfo_le_log (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    cinfo V W φ ≤ Real.log (1 + qinv V φ) := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have hη0 := eta_nonneg hV hlam hW φ
  rw [cinfo_eq hV hlam hW]
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `-log (1 - u) ≥ u`: the increment dominates `η_S / (1 + ν)`. -/
lemma cinfo_ge (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    eta V W φ / (1 + qinv V φ) ≤ cinfo V W φ := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have hη0 := eta_nonneg hV hlam hW φ
  rw [cinfo_eq hV hlam hW]
  have hpos : 0 < (1 + qinv V φ) / (1 + qinv V φ - eta V W φ) :=
    div_pos (by linarith) (by linarith)
  have h := Real.one_sub_inv_le_log_of_pos hpos
  refine le_trans (le_of_eq ?_) h
  rw [inv_div]
  have h1 : (1 + qinv V φ) ≠ 0 := by positivity
  field_simp
  ring

/-- **Lemma `v13-b-projector`, zero criterion**: the increment vanishes exactly when
`Wᵀ V⁻¹ φ_x = 0`. -/
theorem cinfo_eq_zero_iff (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    cinfo V W φ = 0 ↔ wvec V W φ = 0 := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have hη0 := eta_nonneg hV hlam hW φ
  constructor
  · intro h
    by_contra hw
    have hpos : 0 < eta V W φ := by
      have h := (sig_posDef hV hlam hW).inv.dotProduct_mulVec_pos hw
      rwa [star_trivial] at h
    have hge := cinfo_ge hV hlam hW φ
    have : 0 < eta V W φ / (1 + qinv V φ) := div_pos hpos (by linarith)
    linarith
  · intro h
    have h0 : eta V W φ = 0 := by
      unfold eta
      rw [h, zero_dotProduct]
    rw [cinfo_eq hV hlam hW, h0, sub_zero, div_self (by positivity), Real.log_one]

/-- **Lemma `v13-b-projector`, full space**: if `S = ℝ^d` (the columns of `W` span), then
`η_S = ν` and the increment equals `log (1 + ν_x)`. -/
theorem cinfo_full (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (hsurj : Function.Surjective W.mulVec) (φ : n → ℝ) :
    eta V W φ = qinv V φ ∧ cinfo V W φ = Real.log (1 + qinv V φ) := by
  have hν := hV.qinv_nonneg hlam φ
  have hη := eta_le_nu hV hlam hW φ
  have heq : eta V W φ = qinv V φ := by
    refine le_antisymm hη ?_
    obtain ⟨γ, hγ⟩ := hsurj φ
    have h := dot_sq_le_eta hV hlam hW φ γ
    rw [hγ] at h
    have h' : qinv V φ ^ 2 ≤ qinv V φ * eta V W φ := h
    rcases hν.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact eta_nonneg hV hlam hW φ
    · exact le_of_mul_le_mul_left (by nlinarith) hpos
  refine ⟨heq, ?_⟩
  rw [cinfo_eq hV hlam hW, heq]
  congr 1
  ring

/-- **Lemma `v13-b-projector`** (actual-update identity and monotonicity in the contrast
space), all clauses.  `V ≻ 0` symmetric (`Coercive V lam`, `lam > 0`), `W` with independent
columns (`W.mulVec` injective), `S = range W`, update `V⁺ = V + φ φᵀ`:

1. `Σ_S(V⁺) = Σ_S(V) - w wᵀ / (1 + ν)`;
2. `0 ≤ η_S ≤ ν`;
3. `I_S(V, x) = log ((1 + ν) / (1 + ν - η_S))`;
4. the increment only depends on `S`: another basis `W'` of the same space (possibly indexed
   by another type) gives the same increment;
5. it vanishes exactly when `Wᵀ V⁻¹ φ = 0`;
6. for `S ⊆ S'`, `0 ≤ I_S ≤ I_{S'} ≤ log (1 + ν)`;
7. for `S = ℝ^d` the last inequality is an equality.

For an empty index type (`k = 0`) all determinants are `1`, so `cinfo = 0` by definition
(`cinfo_of_isEmpty`) and the same assertions hold (the manuscript's zero-space convention). -/
theorem v13_b_projector (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    sig (V + vecMulVec φ φ) W =
        sig V W - (1 + qinv V φ)⁻¹ • vecMulVec (wvec V W φ) (wvec V W φ) ∧
    (0 ≤ eta V W φ ∧ eta V W φ ≤ qinv V φ) ∧
    cinfo V W φ = Real.log ((1 + qinv V φ) / (1 + qinv V φ - eta V W φ)) ∧
    (∀ W' : Matrix n k' ℝ, Function.Injective W'.mulVec →
      Set.range W'.mulVec = Set.range W.mulVec → cinfo V W' φ = cinfo V W φ) ∧
    (cinfo V W φ = 0 ↔ Wᵀ *ᵥ (V⁻¹ *ᵥ φ) = 0) ∧
    (∀ W' : Matrix n k' ℝ, Function.Injective W'.mulVec →
      Set.range W.mulVec ⊆ Set.range W'.mulVec →
      0 ≤ cinfo V W φ ∧ cinfo V W φ ≤ cinfo V W' φ ∧
        cinfo V W' φ ≤ Real.log (1 + qinv V φ)) ∧
    (Function.Surjective W.mulVec → cinfo V W φ = Real.log (1 + qinv V φ)) :=
  ⟨sig_rank_one hV hlam W φ, ⟨eta_nonneg hV hlam hW φ, eta_le_nu hV hlam hW φ⟩,
    cinfo_eq hV hlam hW φ,
    fun _ hW' hr => le_antisymm (cinfo_mono hV hlam hW' hW hr.le φ)
      (cinfo_mono hV hlam hW hW' hr.ge φ),
    cinfo_eq_zero_iff hV hlam hW φ,
    fun _ hW' hSS => ⟨cinfo_nonneg hV hlam hW φ, cinfo_mono hV hlam hW hW' hSS φ,
      cinfo_le_log hV hlam hW' φ⟩,
    fun hs => (cinfo_full hV hlam hW hs φ).2⟩

/-- The zero-space convention of `eq. v13-b-rate` is automatic: for an empty index type the
increment is `0`. -/
lemma cinfo_of_isEmpty [IsEmpty k] (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) :
    cinfo V W φ = 0 := by
  unfold cinfo
  rw [det_isEmpty, det_isEmpty, div_one, Real.log_one]

/-! ### `v13-b-floor`: a positive contrast rate at every active terminal -/

/-- **Lemma `v13-b-floor`, first claim**: if the active-terminal contrast
`g = φ_z - φ_y` lies in `S_t = range W`, then at least one of `x = y, z` has
`η_{S_t}(x) ≥ q / 4`, `q = gᵀ V⁻¹ g`. -/
theorem v13_b_floor_eta (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φy φz : n → ℝ)
    (hg : φz - φy ∈ Set.range W.mulVec) :
    qinv V (φz - φy) / 4 ≤ eta V W φy ∨ qinv V (φz - φy) / 4 ≤ eta V W φz := by
  obtain ⟨γ, hγ⟩ := hg
  have hy := dot_sq_le_eta hV hlam hW φy γ
  have hz := dot_sq_le_eta hV hlam hW φz γ
  rw [hγ] at hy hz
  have hq : (φz - φy) ⬝ᵥ V⁻¹ *ᵥ φz - (φz - φy) ⬝ᵥ V⁻¹ *ᵥ φy = qinv V (φz - φy) := by
    unfold qinv
    rw [mulVec_sub, dotProduct_sub]
  have hq0 := hV.qinv_nonneg hlam (φz - φy)
  have hηy := eta_nonneg hV hlam hW φy
  have hηz := eta_nonneg hV hlam hW φz
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hqpos : 0 < qinv V (φz - φy) := by linarith
  have h3 : ((φz - φy) ⬝ᵥ V⁻¹ *ᵥ φy) ^ 2 < qinv V (φz - φy) ^ 2 / 4 := by nlinarith
  have h4 : ((φz - φy) ⬝ᵥ V⁻¹ *ᵥ φz) ^ 2 < qinv V (φz - φy) ^ 2 / 4 := by nlinarith
  nlinarith [sq_nonneg ((φz - φy) ⬝ᵥ V⁻¹ *ᵥ φz + (φz - φy) ⬝ᵥ V⁻¹ *ᵥ φy)]

/-- **Lemma `v13-b-floor`** (`eq. v13-b-floor-value`).  At an active terminal
(`b_t ‖g‖_{V⁻¹} > a_*`, `g = φ_z - φ_y ∈ S_t`), with `c_max,t`, `ν_max,t` upper bounds of
the costs and leverages of the available terminals (in particular of `y`, `z`; the maxima
over the available terminals are such bounds), at least one of the two available queries
`x = y, z` has contrast rate
`J_{S_t}(V, x) > T_t = a_*² / (4 b_t² c_max,t (1 + ν_max,t))`. -/
theorem v13_b_floor (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φy φz : n → ℝ)
    (hg : φz - φy ∈ Set.range W.mulVec) {a b cy cz cmax νmax : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hact : a < b * Real.sqrt (qinv V (φz - φy)))
    (hcy : 0 < cy) (hcz : 0 < cz) (hcy' : cy ≤ cmax) (hcz' : cz ≤ cmax)
    (hνy : qinv V φy ≤ νmax) (hνz : qinv V φz ≤ νmax) :
    a ^ 2 / (4 * b ^ 2 * cmax * (1 + νmax)) < crate V W φy cy ∨
      a ^ 2 / (4 * b ^ 2 * cmax * (1 + νmax)) < crate V W φz cz := by
  have hq0 := hV.qinv_nonneg hlam (φz - φy)
  have hq : a ^ 2 < b ^ 2 * qinv V (φz - φy) := by
    have h1 : a ^ 2 < (b * Real.sqrt (qinv V (φz - φy))) ^ 2 :=
      pow_lt_pow_left₀ hact ha.le two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hq0] at h1
  have key : ∀ (φ : n → ℝ) (c : ℝ), 0 < c → c ≤ cmax → qinv V φ ≤ νmax →
      qinv V (φz - φy) / 4 ≤ eta V W φ →
      a ^ 2 / (4 * b ^ 2 * cmax * (1 + νmax)) < crate V W φ c := by
    intro φ c hc hc' hν hη
    have hν0 := hV.qinv_nonneg hlam φ
    have hcm : 0 < cmax := hc.trans_le hc'
    have hge := cinfo_ge hV hlam hW φ
    have h1 : qinv V (φz - φy) / 4 / (1 + νmax) ≤ cinfo V W φ := by
      refine le_trans ?_ hge
      exact div_le_div₀ (eta_nonneg hV hlam hW φ) hη (by linarith) (by linarith)
    have h2 : qinv V (φz - φy) / 4 / (1 + νmax) / cmax ≤ crate V W φ c := by
      unfold crate
      exact div_le_div₀ (cinfo_nonneg hV hlam hW φ) h1 hc hc'
    refine lt_of_lt_of_le ?_ h2
    have hν1 : (0 : ℝ) < 1 + νmax := by linarith
    have hden : 0 < 4 * b ^ 2 * cmax * (1 + νmax) := by positivity
    rw [div_div, div_div, div_lt_div_iff₀ hden (by positivity)]
    nlinarith [mul_pos hcm hν1]
  rcases v13_b_floor_eta hV hlam hW φy φz hg with h | h
  · exact Or.inl (key φy cy hcy hcy' hνy h)
  · exact Or.inr (key φz cz hcz hcz' hνz h)

end Geometry

/-! ### `v13-b-final-span`: one final-span telescope for adaptively changing spaces -/

section FinalSpan

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
  {V0 : Matrix n n ℝ} {lam : ℝ}

/-- The precision matrix after `t` measurements with features `φ 0, …, φ (t-1)`:
`V_t = V_0 + ∑_{s<t} φ_s φ_sᵀ` (expansions do not change it). -/
noncomputable def dsg (V0 : Matrix n n ℝ) (φ : ℕ → n → ℝ) (t : ℕ) : Matrix n n ℝ :=
  V0 + ∑ s ∈ range t, vecMulVec (φ s) (φ s)

lemma dsg_zero (V0 : Matrix n n ℝ) (φ : ℕ → n → ℝ) : dsg V0 φ 0 = V0 := by
  simp [dsg]

lemma dsg_succ (V0 : Matrix n n ℝ) (φ : ℕ → n → ℝ) (t : ℕ) :
    dsg V0 φ (t + 1) = dsg V0 φ t + vecMulVec (φ t) (φ t) := by
  unfold dsg
  rw [sum_range_succ, add_assoc]

lemma dsg_coercive (hV0 : Coercive V0 lam) (φ : ℕ → n → ℝ) : ∀ t, Coercive (dsg V0 φ t) lam
  | 0 => by rw [dsg_zero]; exact hV0
  | t + 1 => by rw [dsg_succ]; exact (dsg_coercive hV0 φ t).rank_one _

/-- With one fixed basis `W` the actual-update increments telescope. -/
lemma sum_cinfo_telescope (hV0 : Coercive V0 lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : ℕ → n → ℝ) (N : ℕ) :
    ∑ j ∈ range N, cinfo (dsg V0 φ j) W (φ j) =
      Real.log ((sig V0 W).det / (sig (dsg V0 φ N) W).det) := by
  induction N with
  | zero => rw [sum_range_zero, dsg_zero, div_self (sig_det_pos hV0 hlam hW).ne', Real.log_one]
  | succ N ih =>
    have ha := sig_det_pos hV0 hlam hW
    have hb := sig_det_pos (dsg_coercive hV0 φ N) hlam hW
    have hc := sig_det_pos (dsg_coercive hV0 φ (N + 1)) hlam hW
    rw [sum_range_succ, ih]
    unfold cinfo
    rw [← dsg_succ, ← Real.log_mul (div_pos ha hb).ne' (div_pos hb hc).ne']
    congr 1
    field_simp

/-- Adding a positive semidefinite matrix (a sum of rank-one terms) to the precision can only
decrease `det Σ_S`. -/
lemma sig_det_add_sum_le (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) :
    ∀ (m : ℕ) (v : Fin m → n → ℝ) (V : Matrix n n ℝ), Coercive V lam →
      Coercive (V + ∑ i, vecMulVec (v i) (v i)) lam ∧
      (sig (V + ∑ i, vecMulVec (v i) (v i)) W).det ≤ (sig V W).det := by
  intro m
  induction m with
  | zero =>
    intro v V hV
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨hV, le_rfl⟩
  | succ m ih =>
    intro v V hV
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    obtain ⟨hc, hd⟩ := ih (fun i => v i.castSucc) V hV
    refine ⟨hc.rank_one _, le_trans ?_ hd⟩
    rw [sig_det_rank_one hc hlam hW]
    have h1 := eta_nonneg hc hlam hW (v (Fin.last m))
    have h2 := hc.qinv_nonneg hlam (v (Fin.last m))
    refine mul_le_of_le_one_right (sig_det_pos hc hlam hW).le ?_
    rw [sub_le_self_iff]
    positivity

lemma sig_smul {V : Matrix n n ℝ} (hV : Coercive V lam) (hlam : 0 < lam) {c : ℝ} (hc : 0 < c)
    (W : Matrix n k ℝ) : sig (c • V) W = c⁻¹ • sig V W := by
  have hinv : (c • V)⁻¹ = c⁻¹ • V⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv _ (hV.isUnit_det hlam)]
  unfold sig
  rw [hinv, Matrix.mul_smul, Matrix.smul_mul]

lemma dot_sq_le (x y : n → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := cauchy_schwarz_matrix (M := (1 : Matrix n n ℝ)) (by simp)
    (fun z => by simpa using dotProduct_self_nonneg' z) x y
  simpa using this

lemma dsg_quad_le (V0 : Matrix n n ℝ) (φ : ℕ → n → ℝ) {Lsq : ℝ} (x : n → ℝ) :
    ∀ N : ℕ, (∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq) →
      x ⬝ᵥ dsg V0 φ N *ᵥ x ≤ x ⬝ᵥ V0 *ᵥ x + N * Lsq * (x ⬝ᵥ x) := by
  intro N
  induction N with
  | zero => intro _; simp [dsg_zero]
  | succ N ih =>
    intro hφ
    have h1 := ih (fun j hj => hφ j (Nat.lt_succ_of_lt hj))
    have h2 := dot_sq_le (φ N) x
    have h3 := hφ N (Nat.lt_succ_self N)
    have hx := dotProduct_self_nonneg' x
    rw [dsg_succ, add_mulVec, dotProduct_add, vecMulVec_self_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm x (φ N)]
    push_cast
    nlinarith

/-- `det Σ_S(V_N) ≥ (1 + N Λ)^{-k} det Σ_S(V_0)`, `Λ = L² / λ`. -/
lemma sig_det_ge (hV0 : Coercive V0 lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : ℕ → n → ℝ) {Lsq : ℝ} (hL : 0 ≤ Lsq) (N : ℕ)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq) :
    ((1 + N * Lsq / lam)⁻¹) ^ Fintype.card k * (sig V0 W).det ≤
      (sig (dsg V0 φ N) W).det := by
  have hc : 0 < 1 + N * Lsq / lam := by positivity
  have hN := dsg_coercive hV0 φ N
  have hD : ((1 + N * Lsq / lam) • V0 - dsg V0 φ N).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · show ((1 + N * Lsq / lam) • V0 - dsg V0 φ N)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, hV0.symm,
        hN.symm]
    · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 := dsg_quad_le V0 φ x N hφ
      have h2 := hV0.coer x
      have hx := dotProduct_self_nonneg' x
      have h3 : N * Lsq * (x ⬝ᵥ x) ≤ N * Lsq / lam * (x ⬝ᵥ V0 *ᵥ x) := by
        have : N * Lsq * (x ⬝ᵥ x) = N * Lsq / lam * (lam * (x ⬝ᵥ x)) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hD
  simp only [star_trivial] at hv
  have hmono := (sig_det_add_sum_le hlam hW m v (dsg V0 φ N) hN).2
  rw [← hv, add_sub_cancel, sig_smul hV0 hlam hc, det_smul] at hmono
  exact hmono

/-- Second inequality of `eq. v13-b-union-bound`:
`log (det Σ_*(V_0) / det Σ_*(V_n)) ≤ k_* log (1 + n Λ)`. -/
lemma log_det_ratio_le (hV0 : Coercive V0 lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : ℕ → n → ℝ) {Lsq : ℝ} (hL : 0 ≤ Lsq) (N : ℕ)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq) :
    Real.log ((sig V0 W).det / (sig (dsg V0 φ N) W).det) ≤
      Fintype.card k * Real.log (1 + N * Lsq / lam) := by
  have hc : 0 < 1 + N * Lsq / lam := by positivity
  have ha := sig_det_pos hV0 hlam hW
  have hb := sig_det_pos (dsg_coercive hV0 φ N) hlam hW
  have hge := sig_det_ge hV0 hlam hW φ hL N hφ
  rw [← Real.log_pow]
  refine Real.log_le_log (div_pos ha hb) ?_
  rw [div_le_iff₀ hb]
  have hck : 0 < (1 + N * Lsq / lam) ^ Fintype.card k := pow_pos hc _
  calc (sig V0 W).det
      = (1 + N * Lsq / lam) ^ Fintype.card k *
          (((1 + N * Lsq / lam)⁻¹) ^ Fintype.card k * (sig V0 W).det) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
    _ ≤ (1 + N * Lsq / lam) ^ Fintype.card k * (sig (dsg V0 φ N) W).det :=
        mul_le_mul_of_nonneg_left hge hck.le

lemma card_le_of_injective_mulVec {W : Matrix n k ℝ} (hW : Function.Injective W.mulVec) :
    Fintype.card k ≤ Fintype.card n := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := W.mulVecLin)
    (by rw [Matrix.coe_mulVecLin]; exact hW)
  simpa using h

/-- **Theorem `v13-b-final-span`** (pathwise accounting for adaptively changing contrast
spaces).  Fix a run prefix with `N` post-initialization measurements, features `φ_j`
(`‖φ_j‖² ≤ L²`), `V_0 ⪰ λ I`, and precision matrices `V_j = dsg V0 φ j`.  Let `F` be the set
of measurement indices that are first queries of their blocks; at `j ∈ F` the protocol used
a contrast space `S_j = range (W j)` (bases of arbitrary, varying dimensions `r j`; no
nesting is assumed).  Let `W_*` be any basis of a space containing every `S_j` (in
particular of their span `S_*`), with `k_* = card k` columns.  Then

* the sum of the first-query contrast increments is at most
  `log (det Σ_*(V_0) / det Σ_*(V_N))`;
* this is at most `k_* log (1 + N Λ)`, `Λ = L² / λ`;
* `k_* ≤ d`;
* if `k_* = 0`, all local contrast increments are zero. -/
theorem v13_b_final_span (hV0 : Coercive V0 lam) (hlam : 0 < lam) {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec)
    (F : Finset ℕ) (hF : F ⊆ range N) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j ∈ F, Function.Injective (W j).mulVec)
    (hsub : ∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) :
    ∑ j ∈ F, cinfo (dsg V0 φ j) (W j) (φ j) ≤
        Real.log ((sig V0 Ws).det / (sig (dsg V0 φ N) Ws).det) ∧
    Real.log ((sig V0 Ws).det / (sig (dsg V0 φ N) Ws).det) ≤
        Fintype.card k * Real.log (1 + N * Lsq / lam) ∧
    Fintype.card k ≤ Fintype.card n ∧
    (IsEmpty k → ∀ j ∈ F, cinfo (dsg V0 φ j) (W j) (φ j) = 0) := by
  refine ⟨?_, log_det_ratio_le hV0 hlam hWs φ hL N hφ, card_le_of_injective_mulVec hWs, ?_⟩
  · rw [← sum_cinfo_telescope hV0 hlam hWs φ N]
    calc ∑ j ∈ F, cinfo (dsg V0 φ j) (W j) (φ j)
        ≤ ∑ j ∈ F, cinfo (dsg V0 φ j) Ws (φ j) :=
          sum_le_sum fun j hj =>
            cinfo_mono (dsg_coercive hV0 φ j) hlam (hW j hj) hWs (hsub j hj) (φ j)
      _ ≤ ∑ j ∈ range N, cinfo (dsg V0 φ j) Ws (φ j) :=
          sum_le_sum_of_subset_of_nonneg hF fun j _ _ =>
            cinfo_nonneg (dsg_coercive hV0 φ j) hlam hWs (φ j)
  · intro hk j hj
    refine le_antisymm ?_ (cinfo_nonneg (dsg_coercive hV0 φ j) hlam (hW j hj) (φ j))
    have hmono := cinfo_mono (dsg_coercive hV0 φ j) hlam (hW j hj) hWs (hsub j hj) (φ j)
    rwa [@cinfo_of_isEmpty _ _ _ _ _ _ hk (dsg V0 φ j) Ws (φ j)] at hmono

end FinalSpan

/-! ### `v13-b-termination`: cost and sample bounds of the contrast safeguard -/

section Termination

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
  {V0 : Matrix n n ℝ} {lam : ℝ}

/-- The interval gate of the validated contrast safeguard (Section `v13-b-protocol`).  With
certified enclosures `L x ≤ J x` of width at most `T / 8`:

* every accepted first query (`L x ≥ T/2`) has true rate at least `T/2`;
* every proposed query with true rate at least `5T/8` is retained;
* a query with true rate `> T` (as supplied by Lemma `v13-b-floor` at an active terminal)
  has lower endpoint `> 7T/8`, hence passes;
* if no available query passes, all true rates are `< 5T/8`. -/
theorem contrast_gate {X : Type*} {T : ℝ} (hT : 0 < T) (J L : X → ℝ) (hL : ∀ x, L x ≤ J x)
    (hw : ∀ x, J x - L x ≤ T / 8) :
    (∀ x, T / 2 ≤ L x → T / 2 ≤ J x) ∧ (∀ x, 5 * T / 8 ≤ J x → T / 2 ≤ L x) ∧
    (∀ x, T < J x → 7 * T / 8 < L x ∧ T / 2 ≤ L x) ∧
    (∀ s : Set X, (∀ x ∈ s, L x < T / 2) → ∀ x ∈ s, J x < 5 * T / 8) := by
  refine ⟨fun x h => h.trans (hL x), fun x h => ?_, fun x h => ⟨?_, ?_⟩, fun s h x hx => ?_⟩
  · have := hw x; linarith
  · have := hw x; linarith
  · have := hw x; linarith
  · have := hw x; have := h x hx; linarith

/-- The terminal reserve: an active terminal maximizer (verified upper bound `U > ε`, where
`U` exceeds `m_z - m_y + b ‖g‖` by at most `ε/8` and the leader satisfies
`m_z - m_y ≤ ε/8`) obeys `b ‖g‖_{V⁻¹} > 3ε/4 = a_*`. -/
lemma active_reserve {ε U dm bg : ℝ} (hU : ε < U) (hexc : U ≤ dm + bg + ε / 8)
    (hlead : dm ≤ ε / 8) : 3 * ε / 4 < bg := by
  linarith

lemma one_add_log_lt {s : ℝ} (hs : 1 ≤ s) : 1 + Real.log (1 + s ^ 4) < 4 * s := by
  have hs0 : 0 < s := by linarith
  have h4 : 1 ≤ s ^ 4 := one_le_pow₀ hs
  have h1 : Real.log (1 + s ^ 4) ≤ Real.log (2 * s ^ 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (2 * s ^ 4) = Real.log 2 + 4 * Real.log s := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  have h3 := Real.log_le_sub_one_of_pos hs0
  have h5 := Real.log_two_lt_d9
  linarith

/-- `n ≤ K (1 + log (1 + n))²` and `n ≥ 1` force `n < 256 K²`. -/
lemma lt_of_le_mul_log_sq {N : ℕ} (hN : 1 ≤ N) {K : ℝ}
    (h : (N : ℝ) ≤ K * (1 + Real.log (1 + N)) ^ 2) : (N : ℝ) < 256 * K ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (Real.sqrt N) with hs
  have hs2 : s ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = N := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs2, Real.sq_sqrt (by linarith)]
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt, Real.one_le_sqrt]
    exact hN1
  have hlog := one_add_log_lt hs1
  rw [hs4] at hlog
  have hu : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  have hsq : (1 + Real.log (1 + N)) ^ 2 < (4 * s) ^ 2 :=
    pow_lt_pow_left₀ hlog (by linarith) two_ne_zero
  have hK : 0 < K := by
    by_contra hK
    have : K * (1 + Real.log (1 + N)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK) (sq_nonneg _)
    linarith
  have h1 : (N : ℝ) < K * (4 * s) ^ 2 := lt_of_le_of_lt h (mul_lt_mul_of_pos_left hsq hK)
  have hs2' : s ^ 2 < 16 * K := by
    have hpos : 0 < s ^ 2 := by positivity
    have h2 : s ^ 2 * s ^ 2 < s ^ 2 * (16 * K) := by
      have : s ^ 2 * s ^ 2 = N := by rw [← hs4]; ring
      rw [this]
      calc (N : ℝ) < K * (4 * s) ^ 2 := h1
        _ = s ^ 2 * (16 * K) := by ring
    exact lt_of_mul_lt_mul_left h2 hpos.le
  calc (N : ℝ) = (s ^ 2) ^ 2 := by rw [← hs4]; ring
    _ < (16 * K) ^ 2 := pow_lt_pow_left₀ hs2' (by positivity) two_ne_zero
    _ = 256 * K ^ 2 := by ring

/-- **Theorem `v13-b-termination`, measurement-cost bound `eq. v13-b-cost`.**

A measurement prefix of the contrast safeguard: `N` post-initialization measurements with
features `φ_j` (`‖φ_j‖² ≤ L²`), precision `V_j = dsg V0 φ j` (`V_0 ⪰ λ I`), costs
`c_min ≤ c_j ≤ c_max`.  The measurements are grouped into blocks: `F` is the set of
first-query indices and every measurement `j` lies in the block of the first query
`g j ∈ F` with `g j ≤ j < g j + H` (at most `H` measurements per block; the last block may
be truncated by the prefix boundary).  At the checkpoint of the first query `f ∈ F` the
protocol used the contrast space `range (W f)` (contained in the space of the basis `W_*`
with `k_*` columns), the radius `0 < b_f ≤ b̄`, the local maxima `c_max,f ≤ c_max` and
`ν_max,f ≤ Λ = L²/λ` over the available terminals, and it accepted the query: its true
contrast rate is at least `T_f / 2`, `T_f = a_*² / (4 b_f² c_max,f (1 + ν_max,f))`
(`contrast_gate`).  Then the measurement oracle cost satisfies
`C_meas ≤ 8 H c_max² (1 + Λ) b̄² / (c_min a_*²) · k_* log (1 + N Λ)`. -/
theorem v13_b_cost (hV0 : Coercive V0 lam) (hlam : 0 < lam) {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec)
    (F : Finset ℕ) (hF : F ⊆ range N) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j ∈ F, Function.Injective (W j).mulVec)
    (hsub : ∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec)
    (c : ℕ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin) (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ) (g : ℕ → ℕ) (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a bbar : ℝ} (ha : 0 < a) (b cmt νmt : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ≤ bbar)
    (hcmt : ∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax)
    (hνmt : ∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam)
    (hacc : ∀ f ∈ F, a ^ 2 / (4 * b f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
      crate (dsg V0 φ f) (W f) (φ f) (c f)) :
    ∑ j ∈ range N, c j ≤
      8 * H * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
        (Fintype.card k * Real.log (1 + N * Lsq / lam)) := by
  have hΛ : 0 ≤ Lsq / lam := div_nonneg hL hlam.le
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp
  obtain ⟨hspan, hlog, -, -⟩ := v13_b_final_span hV0 hlam hL φ N hφ hWs F hF r W hW hsub
  have hcmax : 0 < cmax := hcmin.trans_le ((hc 0 hNpos).1.trans (hc 0 hNpos).2)
  set P := 8 * H * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) with hP
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hper : ∀ f ∈ F, (H : ℝ) * cmax ≤ P * cinfo (dsg V0 φ f) (W f) (φ f) := by
    intro f hf
    have hfN := mem_range.mp (hF hf)
    obtain ⟨hb1, hb2⟩ := hb f hf
    obtain ⟨hc1, hc2⟩ := hcmt f hf
    obtain ⟨hν1, hν2⟩ := hνmt f hf
    obtain ⟨hcf1, hcf2⟩ := hc f hfN
    have hcf : 0 < c f := hcmin.trans_le hcf1
    have hbb : 0 < bbar := hb1.trans_le hb2
    have hbsq : b f ^ 2 ≤ bbar ^ 2 := pow_le_pow_left₀ hb1.le hb2 2
    have hden1 : 0 < 4 * b f ^ 2 * cmt f * (1 + νmt f) := by positivity
    have hden2 : 4 * b f ^ 2 * cmt f * (1 + νmt f) ≤ 4 * bbar ^ 2 * cmax * (1 + Lsq / lam) :=
      mul_le_mul (mul_le_mul (by linarith) hc2 hc1.le (by positivity)) (by linarith)
        (by linarith) (by positivity)
    have hτ : a ^ 2 / (4 * bbar ^ 2 * cmax * (1 + Lsq / lam)) ≤
        a ^ 2 / (4 * b f ^ 2 * cmt f * (1 + νmt f)) :=
      div_le_div_of_nonneg_left (sq_nonneg a) hden1 hden2
    have h1 := hacc f hf
    unfold crate at h1
    rw [le_div_iff₀ hcf] at h1
    have h2 : a ^ 2 / (4 * bbar ^ 2 * cmax * (1 + Lsq / lam)) / 2 * cmin ≤
        cinfo (dsg V0 φ f) (W f) (φ f) := by
      refine le_trans ?_ h1
      exact mul_le_mul (by linarith) hcf1 hcmin.le (by positivity)
    have h3 : P * (a ^ 2 / (4 * bbar ^ 2 * cmax * (1 + Lsq / lam)) / 2 * cmin) =
        (H : ℝ) * cmax := by
      rw [hP]
      have h1Λ : (1 + Lsq / lam) ≠ 0 := by positivity
      field_simp
      ring
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 hP0
  have hNle : N ≤ F.card * H := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := range N) (t := F) (f := g)
      (fun j hj => (hg j (mem_range.mp hj)).1)
    rw [card_range] at h1
    rw [h1, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun f _ => ?_
    have hsubset : (range N).filter (fun j => g j = f) ⊆ Finset.Ico f (f + H) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      obtain ⟨-, h2, h3⟩ := hg j (mem_range.mp hj1)
      rw [hj2] at h2 h3
      exact Finset.mem_Ico.mpr ⟨h2, h3⟩
    calc ((range N).filter (fun j => g j = f)).card ≤ (Finset.Ico f (f + H)).card :=
          card_le_card hsubset
      _ = H := by rw [Nat.card_Ico]; omega
  have hNle' : (N : ℝ) ≤ F.card * H := by exact_mod_cast hNle
  calc ∑ j ∈ range N, c j ≤ ∑ _j ∈ range N, cmax :=
        sum_le_sum fun j hj => (hc j (mem_range.mp hj)).2
    _ = N * cmax := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ F.card * H * cmax := mul_le_mul_of_nonneg_right hNle' hcmax.le
    _ = ∑ _f ∈ F, (H : ℝ) * cmax := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ f ∈ F, P * cinfo (dsg V0 φ f) (W f) (φ f) := sum_le_sum hper
    _ = P * ∑ f ∈ F, cinfo (dsg V0 φ f) (W f) (φ f) := by rw [mul_sum]
    _ ≤ P * (Fintype.card k * Real.log (1 + N * Lsq / lam)) :=
        mul_le_mul_of_nonneg_left (hspan.trans hlog) hP0

/-- **Theorem `v13-b-termination`, sample bound `n < 256 K_{k_*}²` (`eq. v13-b-K`).**

Same measurement prefix as in `v13_b_cost`, with `N ≥ 1` measurements and radii obeying
`b_f² ≤ B_0 + B_1 log (1 + N)` at the first-query checkpoints (which follows from
`b_t² ≤ B_0 + B_1 log (1 + n_t)` with `n_t ≤ N` the number of measurements so far), `B_0 > 0`,
`B_1 ≥ 0`.  With
`K = 8 H c_max² (1 + Λ) (B_0 + B_1) / (c_min² a_*²) · k_* (1 + log (1 + Λ))`
the prefix has `N < 256 K²` measurements; and the same holds with `d` in place of `k_*`,
a bound uniform over all prefixes (so an infinite sequence of measurements is impossible). -/
theorem v13_b_sample_bound (hV0 : Coercive V0 lam) (hlam : 0 < lam) {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (N : ℕ) (hN : 1 ≤ N) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec)
    (F : Finset ℕ) (hF : F ⊆ range N) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j ∈ F, Function.Injective (W j).mulVec)
    (hsub : ∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec)
    (c : ℕ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin) (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ) (g : ℕ → ℕ) (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a B0 B1 : ℝ} (ha : 0 < a) (hB0 : 0 < B0) (hB1 : 0 ≤ B1) (b cmt νmt : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + N))
    (hcmt : ∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax)
    (hνmt : ∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam)
    (hacc : ∀ f ∈ F, a ^ 2 / (4 * b f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
      crate (dsg V0 φ f) (W f) (φ f) (c f)) :
    (N : ℝ) < 256 * (8 * H * cmax ^ 2 * (1 + Lsq / lam) * (B0 + B1) / (cmin ^ 2 * a ^ 2) *
        (Fintype.card k * (1 + Real.log (1 + Lsq / lam)))) ^ 2 ∧
    (N : ℝ) < 256 * (8 * H * cmax ^ 2 * (1 + Lsq / lam) * (B0 + B1) / (cmin ^ 2 * a ^ 2) *
        (Fintype.card n * (1 + Real.log (1 + Lsq / lam)))) ^ 2 := by
  have hΛ : 0 ≤ Lsq / lam := div_nonneg hL hlam.le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  have hℓ : 0 ≤ Real.log (1 + Lsq / lam) := Real.log_nonneg (by linarith)
  have hbb0 : 0 ≤ B0 + B1 * Real.log (1 + N) := by positivity
  have hcost := v13_b_cost hV0 hlam hL φ N hφ hWs F hF r W hW hsub c hcmin hc H g hg ha
    (bbar := Real.sqrt (B0 + B1 * Real.log (1 + N))) b cmt νmt
    (fun f hf => ⟨(hb f hf).1, Real.le_sqrt_of_sq_le (hb f hf).2⟩) hcmt hνmt hacc
  rw [Real.sq_sqrt hbb0] at hcost
  have hNc : (N : ℝ) * cmin ≤ ∑ j ∈ range N, c j := by
    calc (N : ℝ) * cmin = ∑ _j ∈ range N, cmin := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range N, c j := sum_le_sum fun j hj => (hc j (mem_range.mp hj)).1
  have hcmax : 0 < cmax := hcmin.trans_le ((hc 0 hN).1.trans (hc 0 hN).2)
  have hb1 : B0 + B1 * Real.log (1 + N) ≤ (B0 + B1) * (1 + Real.log (1 + N)) := by
    nlinarith [mul_nonneg hB0.le hu]
  have hlog1 : Real.log (1 + N * Lsq / lam) ≤
      (1 + Real.log (1 + Lsq / lam)) * (1 + Real.log (1 + N)) := by
    have h1 : Real.log (1 + N * Lsq / lam) ≤ Real.log ((1 + Lsq / lam) * (1 + N)) := by
      refine Real.log_le_log (by positivity) ?_
      have : (N : ℝ) * Lsq / lam = N * (Lsq / lam) := by ring
      rw [this]
      nlinarith
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    nlinarith [mul_nonneg hℓ hu]
  have hlog0 : 0 ≤ Real.log (1 + N * Lsq / lam) := Real.log_nonneg (by
    have : 0 ≤ (N : ℝ) * Lsq / lam := by positivity
    linarith)
  set Q := 8 * H * cmax ^ 2 * (1 + Lsq / lam) / (cmin * a ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have key : ∀ m : ℕ, Fintype.card k ≤ m →
      (N : ℝ) ≤ 8 * H * cmax ^ 2 * (1 + Lsq / lam) * (B0 + B1) / (cmin ^ 2 * a ^ 2) *
        (m * (1 + Real.log (1 + Lsq / lam))) * (1 + Real.log (1 + N)) ^ 2 := by
    intro m hm
    have hm' : (Fintype.card k : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (N : ℝ) * cmin ≤ Q * (B0 + B1 * Real.log (1 + N)) *
        (Fintype.card k * Real.log (1 + N * Lsq / lam)) := by
      refine hNc.trans (hcost.trans (le_of_eq ?_))
      rw [hQ]
      field_simp
    have h2 : Q * (B0 + B1 * Real.log (1 + N)) *
        (Fintype.card k * Real.log (1 + N * Lsq / lam)) ≤
        Q * ((B0 + B1) * (1 + Real.log (1 + N))) *
          (m * ((1 + Real.log (1 + Lsq / lam)) * (1 + Real.log (1 + N)))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hb1 hQ0)
        (mul_le_mul hm' hlog1 hlog0 (by positivity)) (by positivity) (by positivity)
    have h3 := h1.trans h2
    rw [← le_div_iff₀ hcmin] at h3
    refine h3.trans (le_of_eq ?_)
    rw [hQ]
    field_simp
  exact ⟨lt_of_le_mul_log_sq hN (key _ le_rfl),
    lt_of_le_mul_log_sq hN (key _ (card_le_of_injective_mulVec hWs))⟩

end Termination

/-! ### `thm:intrinsic-contrast-unified`: projected determinant gain and a conditional
information floor -/

section Intrinsic

open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
  {V : Matrix n n ℝ} {lam : ℝ}

/-- The increment written with the contrast information matrix `I_C = Σ_C⁻¹`:
`Δ_C(x) = log (det I_{C,t+1} / det I_{C,t})`. -/
lemma cinfo_eq_inv (V : Matrix n n ℝ) (W : Matrix n k ℝ) (φ : n → ℝ) :
    cinfo V W φ =
      Real.log (((sig (V + vecMulVec φ φ) W)⁻¹).det / ((sig V W)⁻¹).det) := by
  unfold cinfo
  rw [det_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv', inv_div_inv]

/-- `eq:contrast-one-step-gain`, gain formula: `Δ_C(x) = log (1 + s_x / (1 + r_x))` with
`s_x = η_C(x)` and `r_x = ν_x - s_x`. -/
theorem cinfo_eq_gain (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    cinfo V W φ = Real.log (1 + eta V W φ / (1 + (qinv V φ - eta V W φ))) := by
  have hη := eta_le_nu hV hlam hW φ
  have h2 : (1 + (qinv V φ - eta V W φ)) ≠ 0 := by
    have : 0 < 1 + (qinv V φ - eta V W φ) := by linarith
    exact this.ne'
  have h3 : (1 + qinv V φ - eta V W φ) ≠ 0 := by
    have : 0 < 1 + qinv V φ - eta V W φ := by linarith
    exact this.ne'
  rw [cinfo_eq hV hlam hW]
  congr 1
  field_simp
  ring

lemma qinv_sub (hV : Coercive V lam) (x y : n → ℝ) :
    qinv V (x - y) = qinv V x - 2 * (y ⬝ᵥ V⁻¹ *ᵥ x) + qinv V y := by
  simp only [qinv, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_mulVec_symm hV.inv_symm y x]
  ring

/-- `eq:contrast-one-step-gain`, residual identity: `r_x = ν_x - s_x` is the minimum of
`‖φ_x - U v‖²_{V⁻¹}` over `v`, attained at `v = Σ_C⁻¹ w_x`. -/
theorem resid_eq_min (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (φ : n → ℝ) :
    qinv V (φ - W *ᵥ ((sig V W)⁻¹ *ᵥ wvec V W φ)) = qinv V φ - eta V W φ ∧
    ∀ v : k → ℝ, qinv V φ - eta V W φ ≤ qinv V (φ - W *ᵥ v) := by
  constructor
  · rw [qinv_sub hV, ← eta_eq_dot, ← eta_eq_qinv hV hlam hW]
    ring
  · intro v
    rw [qinv_sub hV]
    have h1 := dot_sq_le_eta hV hlam hW φ v
    have hp := hV.qinv_nonneg hlam (W *ᵥ v)
    have hη := eta_nonneg hV hlam hW φ
    have key : 2 * ((W *ᵥ v) ⬝ᵥ V⁻¹ *ᵥ φ) ≤ qinv V (W *ᵥ v) + eta V W φ := by
      by_contra hcon
      push Not at hcon
      have h2 : (qinv V (W *ᵥ v) + eta V W φ) ^ 2 < (2 * ((W *ᵥ v) ⬝ᵥ V⁻¹ *ᵥ φ)) ^ 2 :=
        pow_lt_pow_left₀ hcon (by linarith) two_ne_zero
      nlinarith [sq_nonneg (qinv V (W *ᵥ v) - eta V W φ)]
    linarith

/-- `η_C` is a positive semidefinite quadratic form of the feature, hence
`η(a - b) ≤ 2 η(a) + 2 η(b)`. -/
lemma eta_sub_le (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) (a b : n → ℝ) :
    eta V W (a - b) ≤ 2 * eta V W a + 2 * eta V W b := by
  have h := eta_nonneg hV hlam hW (a + b)
  have e : eta V W (a - b) + eta V W (a + b) = 2 * eta V W a + 2 * eta V W b := by
    simp only [eta, wvec, mulVec_sub, mulVec_add, dotProduct_sub, sub_dotProduct,
      dotProduct_add, add_dotProduct]
    ring
  linarith

/-- Any injective `W` has an orthonormal basis matrix with the same range. -/
lemma exists_orthonormal {W : Matrix n k ℝ} (hW : Function.Injective W.mulVec) :
    ∃ U : Matrix n k ℝ, Uᵀ * U = 1 ∧ Function.Injective U.mulVec ∧
      Set.range U.mulVec = Set.range W.mulVec := by
  have hpd : (Wᵀ * W).PosDef := by
    have := Matrix.PosDef.conjTranspose_mul_self W hW
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpd.posSemidef.nonneg
  have hC' : Wᵀ * W = Cᵀ * C := by
    rw [hC, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdet : IsUnit C.det := by
    have h := hpd.det_pos.ne'.isUnit
    rw [hC', Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_of_mul_isUnit_left h
  have hdetT : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have hUU : (W * C⁻¹)ᵀ * (W * C⁻¹) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hC', transpose_nonsing_inv,
      Matrix.mul_assoc Cᵀ, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdetT]
  refine ⟨W * C⁻¹, hUU, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (fun z => (W * C⁻¹)ᵀ *ᵥ z) hxy
    simp only [mulVec_mulVec] at h1
    rwa [hUU, one_mulVec, one_mulVec] at h1
  · ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨C⁻¹ *ᵥ x, by rw [mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨C *ᵥ x, ?_⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

lemma mixed_cs (hV : Coercive V lam) (hlam : 0 < lam) (u w : n → ℝ) :
    (u ⬝ᵥ w) ^ 2 ≤ qinv V u * (w ⬝ᵥ V *ᵥ w) := by
  have h := hV.cauchy_schwarz_inv hlam u (V *ᵥ w)
  have e1 : V⁻¹ *ᵥ (V *ᵥ w) = w := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (hV.isUnit_det hlam), one_mulVec]
  have e2 : qinv V (V *ᵥ w) = w ⬝ᵥ V *ᵥ w := by
    unfold qinv
    rw [e1, dotProduct_comm]
  rwa [e1, e2] at h

/-- Schur-complement inequality `(Uᵀ V⁻¹ U)⁻¹ ⪯ Uᵀ V U` for orthonormal `U`, as a quadratic
form inequality. -/
lemma inv_sig_quad_le (hV : Coercive V lam) (hlam : 0 < lam) {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) (hUi : Function.Injective U.mulVec) (x : k → ℝ) :
    x ⬝ᵥ (sig V U)⁻¹ *ᵥ x ≤ (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) := by
  set β := (sig V U)⁻¹ *ᵥ x with hβ
  have hSb : sig V U *ᵥ β = x := sig_mul_inv_mulVec hV hlam hUi x
  have ht : β ⬝ᵥ x = (U *ᵥ β) ⬝ᵥ (U *ᵥ x) := by
    have : x = Uᵀ *ᵥ (U *ᵥ x) := by rw [mulVec_mulVec, hU, one_mulVec]
    conv_lhs => rw [this]
    rw [dotProduct_mulVec, vecMul_transpose]
  have hq : qinv V (U *ᵥ β) = β ⬝ᵥ x := by
    unfold qinv
    rw [← sig_bilin, hSb]
  have hcs := mixed_cs hV hlam (U *ᵥ β) (U *ᵥ x)
  rw [← ht, hq] at hcs
  have ht0 : 0 ≤ β ⬝ᵥ x := by rw [← hq]; exact hV.qinv_nonneg hlam _
  rw [dotProduct_comm x β]
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hV.psd hlam _
  · exact le_of_mul_le_mul_left (by nlinarith) hpos

lemma diag_eq_quad (M : Matrix k k ℝ) (i : k) :
    M i i = (Pi.single i 1 : k → ℝ) ⬝ᵥ M *ᵥ (Pi.single i 1) := by
  simp

lemma trace_le_of_quad_le {M M' : Matrix k k ℝ}
    (h : ∀ x : k → ℝ, x ⬝ᵥ M *ᵥ x ≤ x ⬝ᵥ M' *ᵥ x) : M.trace ≤ M'.trace := by
  unfold Matrix.trace
  refine sum_le_sum fun i _ => ?_
  show M i i ≤ M' i i
  rw [diag_eq_quad M i, diag_eq_quad M' i]
  exact h _

lemma proj_norm_le {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) (φ : n → ℝ) :
    (Uᵀ *ᵥ φ) ⬝ᵥ (Uᵀ *ᵥ φ) ≤ φ ⬝ᵥ φ := by
  set p := Uᵀ *ᵥ φ with hp
  have h1 : p ⬝ᵥ p = φ ⬝ᵥ (U *ᵥ p) := by
    conv_lhs => rw [hp]
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h2 : (U *ᵥ p) ⬝ᵥ (U *ᵥ p) = p ⬝ᵥ p := by
    have e : (U *ᵥ p) ⬝ᵥ (U *ᵥ p) = p ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ p)) := by
      rw [dotProduct_mulVec p, vecMul_transpose]
    rw [e, mulVec_mulVec, hU, one_mulVec]
  have h3 := dot_sq_le φ (U *ᵥ p)
  rw [← h1, h2] at h3
  have hp0 := dotProduct_self_nonneg' p
  rcases hp0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact dotProduct_self_nonneg' φ
  · exact le_of_mul_le_mul_left (by nlinarith) hpos

lemma trace_conj_dsg_le {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) (φ : ℕ → n → ℝ) {Lsq : ℝ} :
    ∀ N : ℕ, (∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq) →
      (Uᵀ * dsg (lam • (1 : Matrix n n ℝ)) φ N * U).trace ≤ lam * Fintype.card k + N * Lsq := by
  intro N
  induction N with
  | zero =>
    intro _
    rw [dsg_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, trace_smul, trace_one]
    simp
  | succ N ih =>
    intro hφ
    have h1 := ih (fun j hj => hφ j (Nat.lt_succ_of_lt hj))
    have h2 := (proj_norm_le hU (φ N)).trans (hφ N (Nat.lt_succ_self N))
    rw [dsg_succ, Matrix.mul_add, Matrix.add_mul, trace_add, mul_vecMulVec, vecMulVec_mul,
      ← mulVec_transpose, trace_vecMulVec]
    push_cast
    linarith

/-- **Proposition `thm:intrinsic-contrast-unified`, `eq:contrast-potential-bound`** (the
telescoped form): for `V_t = λ I + ∑_{s<t} φ_s φ_sᵀ`, `‖φ‖² ≤ L_φ²` and any basis `W_*` of a
`k_*`-dimensional space (`k_* > 0`),
`log (det Σ_*(V_0) / det Σ_*(V_n)) ≤ k_* log (1 + n L_φ² / (λ k_*))`. -/
theorem contrast_potential_bound [Nonempty k] (hlam : 0 < lam) {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec) :
    Real.log ((sig (lam • (1 : Matrix n n ℝ)) Ws).det /
        (sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) Ws).det) ≤
      Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) := by
  have hV0 : Coercive (lam • (1 : Matrix n n ℝ)) lam := coercive_smul_one
  obtain ⟨U, hU, hUi, hUr⟩ := exists_orthonormal hWs
  have hk : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  -- switch to the orthonormal basis
  have hsw : Real.log ((sig (lam • (1 : Matrix n n ℝ)) Ws).det /
        (sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) Ws).det) =
      Real.log ((sig (lam • (1 : Matrix n n ℝ)) U).det /
        (sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U).det) := by
    rw [← sum_cinfo_telescope hV0 hlam hWs φ N, ← sum_cinfo_telescope hV0 hlam hUi φ N]
    refine sum_congr rfl fun j _ => ?_
    exact le_antisymm (cinfo_mono (dsg_coercive hV0 φ j) hlam hWs hUi hUr.ge (φ j))
      (cinfo_mono (dsg_coercive hV0 φ j) hlam hUi hWs hUr.le (φ j))
  rw [hsw]
  have hN := dsg_coercive hV0 φ N
  have hpdN := sig_posDef hN hlam hUi
  have hdN := sig_det_pos hN hlam hUi
  have h0 : (sig (lam • (1 : Matrix n n ℝ)) U).det = (lam⁻¹) ^ Fintype.card k := by
    have h1 : Coercive (1 : Matrix n n ℝ) 1 := by
      have := coercive_smul_one (n := n) (lam := (1 : ℝ))
      rwa [one_smul] at this
    rw [sig_smul h1 one_pos hlam]
    unfold sig
    rw [inv_one, Matrix.mul_one, hU, det_smul, det_one, mul_one]
  -- AM-GM on the information matrix
  have hinvpd := hpdN.inv
  have hsymm : ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U)⁻¹)ᵀ =
      (sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U)⁻¹ := by
    rw [transpose_nonsing_inv, sig_symm hN]
  have hpsd : ∀ x : k → ℝ, 0 ≤ x ⬝ᵥ (sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U)⁻¹ *ᵥ x := by
    intro x
    have := hinvpd.posSemidef.dotProduct_mulVec_nonneg x
    rwa [star_trivial] at this
  have hamgm := det_le_trace_div_pow hsymm hpsd
  have htr : ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U)⁻¹).trace ≤
      lam * Fintype.card k + N * Lsq := by
    refine le_trans (trace_le_of_quad_le (M' := Uᵀ * dsg (lam • (1 : Matrix n n ℝ)) φ N * U)
      fun x => ?_) (trace_conj_dsg_le hU φ N hφ)
    refine (inv_sig_quad_le hN hlam hU hUi x).trans (le_of_eq ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have htr0 : 0 ≤ ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U)⁻¹).trace :=
    hinvpd.posSemidef.trace_nonneg
  have hdetinv : ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U)⁻¹).det =
      ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U).det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hdetinv] at hamgm
  have hc : 0 < 1 + N * Lsq / (lam * Fintype.card k) := by positivity
  rw [← Real.log_pow]
  refine Real.log_le_log (div_pos (by rw [h0]; positivity) hdN) ?_
  rw [h0, div_eq_mul_inv]
  calc (lam⁻¹) ^ Fintype.card k * ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ N) U).det)⁻¹
      ≤ (lam⁻¹) ^ Fintype.card k *
          ((lam * Fintype.card k + N * Lsq) / Fintype.card k) ^ Fintype.card k := by
        refine mul_le_mul_of_nonneg_left (hamgm.trans ?_) (by positivity)
        exact pow_le_pow_left₀ (div_nonneg htr0 hk.le) (div_le_div_of_nonneg_right htr hk.le) _
    _ = (1 + N * Lsq / (lam * Fintype.card k)) ^ Fintype.card k := by
        rw [← mul_pow]
        congr 1
        field_simp

/-- **Proposition `thm:intrinsic-contrast-unified`** (projected determinant gain and a
conditional information floor).

Setting: `V_t = λ I + ∑_{s<t} φ_{x_s} φ_{x_s}ᵀ` (`dsg (λ I) φ t`), `‖φ‖² ≤ L_φ²`; at
measurement `t` the revealed contrast space is `C_t = range (W t)`; `W_*` is a basis of a
`k_*`-dimensional space (`k_* > 0`) containing every `C_t` (e.g. their span `C_*`).

1. (`eq:contrast-one-step-gain`) for every nonzero space,
   `Δ_C(x) = log (det I_{C,t+1} / det I_{C,t}) = log (1 + s_x / (1 + r_x))` with
   `s_x = η_C(x)`, `r_x = ν_x - s_x = min_v ‖φ_x - U v‖²_{V⁻¹}`;
2. (`eq:contrast-potential-bound`) `∑_t Δ_{C_t}(x_t) ≤ k_* log (1 + n L_φ² / (λ k_*))`;
3. (`eq:intrinsic-sample-bound`) suppose that at each of the `n` measurement checkpoints
   there are selectable endpoints `z, y` whose projected decision contrast
   `g_t = P_t (φ_z - φ_y)` has `‖g_t‖_{V_t⁻¹} > ε / (2 β_t)` (i.e.
   `η_{C_t}(φ_z - φ_y) > (ε / (2 β_t))²`), with residual leverages at most `κ_nuis`, and that
   the gate selects a query whose gain per cost is at least `ϑ` times that of every
   selectable query (in particular of `z` and `y`), costs in `[c_min, c_max]`,
   `β_t ≤ β̄`.  Then
   `n ≤ k_* log (1 + n L_φ² / (λ k_*)) / ((ϑ c_min / c_max) log (1 + ε² / (16 β̄² (1 + κ_nuis))))`.
-/
theorem intrinsic_contrast_unified [Nonempty k] (hlam : 0 < lam) {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec)
    (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j < N, Function.Injective (W j).mulVec)
    (hsub : ∀ j < N, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) :
    (∀ j < N, ∀ ψ : n → ℝ,
      cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ =
        Real.log (((sig (dsg (lam • (1 : Matrix n n ℝ)) φ j + vecMulVec ψ ψ) (W j))⁻¹).det /
          ((sig (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j))⁻¹).det) ∧
      cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ =
        Real.log (1 + eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ /
          (1 + (qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) ψ -
            eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ))) ∧
      (∃ v, qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) (ψ - W j *ᵥ v) =
        qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) ψ -
          eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ) ∧
      ∀ v, qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) ψ -
          eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ ≤
        qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) (ψ - W j *ᵥ v)) ∧
    ∑ j ∈ range N, cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) ≤
      Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) ∧
    ∀ (c : ℕ → ℝ) (cmin cmax ε βbar κ ϑ : ℝ) (β : ℕ → ℝ) (φz φy : ℕ → n → ℝ) (cz cy : ℕ → ℝ),
      0 < cmin → 0 < ε → 0 < ϑ → 0 ≤ κ →
      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j < N, 0 < cz j ∧ cz j ≤ cmax) → (∀ j < N, 0 < cy j ∧ cy j ≤ cmax) →
      (∀ j < N, 0 < β j ∧ β j ≤ βbar) →
      (∀ j < N, (ε / (2 * β j)) ^ 2 <
        eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φz j - φy j)) →
      (∀ j < N, qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) (φz j) -
          eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φz j) ≤ κ ∧
        qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) (φy j) -
          eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φy j) ≤ κ) →
      (∀ j < N,
        ϑ * (cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φz j) / cz j) ≤
          cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) / c j ∧
        ϑ * (cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φy j) / cy j) ≤
          cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) / c j) →
      (N : ℝ) ≤ Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) /
        (ϑ * cmin / cmax * Real.log (1 + ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)))) := by
  have hV0 : Coercive (lam • (1 : Matrix n n ℝ)) lam := coercive_smul_one
  have hsum : ∑ j ∈ range N, cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) ≤
      Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) := by
    refine le_trans ?_ (contrast_potential_bound hlam hL φ N hφ hWs)
    exact (v13_b_final_span hV0 hlam hL φ N hφ hWs (range N) subset_rfl r W
      (fun j hj => hW j (mem_range.mp hj)) (fun j hj => hsub j (mem_range.mp hj))).1
  refine ⟨fun j hj ψ => ⟨cinfo_eq_inv _ _ _, cinfo_eq_gain (dsg_coercive hV0 φ j) hlam (hW j hj) ψ,
    ⟨_, (resid_eq_min (dsg_coercive hV0 φ j) hlam (hW j hj) ψ).1⟩,
    (resid_eq_min (dsg_coercive hV0 φ j) hlam (hW j hj) ψ).2⟩, hsum, ?_⟩
  intro c cmin cmax ε βbar κ ϑ β φz φy cz cy hcmin hε hϑ hκ hc hcz hcy hβ hcontr hres hgate
  set G0 := Real.log (1 + ε ^ 2 / (16 * βbar ^ 2 * (1 + κ))) with hG0
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp
  have hβb : 0 < βbar := (hβ 0 hNpos).1.trans_le (hβ 0 hNpos).2
  have hcmax : 0 < cmax := hcmin.trans_le ((hc 0 hNpos).1.trans (hc 0 hNpos).2)
  have hG0pos : 0 < G0 := by
    rw [hG0]
    refine Real.log_pos ?_
    have : 0 < ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)) := by positivity
    linarith
  have hden : 0 < ϑ * cmin / cmax * G0 := by positivity
  rw [le_div_iff₀ hden]
  refine le_trans ?_ hsum
  have hper : ∀ j ∈ range N, ϑ * cmin / cmax * G0 ≤
      cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) := by
    intro j hj
    have hjN := mem_range.mp hj
    have hVj := dsg_coercive hV0 φ j
    have hWj := hW j hjN
    obtain ⟨hβ1, hβ2⟩ := hβ j hjN
    obtain ⟨hc1, hc2⟩ := hc j hjN
    have hcj : 0 < c j := hcmin.trans_le hc1
    -- one endpoint has a large projected norm
    have hsplit := eta_sub_le hVj hlam hWj (φz j) (φy j)
    have hcon := hcontr j hjN
    have hε2 : ε ^ 2 / (16 * βbar ^ 2) ≤ (ε / (2 * β j)) ^ 2 / 4 := by
      rw [div_pow, div_div, mul_pow]
      refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
      nlinarith [pow_le_pow_left₀ hβ1.le hβ2 2]
    have key : ∀ (ψ : n → ℝ) (cψ : ℝ), 0 < cψ → cψ ≤ cmax →
        (ε / (2 * β j)) ^ 2 / 4 < eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ →
        qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) ψ -
          eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ ≤ κ →
        ϑ * (cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ / cψ) ≤
          cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) / c j →
        ϑ * cmin / cmax * G0 ≤ cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) := by
      intro ψ cψ hcψ hcψ' hs hr hg
      have hηle := eta_le_nu hVj hlam hWj ψ
      have hgain : G0 ≤ cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ := by
        rw [cinfo_eq_gain hVj hlam hWj, hG0]
        refine Real.log_le_log (by positivity) ?_
        have h1 : ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)) = ε ^ 2 / (16 * βbar ^ 2) / (1 + κ) := by
          rw [div_div]
        rw [h1]
        have h2 : ε ^ 2 / (16 * βbar ^ 2) / (1 + κ) ≤
            eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ /
              (1 + (qinv (dsg (lam • (1 : Matrix n n ℝ)) φ j) ψ -
                eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ)) :=
          div_le_div₀ (eta_nonneg hVj hlam hWj ψ) (by linarith) (by linarith) (by linarith)
        linarith
      have h3 : G0 / cmax ≤ cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) ψ / cψ :=
        div_le_div₀ (cinfo_nonneg hVj hlam hWj ψ) hgain hcψ hcψ'
      have h4 : ϑ * (G0 / cmax) ≤
          cinfo (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φ j) / c j :=
        (mul_le_mul_of_nonneg_left h3 hϑ.le).trans hg
      rw [le_div_iff₀ hcj] at h4
      have h5 : ϑ * (G0 / cmax) * cmin ≤ ϑ * (G0 / cmax) * c j :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      calc ϑ * cmin / cmax * G0 = ϑ * (G0 / cmax) * cmin := by ring
        _ ≤ _ := h5.trans h4
    by_cases hz : (ε / (2 * β j)) ^ 2 / 4 <
        eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φz j)
    · exact key (φz j) (cz j) (hcz j hjN).1 (hcz j hjN).2 hz (hres j hjN).1 (hgate j hjN).1
    · have hy : (ε / (2 * β j)) ^ 2 / 4 <
          eta (dsg (lam • (1 : Matrix n n ℝ)) φ j) (W j) (φy j) := by
        push Not at hz
        linarith
      exact key (φy j) (cy j) (hcy j hjN).1 (hcy j hjN).2 hy (hres j hjN).2 (hgate j hjN).2
  calc (N : ℝ) * (ϑ * cmin / cmax * G0) = ∑ _j ∈ range N, ϑ * cmin / cmax * G0 := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hper

end Intrinsic

/-! ### `prop:panel-confidence`: raw-panel cancellation (algebraic part) -/

section Panel

open MeasureTheory

variable {m : Type*} [Fintype m] [DecidableEq m] {r : Type*} [Fintype r] [DecidableEq r]

/-- `A_p = C_p⁻¹ - C_p⁻¹ 1 1ᵀ C_p⁻¹ / (1ᵀ C_p⁻¹ 1)` (`eq:panel-score`). -/
noncomputable def panelA (C : Matrix m m ℝ) : Matrix m m ℝ :=
  C⁻¹ - ((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1)⁻¹ • vecMulVec (C⁻¹ *ᵥ 1) (C⁻¹ *ᵥ 1)

/-- `B_p = X_pᵀ A_p X_p` (`eq:panel-score`). -/
noncomputable def panelB (C : Matrix m m ℝ) (X : Matrix m r ℝ) : Matrix r r ℝ :=
  Xᵀ * panelA C * X

lemma conj_bilin (M : Matrix m m ℝ) (X : Matrix m r ℝ) (α β : r → ℝ) :
    α ⬝ᵥ (Xᵀ * M * X) *ᵥ β = (X *ᵥ α) ⬝ᵥ M *ᵥ (X *ᵥ β) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma sym_dot {M : Matrix m m ℝ} (hM : Mᵀ = M) (y t : m → ℝ) :
    y ⬝ᵥ M *ᵥ t = (M *ᵥ y) ⬝ᵥ t := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

variable {C : Matrix m m ℝ}

lemma posDef_symm (hC : C.PosDef) : Cᵀ = C := by
  have h := hC.isHermitian
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

lemma posDef_inv_symm (hC : C.PosDef) : (C⁻¹)ᵀ = C⁻¹ := by
  rw [transpose_nonsing_inv, posDef_symm hC]

lemma posDef_inv_nonneg (hC : C.PosDef) (x : m → ℝ) : 0 ≤ x ⬝ᵥ C⁻¹ *ᵥ x := by
  have := hC.inv.posSemidef.dotProduct_mulVec_nonneg x
  rwa [star_trivial] at this

lemma one_inv_one_pos [Nonempty m] (hC : C.PosDef) : 0 < (1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1 := by
  have h1 : (1 : m → ℝ) ≠ 0 := by
    intro h
    have := congrFun h (Classical.arbitrary m)
    simp at this
  have := hC.inv.dotProduct_mulVec_pos h1
  rwa [star_trivial] at this

lemma panelA_mulVec (C : Matrix m m ℝ) (x : m → ℝ) :
    panelA C *ᵥ x = C⁻¹ *ᵥ x -
      (((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1)⁻¹ * ((C⁻¹ *ᵥ 1) ⬝ᵥ x)) • (C⁻¹ *ᵥ 1) := by
  unfold panelA
  rw [sub_mulVec, smul_mulVec, vecMulVec_self_mulVec, smul_smul]

/-- `A_p 1 = 0`. -/
theorem panelA_one [Nonempty m] (hC : C.PosDef) : panelA C *ᵥ 1 = 0 := by
  rw [panelA_mulVec, dotProduct_comm (C⁻¹ *ᵥ 1) 1, inv_mul_cancel₀ (one_inv_one_pos hC).ne',
    one_smul, sub_self]

lemma panelA_symm (hC : C.PosDef) : (panelA C)ᵀ = panelA C := by
  unfold panelA
  rw [transpose_sub, transpose_smul, posDef_inv_symm hC]
  congr 2
  ext i j
  simp [vecMulVec_apply, mul_comm]

lemma panelA_quad (hC : C.PosDef) (x : m → ℝ) :
    x ⬝ᵥ panelA C *ᵥ x = x ⬝ᵥ C⁻¹ *ᵥ x -
      ((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1)⁻¹ * ((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ x) ^ 2 := by
  have e2 : x ⬝ᵥ C⁻¹ *ᵥ 1 = (1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ x :=
    dotProduct_mulVec_symm (posDef_inv_symm hC) 1 x
  have e1 : (C⁻¹ *ᵥ 1) ⬝ᵥ x = (1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ x := by
    rw [dotProduct_comm, e2]
  rw [panelA_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, e1, e2]
  ring

/-- `A_p ⪰ 0`. -/
theorem panelA_psd [Nonempty m] (hC : C.PosDef) (x : m → ℝ) : 0 ≤ x ⬝ᵥ panelA C *ᵥ x := by
  rw [panelA_quad hC]
  have hs := one_inv_one_pos hC
  have hcs := cauchy_schwarz_matrix (posDef_inv_symm hC) (posDef_inv_nonneg hC) 1 x
  have : ((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1)⁻¹ * ((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ x) ^ 2 ≤ x ⬝ᵥ C⁻¹ *ᵥ x := by
    rw [inv_mul_le_iff₀ hs]
    exact hcs
  linarith

/-- `A_p C_p A_p = A_p`. -/
theorem panelA_C_panelA [Nonempty m] (hC : C.PosDef) : panelA C * C * panelA C = panelA C := by
  have hdet : IsUnit C.det := hC.det_pos.ne'.isUnit
  have e : (C⁻¹ *ᵥ (1 : m → ℝ)) ᵥ* C = 1 := by
    rw [← mulVec_transpose, posDef_symm hC, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      one_mulVec]
  have h1 : panelA C * C =
      1 - ((1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1)⁻¹ • vecMulVec (C⁻¹ *ᵥ 1) (1 : m → ℝ) := by
    unfold panelA
    rw [Matrix.sub_mul, Matrix.smul_mul, vecMulVec_mul, Matrix.nonsing_inv_mul _ hdet, e]
  have e2 : (1 : m → ℝ) ᵥ* panelA C = 0 := by
    rw [← mulVec_transpose, panelA_symm hC, panelA_one hC]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, e2]
  have : vecMulVec (C⁻¹ *ᵥ (1 : m → ℝ)) (0 : m → ℝ) = 0 := by
    ext i j
    simp [vecMulVec_apply]
  rw [this, smul_zero, sub_zero]

/-- `v ∈ ker B_p` iff `X_p v` is constant across the panel. -/
theorem panelB_ker [Nonempty m] (hC : C.PosDef) (X : Matrix m r ℝ) (v : r → ℝ) :
    panelB C X *ᵥ v = 0 ↔ ∃ c : ℝ, X *ᵥ v = fun _ => c := by
  constructor
  · intro h
    have hq : (X *ᵥ v) ⬝ᵥ panelA C *ᵥ (X *ᵥ v) = 0 := by
      rw [← conj_bilin]
      show v ⬝ᵥ panelB C X *ᵥ v = 0
      rw [h, dotProduct_zero]
    obtain ⟨y, hy⟩ : ∃ y, y = X *ᵥ v := ⟨_, rfl⟩
    rw [← hy] at hq ⊢
    rw [panelA_quad hC] at hq
    have hs := one_inv_one_pos hC
    obtain ⟨s, hs'⟩ : ∃ s, s = (1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ 1 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = (1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ y := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = y ⬝ᵥ C⁻¹ *ᵥ y := ⟨_, rfl⟩
    rw [← hs', ← ht, ← hP] at hq
    rw [← hs'] at hs
    obtain ⟨cc, hcc⟩ : ∃ cc, cc = s⁻¹ * t := ⟨_, rfl⟩
    have h1 : cc * s = t := by
      rw [hcc]
      field_simp
    have hw : (y - cc • (1 : m → ℝ)) ⬝ᵥ C⁻¹ *ᵥ (y - cc • (1 : m → ℝ)) = 0 := by
      have e2 : y ⬝ᵥ C⁻¹ *ᵥ 1 = (1 : m → ℝ) ⬝ᵥ C⁻¹ *ᵥ y :=
        dotProduct_mulVec_symm (posDef_inv_symm hC) 1 y
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [e2, ← hs', ← ht, ← hP]
      linear_combination hq + cc * h1 - t * hcc
    have hw0 : y - cc • (1 : m → ℝ) = 0 := by
      by_contra hne
      have := hC.inv.dotProduct_mulVec_pos hne
      rw [star_trivial] at this
      linarith
    refine ⟨cc, ?_⟩
    rw [sub_eq_zero.mp hw0]
    ext i
    simp
  · rintro ⟨c, hc⟩
    have e : (fun _ : m => c) = c • (1 : m → ℝ) := by
      ext i
      simp
    unfold panelB
    rw [← mulVec_mulVec, ← mulVec_mulVec, hc, e, mulVec_smul, panelA_one hC, smul_zero,
      mulVec_zero]

/-- The score of a panel: with `Y = X ξ + h 1 + η`, `z = Xᵀ A Y = B ξ + ζ`, `ζ = Xᵀ A η`: the
nuisance offset `h` cancels exactly. -/
theorem panel_score [Nonempty m] (hC : C.PosDef) (X : Matrix m r ℝ) (ξ : r → ℝ) (h : ℝ)
    (η : m → ℝ) :
    Xᵀ *ᵥ (panelA C *ᵥ (X *ᵥ ξ + h • (1 : m → ℝ) + η)) =
      panelB C X *ᵥ ξ + Xᵀ *ᵥ (panelA C *ᵥ η) := by
  simp only [mulVec_add, mulVec_smul, panelA_one hC, smul_zero, add_zero]
  unfold panelB
  rw [← mulVec_mulVec, ← mulVec_mulVec]

lemma panel_proxy_dot (hC : C.PosDef) (X : Matrix m r ℝ) (v : r → ℝ) (η : m → ℝ) :
    v ⬝ᵥ Xᵀ *ᵥ (panelA C *ᵥ η) = (panelA C *ᵥ (X *ᵥ v)) ⬝ᵥ η := by
  rw [dotProduct_mulVec, vecMul_transpose, sym_dot (panelA_symm hC)]

lemma panel_proxy_quad [Nonempty m] (hC : C.PosDef) (X : Matrix m r ℝ) (v : r → ℝ) :
    (panelA C *ᵥ (X *ᵥ v)) ⬝ᵥ C *ᵥ (panelA C *ᵥ (X *ᵥ v)) = v ⬝ᵥ panelB C X *ᵥ v := by
  rw [← sym_dot (panelA_symm hC), mulVec_mulVec, mulVec_mulVec, panelA_C_panelA hC]
  unfold panelB
  rw [conj_bilin]

/-- **Proposition `prop:panel-confidence`, score proxy.**  If the panel noise `η` is jointly
conditionally sub-Gaussian with proxy `C` (`E[e^{uᵀη} | F] ≤ e^{uᵀ C u / 2}` for all `u`),
then the score noise `ζ = Xᵀ A η` has conditional moment proxy `B`:
`E[e^{vᵀζ} | F] ≤ e^{vᵀ B v / 2}`. -/
theorem panel_score_proxy [Nonempty m] {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (mΩ : MeasurableSpace Ω) (hC : C.PosDef) (X : Matrix m r ℝ) (η : Ω → m → ℝ)
    (hsub : ∀ u : m → ℝ, μ[fun ω => Real.exp (u ⬝ᵥ η ω) | mΩ] ≤ᵐ[μ]
      fun _ => Real.exp (u ⬝ᵥ C *ᵥ u / 2)) (v : r → ℝ) :
    μ[fun ω => Real.exp (v ⬝ᵥ Xᵀ *ᵥ (panelA C *ᵥ η ω)) | mΩ] ≤ᵐ[μ]
      fun _ => Real.exp (v ⬝ᵥ panelB C X *ᵥ v / 2) := by
  have h := hsub (panelA C *ᵥ (X *ᵥ v))
  rw [panel_proxy_quad hC X v] at h
  have e : (fun ω => Real.exp (v ⬝ᵥ Xᵀ *ᵥ (panelA C *ᵥ η ω))) =
      fun ω => Real.exp ((panelA C *ᵥ (X *ᵥ v)) ⬝ᵥ η ω) :=
    funext fun ω => by rw [panel_proxy_dot hC]
  rw [e]
  exact h

/-- **Proposition `prop:panel-confidence`, algebraic clauses**: `A_p ⪰ 0` (symmetric with
nonnegative quadratic form), `A_p 1 = 0`, `A_p C_p A_p = A_p`, the kernel characterization
of `B_p`, and the exact cancellation `z = B ξ + ζ` of the nuisance offset. -/
theorem panel_confidence_algebra [Nonempty m] (hC : C.PosDef) (X : Matrix m r ℝ) :
    ((panelA C)ᵀ = panelA C ∧ ∀ x : m → ℝ, 0 ≤ x ⬝ᵥ panelA C *ᵥ x) ∧
    panelA C *ᵥ 1 = 0 ∧ panelA C * C * panelA C = panelA C ∧
    (∀ (ξ : r → ℝ) (h : ℝ) (η : m → ℝ),
      Xᵀ *ᵥ (panelA C *ᵥ (X *ᵥ ξ + h • (1 : m → ℝ) + η)) =
        panelB C X *ᵥ ξ + Xᵀ *ᵥ (panelA C *ᵥ η)) ∧
    (∀ v : r → ℝ, panelB C X *ᵥ v = 0 ↔ ∃ c : ℝ, X *ᵥ v = fun _ => c) :=
  ⟨⟨panelA_symm hC, panelA_psd hC⟩, panelA_one hC, panelA_C_panelA hC,
    panel_score hC X, panelB_ker hC X⟩

/-- `B_p` is positive semidefinite. -/
lemma panelB_posSemidef [Nonempty m] (hC : C.PosDef) (X : Matrix m r ℝ) :
    (panelB C X).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · show (panelB C X)ᴴ = panelB C X
    unfold panelB
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, panelA_symm hC, Matrix.mul_assoc]
  · rw [star_trivial]
    unfold panelB
    rw [conj_bilin]
    exact panelA_psd hC _

/-- **Proposition `prop:panel-confidence`, deterministic reduction of the radius.**  With
`G = λ I + ∑ B_{p_t}` (symmetric, `⪰ λ I`), score sum `∑ z_t = (G - λ I) ξ + S`,
`S = ∑ ζ_t`, estimator `ξ̂ = G⁻¹ (λ ξ₀ + ∑ z_t)` and `‖ξ - ξ₀‖ ≤ R`: whenever the
self-normalized noise satisfies `‖S‖_{G⁻¹} ≤ ρ`, we get `‖ξ̂ - ξ‖_G ≤ ρ + √λ R`.  (With
`ρ = √(log (det G / λ^r) + 2 log (1/δ))` this is `eq:panel-radius`.) -/
theorem panel_radius_reduction {G : Matrix r r ℝ} {lam : ℝ} (hG : Coercive G lam)
    (hlam : 0 < lam) (ξ ξ0 S Z : r → ℝ) {R ρ : ℝ} (hR0 : 0 ≤ R)
    (hZ : Z = (G - lam • (1 : Matrix r r ℝ)) *ᵥ ξ + S)
    (hR : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hρ : Real.sqrt (qinv G S) ≤ ρ) :
    Real.sqrt ((G⁻¹ *ᵥ (lam • ξ0 + Z) - ξ) ⬝ᵥ G *ᵥ (G⁻¹ *ᵥ (lam • ξ0 + Z) - ξ)) ≤
      ρ + Real.sqrt lam * R := by
  have e : G⁻¹ *ᵥ (lam • ξ0 + Z) - ξ = G⁻¹ *ᵥ (S - lam • (ξ - ξ0)) := by
    have h1 : ξ = G⁻¹ *ᵥ (G *ᵥ ξ) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (hG.isUnit_det hlam), one_mulVec]
    conv_lhs => rw [h1]
    rw [← mulVec_sub, hZ]
    congr 1
    rw [sub_mulVec, smul_mulVec, one_mulVec, smul_sub]
    abel
  rw [e, ← hG.qinv_eq hlam]
  refine (hG.sqrt_qinv_sub_le hlam S (lam • (ξ - ξ0))).trans (add_le_add hρ ?_)
  have h2 : qinv G (lam • (ξ - ξ0)) ≤ lam * R ^ 2 := by
    refine (hG.qinv_le hlam _).trans ?_
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, div_le_iff₀ hlam]
    have := mul_le_mul_of_nonneg_left hR (mul_nonneg hlam.le hlam.le)
    nlinarith [this]
  calc Real.sqrt (qinv G (lam • (ξ - ξ0))) ≤ Real.sqrt (lam * R ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt lam * R := by rw [Real.sqrt_mul hlam.le, Real.sqrt_sq hR0]

end Panel

/-! ### `thm:panel-complete`: intrinsic certification with restricted panels -/

section PanelComplete

variable {r : Type*} [Fintype r] [DecidableEq r] {G : Matrix r r ℝ} {lam : ℝ}

lemma step_R (hG : Coercive G lam) (hlam : 0 < lam) (φ z : r → ℝ) :
    qinv G z ≤ qinv (G + vecMulVec φ φ) z * (1 + qinv G φ) := by
  have h := hG.qinv_rank_one_update hlam φ z 0
  rw [zero_smul, add_zero] at h
  have hν := hG.qinv_nonneg hlam φ
  have hcs := hG.cauchy_schwarz_inv hlam φ z
  have h1 : (1 + qinv G φ) ≠ 0 := by positivity
  rw [h]
  have e : (qinv G z + (qinv G φ * 0 ^ 2 + 2 * (φ ⬝ᵥ G⁻¹ *ᵥ z) * 0 - (φ ⬝ᵥ G⁻¹ *ᵥ z) ^ 2) /
      (1 + qinv G φ)) * (1 + qinv G φ) = qinv G z * (1 + qinv G φ) - (φ ⬝ᵥ G⁻¹ *ᵥ z) ^ 2 := by
    field_simp
    ring
  rw [e]
  nlinarith

/-- Adding a sum of rank-one terms `B = ∑ vᵢ vᵢᵀ` to a positive definite `G`:
`det (G + B) ≥ det G (1 + tr (G⁻¹ B))` (with `tr (G⁻¹ B) = ∑ ‖vᵢ‖²_{G⁻¹}`), the map
`z ↦ ‖z‖²_{G⁻¹} det G` increases, and `yᵀ B y ≤ tr (G⁻¹ B) ‖g‖²_{G⁻¹}` for `y = G⁻¹ g`. -/
lemma det_add_sum_ge (hlam : 0 < lam) :
    ∀ (k : ℕ) (v : Fin k → r → ℝ) (G : Matrix r r ℝ), Coercive G lam →
      Coercive (G + ∑ i, vecMulVec (v i) (v i)) lam ∧
      G.det * (1 + ∑ i, qinv G (v i)) ≤ (G + ∑ i, vecMulVec (v i) (v i)).det ∧
      (∀ z, qinv G z * G.det ≤ qinv (G + ∑ i, vecMulVec (v i) (v i)) z *
        (G + ∑ i, vecMulVec (v i) (v i)).det) ∧
      (∀ y g : r → ℝ, y = G⁻¹ *ᵥ g →
        y ⬝ᵥ (∑ i, vecMulVec (v i) (v i)) *ᵥ y ≤ (∑ i, qinv G (v i)) * qinv G g) := by
  intro k
  induction k with
  | zero =>
    intro v G hG
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one, zero_mulVec,
      dotProduct_zero, zero_mul]
    exact ⟨hG, le_rfl, fun z => le_rfl, fun _ _ _ => le_rfl⟩
  | succ k ih =>
    intro v G hG
    obtain ⟨hc, hd, hR, hQ⟩ := ih (fun i => v i.castSucc) G hG
    simp only [Fin.sum_univ_castSucc]
    rw [show G + (∑ i : Fin k, vecMulVec (v i.castSucc) (v i.castSucc) +
        vecMulVec (v (Fin.last k)) (v (Fin.last k))) =
      (G + ∑ i : Fin k, vecMulVec (v i.castSucc) (v i.castSucc)) +
        vecMulVec (v (Fin.last k)) (v (Fin.last k)) from (add_assoc _ _ _).symm]
    have hdG := hG.det_pos hlam
    have hdc := hc.det_pos hlam
    have hRb := hR (v (Fin.last k))
    refine ⟨hc.rank_one _, ?_, fun z => ?_, fun y g hy => ?_⟩
    · rw [hc.det_rank_one hlam]
      nlinarith
    · rw [hc.det_rank_one hlam]
      have h1 := hR z
      have h2 := mul_le_mul_of_nonneg_right (step_R hc hlam (v (Fin.last k)) z) hdc.le
      nlinarith
    · rw [add_mulVec, dotProduct_add, vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul,
        add_mul, dotProduct_comm y (v (Fin.last k))]
      have h1 := hQ y g hy
      have hcs := hG.cauchy_schwarz_inv hlam (v (Fin.last k)) g
      rw [← hy] at hcs
      nlinarith

/-- A positive semidefinite update `B` of a positive definite `G`: there is `t ≥ 0`
(`t = tr (G⁻¹ B)`) with `det (G + B) ≥ det G (1 + t)` and
`yᵀ B y ≤ t ‖g‖²_{G⁻¹}` for `y = G⁻¹ g`. -/
lemma psd_gain (hG : Coercive G lam) (hlam : 0 < lam) {B : Matrix r r ℝ}
    (hB : B.PosSemidef) :
    ∃ t : ℝ, 0 ≤ t ∧ Coercive (G + B) lam ∧ G.det * (1 + t) ≤ (G + B).det ∧
      ∀ g : r → ℝ, (G⁻¹ *ᵥ g) ⬝ᵥ B *ᵥ (G⁻¹ *ᵥ g) ≤ t * qinv G g := by
  obtain ⟨k, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  simp only [star_trivial] at hv
  subst hv
  obtain ⟨hc, hd, -, hQ⟩ := det_add_sum_ge hlam k v G hG
  exact ⟨∑ i, qinv G (v i), sum_nonneg fun i _ => hG.qinv_nonneg hlam _, hc, hd,
    fun g => hQ _ g rfl⟩

lemma fallback_scalar {a b q Γ h c cmax t D : ℝ} (ha : 0 < a) (hq : a ^ 2 < b ^ 2 * q)
    (hqpos : 0 < q) (hΓ0 : 0 ≤ Γ) (hh0 : 0 ≤ h) (hqΓ : q ≤ Γ * h) (hc : 0 < c)
    (hc' : c ≤ cmax) (ht : t = c * h) (hD : 1 + t ≤ D) :
    a ^ 2 / (b ^ 2 * Γ + cmax * a ^ 2) < Real.log D / c := by
  have hcm : 0 < cmax := hc.trans_le hc'
  have hΓh : 0 < Γ * h := hqpos.trans_le hqΓ
  have hhpos : 0 < h := by
    rcases hh0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hΓh
      exact absurd hΓh (lt_irrefl _)
    · exact h0
  have hden : 0 < b ^ 2 * Γ + cmax * a ^ 2 := by positivity
  have key1 : a ^ 2 / (b ^ 2 * Γ + cmax * a ^ 2) < h / (1 + cmax * h) := by
    rw [div_lt_div_iff₀ hden (by positivity)]
    have : a ^ 2 < b ^ 2 * (Γ * h) :=
      hq.trans_le (mul_le_mul_of_nonneg_left hqΓ (sq_nonneg b))
    nlinarith
  have key2 : h / (1 + cmax * h) ≤ Real.log D / c := by
    have ht0 : 0 < t := by rw [ht]; positivity
    have hne : (1 + t) ≠ 0 := by positivity
    have hlog : t / (1 + t) ≤ Real.log D := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + t)
      have h2 : Real.log (1 + t) ≤ Real.log D := Real.log_le_log (by linarith) hD
      have h3 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
        rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne]
        ring
      linarith
    rw [le_div_iff₀ hc]
    refine le_trans ?_ hlog
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hc.le hh0) (mul_nonneg (sub_nonneg.mpr hc') hh0)]
  exact key1.trans_le key2

/-- **Theorem `thm:panel-complete`, existence of the fallback panel.**  `G = G_n ≻ 0`; a
finite catalog `P` of panels with information matrices `B_p ⪰ 0` and costs
`0 < c_p ≤ c_max`; design weights `w_p ≥ 0`, `∑ w_p c_p = 1`, `M_des = ∑ w_p B_p ≻ 0`;
`Γ_g = gᵀ M_des⁻¹ g`.  If the root test fails for the contrast `g`
(`b_n ‖g‖_{G⁻¹} > a_*`), then some catalog panel has true rate
`J_n(p) = c_p⁻¹ log (det (G_n + B_p) / det G_n) > T_n(g) = a_*² / (b_n² Γ_g + c_max a_*²)`,
even if the active comparison is not itself a legal experiment. -/
theorem panel_fallback {P : Type*} [Fintype P] (hG : Coercive G lam) (hlam : 0 < lam)
    (Bp : P → Matrix r r ℝ) (hB : ∀ p, (Bp p).PosSemidef) (cost w : P → ℝ) {cmax : ℝ}
    (hc : ∀ p, 0 < cost p ∧ cost p ≤ cmax) (hw : ∀ p, 0 ≤ w p)
    (hwc : ∑ p, w p * cost p = 1) {μ0 : ℝ} (hμ : 0 < μ0)
    (hM : Coercive (∑ p, w p • Bp p) μ0) (g : r → ℝ) {a b : ℝ} (ha : 0 < a)
    (hact : a < b * Real.sqrt (qinv G g)) :
    ∃ p, a ^ 2 / (b ^ 2 * qinv (∑ p, w p • Bp p) g + cmax * a ^ 2) <
      Real.log ((G + Bp p).det / G.det) / cost p := by
  have hq0 := hG.qinv_nonneg hlam g
  have hq : a ^ 2 < b ^ 2 * qinv G g := by
    have h1 : a ^ 2 < (b * Real.sqrt (qinv G g)) ^ 2 := pow_lt_pow_left₀ hact ha.le two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hq0] at h1
  have hqpos : 0 < qinv G g := by
    rcases hq0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hq
      exact absurd hq (not_lt.mpr (sq_nonneg a))
    · exact h0
  choose t ht0 hcoer hdet hquad using fun p => psd_gain hG hlam (hB p)
  have hne : Nonempty P := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hwc
  obtain ⟨ps, -, hps⟩ := Finset.exists_max_image univ (fun p => t p / cost p) univ_nonempty
  have hh0 : 0 ≤ t ps / cost ps := div_nonneg (ht0 ps) (hc ps).1.le
  have h1 : qinv G g ^ 2 ≤ qinv (∑ p, w p • Bp p) g *
      ((G⁻¹ *ᵥ g) ⬝ᵥ (∑ p, w p • Bp p) *ᵥ (G⁻¹ *ᵥ g)) := mixed_cs hM hμ g (G⁻¹ *ᵥ g)
  have h2 : (G⁻¹ *ᵥ g) ⬝ᵥ (∑ p, w p • Bp p) *ᵥ (G⁻¹ *ᵥ g) ≤
      t ps / cost ps * qinv G g := by
    rw [sum_mulVec, dotProduct_sum]
    calc ∑ p, (G⁻¹ *ᵥ g) ⬝ᵥ (w p • Bp p) *ᵥ (G⁻¹ *ᵥ g)
        ≤ ∑ p, w p * cost p * (t ps / cost ps * qinv G g) := by
          refine sum_le_sum fun p _ => ?_
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hp2 : t p ≤ cost p * (t ps / cost ps) := by
            have := hps p (mem_univ p)
            rwa [div_le_iff₀' (hc p).1] at this
          calc w p * ((G⁻¹ *ᵥ g) ⬝ᵥ Bp p *ᵥ (G⁻¹ *ᵥ g))
              ≤ w p * (cost p * (t ps / cost ps) * qinv G g) :=
                mul_le_mul_of_nonneg_left
                  ((hquad p g).trans (mul_le_mul_of_nonneg_right hp2 hq0)) (hw p)
            _ = w p * cost p * (t ps / cost ps * qinv G g) := by ring
      _ = t ps / cost ps * qinv G g := by rw [← sum_mul, hwc, one_mul]
  have hΓ0 : 0 ≤ qinv (∑ p, w p • Bp p) g := hM.qinv_nonneg hμ g
  have hqΓ : qinv G g ≤ qinv (∑ p, w p • Bp p) g * (t ps / cost ps) := by
    have h3 : qinv G g * qinv G g ≤
        qinv G g * (qinv (∑ p, w p • Bp p) g * (t ps / cost ps)) := by
      have := mul_le_mul_of_nonneg_left h2 hΓ0
      nlinarith
    exact le_of_mul_le_mul_left h3 hqpos
  have ht : t ps = cost ps * (t ps / cost ps) := by
    have := (hc ps).1.ne'
    field_simp
  have hD : 1 + t ps ≤ (G + Bp ps).det / G.det := by
    rw [le_div_iff₀ (hG.det_pos hlam), mul_comm]
    exact hdet ps
  exact ⟨ps, fallback_scalar ha hq hqpos hΓ0 hh0 hqΓ (hc ps).1 (hc ps).2 ht hD⟩

/-- The panel design `G_t = λ I + ∑_{s<t} B_{p_s}`. -/
noncomputable def pdsg (lam : ℝ) (B : ℕ → Matrix r r ℝ) (t : ℕ) : Matrix r r ℝ :=
  lam • (1 : Matrix r r ℝ) + ∑ s ∈ range t, B s

lemma pdsg_succ (lam : ℝ) (B : ℕ → Matrix r r ℝ) (t : ℕ) :
    pdsg lam B (t + 1) = pdsg lam B t + B t := by
  unfold pdsg
  rw [sum_range_succ, add_assoc]

lemma pdsg_coercive (hlam : 0 < lam) {B : ℕ → Matrix r r ℝ} (hB : ∀ t, (B t).PosSemidef) :
    ∀ t, Coercive (pdsg lam B t) lam
  | 0 => by
    unfold pdsg
    rw [sum_range_zero, add_zero]
    exact coercive_smul_one
  | t + 1 => by
    rw [pdsg_succ]
    obtain ⟨_, _, h, _⟩ := psd_gain (pdsg_coercive hlam hB t) hlam (hB t)
    exact h

lemma pdsg_det_le (hlam : 0 < lam) {B : ℕ → Matrix r r ℝ} (hB : ∀ t, (B t).PosSemidef)
    (t : ℕ) : (pdsg lam B t).det ≤ (pdsg lam B (t + 1)).det := by
  rw [pdsg_succ]
  obtain ⟨s, hs, _, h, _⟩ := psd_gain (pdsg_coercive hlam hB t) hlam (hB t)
  have := (pdsg_coercive hlam hB t).det_pos hlam
  nlinarith

lemma pdsg_trace (lam : ℝ) (B : ℕ → Matrix r r ℝ) (N : ℕ) :
    (pdsg lam B N).trace = lam * Fintype.card r + ∑ j ∈ range N, (B j).trace := by
  unfold pdsg
  rw [trace_add, trace_smul, trace_one, trace_sum, smul_eq_mul]

/-- Elliptical potential for panels: `log (det G_n / λ^r) ≤ r log (1 + n L_B / (r λ))`. -/
lemma pdsg_logdet_le [Nonempty r] (hlam : 0 < lam) {B : ℕ → Matrix r r ℝ}
    (hB : ∀ t, (B t).PosSemidef) {LB : ℝ} (hLB : 0 ≤ LB) (N : ℕ)
    (htr : ∀ j < N, (B j).trace ≤ LB) :
    Real.log ((pdsg lam B N).det / lam ^ Fintype.card r) ≤
      Fintype.card r * Real.log (1 + N * LB / (Fintype.card r * lam)) := by
  have hk : (0 : ℝ) < Fintype.card r := by exact_mod_cast Fintype.card_pos
  have hN := pdsg_coercive hlam hB N
  have hdet := hN.det_pos hlam
  have hamgm := det_le_trace_div_pow hN.symm (hN.psd hlam)
  have htrN : (pdsg lam B N).trace ≤ lam * Fintype.card r + N * LB := by
    rw [pdsg_trace]
    have : ∑ j ∈ range N, (B j).trace ≤ ∑ _j ∈ range N, LB :=
      sum_le_sum fun j hj => htr j (mem_range.mp hj)
    rw [sum_const, card_range, nsmul_eq_mul] at this
    linarith
  have htr0 : 0 ≤ (pdsg lam B N).trace := by
    rw [pdsg_trace]
    have : 0 ≤ ∑ j ∈ range N, (B j).trace := sum_nonneg fun j _ => (hB j).trace_nonneg
    positivity
  have hc : 0 < 1 + N * LB / (Fintype.card r * lam) := by positivity
  rw [← Real.log_pow]
  refine Real.log_le_log (div_pos hdet (pow_pos hlam _)) ?_
  rw [div_le_iff₀ (pow_pos hlam _), ← mul_pow]
  refine hamgm.trans (pow_le_pow_left₀ (div_nonneg htr0 hk.le) ?_ _)
  have e : (1 + N * LB / (Fintype.card r * lam)) * lam =
      (lam * Fintype.card r + N * LB) / Fintype.card r := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right htrN hk.le

lemma pdsg_telescope (hlam : 0 < lam) {B : ℕ → Matrix r r ℝ} (hB : ∀ t, (B t).PosSemidef)
    (N : ℕ) :
    ∑ j ∈ range N, Real.log ((pdsg lam B (j + 1)).det / (pdsg lam B j).det) =
      Real.log ((pdsg lam B N).det / lam ^ Fintype.card r) := by
  induction N with
  | zero =>
    have : (pdsg lam B 0).det = lam ^ Fintype.card r := by
      unfold pdsg
      rw [sum_range_zero, add_zero, det_smul, det_one, mul_one]
    rw [sum_range_zero, this, div_self (pow_pos hlam _).ne', Real.log_one]
  | succ N ih =>
    have ha := (pdsg_coercive hlam hB N).det_pos hlam
    have hb := (pdsg_coercive hlam hB (N + 1)).det_pos hlam
    have hl : (0 : ℝ) < lam ^ Fintype.card r := pow_pos hlam _
    rw [sum_range_succ, ih, ← Real.log_mul (div_pos ha hl).ne' (div_pos hb ha).ne']
    congr 1
    field_simp

/-- Block charging: if every measurement lies in a block of at most `H` measurements whose
first query `f ∈ F` has increment `inc f` with `H c_max ≤ P · inc f`, the total cost is at
most `P ∑_{f ∈ F} inc f`. -/
lemma block_charge (N : ℕ) (F : Finset ℕ) (H : ℕ) (g : ℕ → ℕ)
    (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) (c : ℕ → ℝ) {cmax : ℝ}
    (hcmax : 0 ≤ cmax) (hc : ∀ j < N, c j ≤ cmax) (inc : ℕ → ℝ) {P : ℝ}
    (hper : ∀ f ∈ F, (H : ℝ) * cmax ≤ P * inc f) :
    ∑ j ∈ range N, c j ≤ P * ∑ f ∈ F, inc f := by
  have hNle : N ≤ F.card * H := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := range N) (t := F) (f := g)
      (fun j hj => (hg j (mem_range.mp hj)).1)
    rw [card_range] at h1
    rw [h1, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun f _ => ?_
    have hsubset : (range N).filter (fun j => g j = f) ⊆ Finset.Ico f (f + H) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      obtain ⟨-, h2, h3⟩ := hg j (mem_range.mp hj1)
      rw [hj2] at h2 h3
      exact Finset.mem_Ico.mpr ⟨h2, h3⟩
    calc ((range N).filter (fun j => g j = f)).card ≤ (Finset.Ico f (f + H)).card :=
          card_le_card hsubset
      _ = H := by rw [Nat.card_Ico]; omega
  have hNle' : (N : ℝ) ≤ F.card * H := by exact_mod_cast hNle
  calc ∑ j ∈ range N, c j ≤ ∑ _j ∈ range N, cmax :=
        sum_le_sum fun j hj => hc j (mem_range.mp hj)
    _ = N * cmax := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ F.card * H * cmax := mul_le_mul_of_nonneg_right hNle' hcmax
    _ = ∑ _f ∈ F, (H : ℝ) * cmax := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ f ∈ F, P * inc f := sum_le_sum hper
    _ = P * ∑ f ∈ F, inc f := by rw [mul_sum]

/-- **Theorem `thm:panel-complete`, charged panel cost `eq:panel-cost`.**

A prefix of `N` panels with information matrices `B_j = B_{p_j} ⪰ 0`, `tr B_j ≤ L_B`
(take `B_j = 0` beyond the prefix), `G_j = λ I + ∑_{s<j} B_s`, costs `c_min ≤ c_j ≤ c_max`.
Panels are grouped in blocks of at most `H` panels with first panels `F` (`g j ∈ F`,
`g j ≤ j < g j + H`).  The first panel `f` of each block was accepted at a checkpoint with
radius `0 < b_f ≤ b̄` and violating contrast of energy `Γ_{g,f} ≤ Γ`: its true rate is at
least `T_f / 2`, `T_f = a_*² / (b_f² Γ_{g,f} + c_max a_*²)`.  Then
`C_panels ≤ (2 H c_max / c_min) (b̄² Γ / a_*² + c_max) r log (1 + N L_B / (r λ))`. -/
theorem panel_cost [Nonempty r] (hlam : 0 < lam) (B : ℕ → Matrix r r ℝ)
    (hB : ∀ t, (B t).PosSemidef) {LB : ℝ} (hLB : 0 ≤ LB) (N : ℕ)
    (htr : ∀ j < N, (B j).trace ≤ LB) (F : Finset ℕ) (hF : F ⊆ range N)
    (c : ℕ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin) (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ) (g : ℕ → ℕ) (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a bbar Γ : ℝ} (ha : 0 < a) (b Γg : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ≤ bbar) (hΓg : ∀ f ∈ F, 0 ≤ Γg f ∧ Γg f ≤ Γ)
    (hacc : ∀ f ∈ F, a ^ 2 / (b f ^ 2 * Γg f + cmax * a ^ 2) / 2 ≤
      Real.log ((pdsg lam B (f + 1)).det / (pdsg lam B f).det) / c f) :
    ∑ j ∈ range N, c j ≤
      2 * H * cmax / cmin * (bbar ^ 2 * Γ / a ^ 2 + cmax) *
        (Fintype.card r * Real.log (1 + N * LB / (Fintype.card r * lam))) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp
  have hcmax : 0 < cmax := hcmin.trans_le ((hc 0 hNpos).1.trans (hc 0 hNpos).2)
  have hinc0 : ∀ j, 0 ≤ Real.log ((pdsg lam B (j + 1)).det / (pdsg lam B j).det) := by
    intro j
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ ((pdsg_coercive hlam hB j).det_pos hlam), one_mul]
    exact pdsg_det_le hlam hB j
  by_cases hFe : F = ∅
  · exact absurd (hg 0 hNpos).1 (by rw [hFe]; exact Finset.notMem_empty _)
  obtain ⟨f0, hf0⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
  have hΓ : 0 ≤ Γ := (hΓg f0 hf0).1.trans (hΓg f0 hf0).2
  have hbb : 0 < bbar := (hb f0 hf0).1.trans_le (hb f0 hf0).2
  set P := 2 * H * cmax / cmin * (bbar ^ 2 * Γ / a ^ 2 + cmax) with hP
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hper : ∀ f ∈ F, (H : ℝ) * cmax ≤
      P * Real.log ((pdsg lam B (f + 1)).det / (pdsg lam B f).det) := by
    intro f hf
    have hfN := mem_range.mp (hF hf)
    obtain ⟨hb1, hb2⟩ := hb f hf
    obtain ⟨hΓ1, hΓ2⟩ := hΓg f hf
    obtain ⟨hcf1, hcf2⟩ := hc f hfN
    have hcf : 0 < c f := hcmin.trans_le hcf1
    have hbsq : b f ^ 2 ≤ bbar ^ 2 := pow_le_pow_left₀ hb1.le hb2 2
    have hden1 : 0 < b f ^ 2 * Γg f + cmax * a ^ 2 := by positivity
    have hden2 : b f ^ 2 * Γg f + cmax * a ^ 2 ≤ bbar ^ 2 * Γ + cmax * a ^ 2 := by
      have := mul_le_mul hbsq hΓ2 hΓ1 (sq_nonneg bbar)
      linarith
    have hτ : a ^ 2 / (bbar ^ 2 * Γ + cmax * a ^ 2) ≤
        a ^ 2 / (b f ^ 2 * Γg f + cmax * a ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg a) hden1 hden2
    have h1 := hacc f hf
    rw [le_div_iff₀ hcf] at h1
    have h2 : a ^ 2 / (bbar ^ 2 * Γ + cmax * a ^ 2) / 2 * cmin ≤
        Real.log ((pdsg lam B (f + 1)).det / (pdsg lam B f).det) := by
      refine le_trans ?_ h1
      exact mul_le_mul (by linarith) hcf1 hcmin.le (by positivity)
    have h3 : P * (a ^ 2 / (bbar ^ 2 * Γ + cmax * a ^ 2) / 2 * cmin) = (H : ℝ) * cmax := by
      rw [hP]
      have hd : (bbar ^ 2 * Γ + cmax * a ^ 2) ≠ 0 := by positivity
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 hP0
  refine (block_charge N F H g hg c hcmax.le (fun j hj => (hc j hj).2) _ hper).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hP0
  refine le_trans (sum_le_sum_of_subset_of_nonneg hF fun j _ _ => hinc0 j) ?_
  rw [pdsg_telescope hlam hB N]
  exact pdsg_logdet_le hlam hB hLB N htr

lemma log_one_add_mul_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.log (1 + N * x) ≤ (1 + Real.log (1 + x)) * (1 + Real.log (1 + N)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hu : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  have hℓ : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + N * x) ≤ Real.log ((1 + x) * (1 + N)) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  nlinarith [mul_nonneg hℓ hu]

/-- **Theorem `thm:panel-complete`, termination.**  Same prefix as `panel_cost` with
`N ≥ 1` panels and checkpoint radii `b_f² ≤ B_0 + B_1 log (1 + N)` (i.e.
`b_n² = O(1 + log (1 + n))`).  Then
`N < 256 K²`, `K = (2 H c_max / c_min²) ((B_0 + B_1) Γ / a_*² + c_max) r (1 + log (1 + L_B / (r λ)))`,
a bound independent of the prefix: the uncapped policy takes finitely many panels. -/
theorem panel_sample_bound [Nonempty r] (hlam : 0 < lam) (B : ℕ → Matrix r r ℝ)
    (hB : ∀ t, (B t).PosSemidef) {LB : ℝ} (hLB : 0 ≤ LB) (N : ℕ) (hN : 1 ≤ N)
    (htr : ∀ j < N, (B j).trace ≤ LB) (F : Finset ℕ) (hF : F ⊆ range N)
    (c : ℕ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin) (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ) (g : ℕ → ℕ) (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a Γ B0 B1 : ℝ} (ha : 0 < a) (hB0 : 0 < B0) (hB1 : 0 ≤ B1) (b Γg : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + N))
    (hΓg : ∀ f ∈ F, 0 ≤ Γg f ∧ Γg f ≤ Γ)
    (hacc : ∀ f ∈ F, a ^ 2 / (b f ^ 2 * Γg f + cmax * a ^ 2) / 2 ≤
      Real.log ((pdsg lam B (f + 1)).det / (pdsg lam B f).det) / c f) :
    (N : ℝ) < 256 * (2 * H * cmax / cmin ^ 2 * ((B0 + B1) * Γ / a ^ 2 + cmax) *
      (Fintype.card r * (1 + Real.log (1 + LB / (Fintype.card r * lam))))) ^ 2 := by
  have hk : (0 : ℝ) < Fintype.card r := by exact_mod_cast Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  have hx : 0 ≤ LB / (Fintype.card r * lam) := by positivity
  have hbb0 : 0 ≤ B0 + B1 * Real.log (1 + N) := by positivity
  have hcost := panel_cost hlam B hB hLB N htr F hF c hcmin hc H g hg ha
    (bbar := Real.sqrt (B0 + B1 * Real.log (1 + N))) (Γ := Γ) b Γg
    (fun f hf => ⟨(hb f hf).1, Real.le_sqrt_of_sq_le (hb f hf).2⟩) hΓg hacc
  rw [Real.sq_sqrt hbb0] at hcost
  have hcmax : 0 < cmax := hcmin.trans_le ((hc 0 hN).1.trans (hc 0 hN).2)
  obtain ⟨f0, hf0⟩ : F.Nonempty := ⟨g 0, (hg 0 hN).1⟩
  have hΓ : 0 ≤ Γ := (hΓg f0 hf0).1.trans (hΓg f0 hf0).2
  have hNc : (N : ℝ) * cmin ≤ ∑ j ∈ range N, c j := by
    calc (N : ℝ) * cmin = ∑ _j ∈ range N, cmin := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range N, c j := sum_le_sum fun j hj => (hc j (mem_range.mp hj)).1
  have hlog1 := log_one_add_mul_le hx N
  have hlog0 : 0 ≤ Real.log (1 + N * (LB / (Fintype.card r * lam))) :=
    Real.log_nonneg (by nlinarith)
  have e1 : (N : ℝ) * LB / (Fintype.card r * lam) = N * (LB / (Fintype.card r * lam)) := by
    ring
  rw [e1] at hcost
  have hb1 : (B0 + B1 * Real.log (1 + N)) * Γ / a ^ 2 + cmax ≤
      ((B0 + B1) * Γ / a ^ 2 + cmax) * (1 + Real.log (1 + N)) := by
    have h1 : B0 + B1 * Real.log (1 + N) ≤ (B0 + B1) * (1 + Real.log (1 + N)) := by
      nlinarith [mul_nonneg hB0.le hu]
    have h2 : (B0 + B1 * Real.log (1 + N)) * Γ / a ^ 2 ≤
        (B0 + B1) * (1 + Real.log (1 + N)) * Γ / a ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hΓ) (sq_nonneg a)
    have h3 : (B0 + B1) * (1 + Real.log (1 + N)) * Γ / a ^ 2 =
        (B0 + B1) * Γ / a ^ 2 * (1 + Real.log (1 + N)) := by ring
    nlinarith [mul_nonneg hcmax.le hu]
  have hQ0 : 0 ≤ 2 * H * cmax / cmin := by positivity
  have h1 : (N : ℝ) * cmin ≤ 2 * H * cmax / cmin *
      (((B0 + B1) * Γ / a ^ 2 + cmax) * (1 + Real.log (1 + N))) *
      (Fintype.card r * ((1 + Real.log (1 + LB / (Fintype.card r * lam))) *
        (1 + Real.log (1 + N)))) := by
    refine hNc.trans (hcost.trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_left hb1 hQ0)
      (mul_le_mul_of_nonneg_left hlog1 hk.le) (by positivity) (by positivity)
  rw [← le_div_iff₀ hcmin] at h1
  refine lt_of_le_mul_log_sq hN (h1.trans (le_of_eq ?_))
  field_simp

/-- `eq:shared-suffix-regret`: with `μ(a, s) = x_aᵀ ξ + h_s` over a common finite suffix
language, `V(b) - V(a) = (x_b - x_a)ᵀ ξ`, where `V(a) = max_s μ(a, s)`; the suffix values
cancel exactly. -/
theorem shared_suffix_regret {S : Type*} [Fintype S] [Nonempty S] (hs : S → ℝ)
    (xa xb ξ : r → ℝ) :
    (univ.sup' univ_nonempty fun s => xb ⬝ᵥ ξ + hs s) -
      (univ.sup' univ_nonempty fun s => xa ⬝ᵥ ξ + hs s) = (xb - xa) ⬝ᵥ ξ := by
  have key : ∀ c : ℝ, (univ.sup' univ_nonempty fun s => c + hs s) =
      c + univ.sup' univ_nonempty hs := by
    intro c
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun s _ => add_le_add_right (Finset.le_sup' hs (mem_univ s)) c
    · obtain ⟨s, -, hmax⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := S)) hs
      rw [hmax]
      exact Finset.le_sup' (fun s => c + hs s) (mem_univ s)
  rw [key, key, sub_dotProduct]
  ring

/-- **Theorem `thm:panel-complete`, soundness of the stopping test.**  On the confidence
event `‖ξ̂ - ξ‖_G ≤ b_n`, if for the chosen root `a` every verified upper bound
`U_b ≥ (x_b - x_a)ᵀ ξ̂ + b_n ‖x_b - x_a‖_{G⁻¹}` is at most `ε`, then
`(x_b - x_a)ᵀ ξ ≤ ε` for every root `b`, i.e. (by `shared_suffix_regret`) the regret of `a`
is at most `ε`. -/
theorem panel_sound {Rt : Type*} (hG : Coercive G lam) (hlam : 0 < lam) (x : Rt → r → ℝ)
    (ξ ξh : r → ℝ) {bn ε : ℝ} (hbn : 0 ≤ bn)
    (hconf : (ξ - ξh) ⬝ᵥ G *ᵥ (ξ - ξh) ≤ bn ^ 2) (a : Rt) (U : Rt → ℝ)
    (hU : ∀ b, (x b - x a) ⬝ᵥ ξh + bn * Real.sqrt (qinv G (x b - x a)) ≤ U b)
    (hstop : ∀ b, U b ≤ ε) (b : Rt) : (x b - x a) ⬝ᵥ ξ ≤ ε := by
  have hcs := mixed_cs hG hlam (x b - x a) (ξ - ξh)
  have hq0 := hG.qinv_nonneg hlam (x b - x a)
  have h1 : ((x b - x a) ⬝ᵥ (ξ - ξh)) ^ 2 ≤ (bn * Real.sqrt (qinv G (x b - x a))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq0]
    calc _ ≤ qinv G (x b - x a) * ((ξ - ξh) ⬝ᵥ G *ᵥ (ξ - ξh)) := hcs
      _ ≤ qinv G (x b - x a) * bn ^ 2 := mul_le_mul_of_nonneg_left hconf hq0
      _ = bn ^ 2 * qinv G (x b - x a) := by ring
  have h2 := (abs_le_of_sq_le_sq' h1 (mul_nonneg hbn (Real.sqrt_nonneg _))).2
  rw [dotProduct_sub] at h2
  linarith [hU b, hstop b]

end PanelComplete

/-! ### Positive definiteness and coercivity; non-vacuity -/

section Bridge

open scoped MatrixOrder

variable {r : Type*} [Fintype r] [DecidableEq r]

lemma frobenius_bound (A : Matrix r r ℝ) (y : r → ℝ) :
    (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ (∑ i, ∑ j, A i j ^ 2) * (y ⬝ᵥ y) := by
  show ∑ i, (A *ᵥ y) i * (A *ᵥ y) i ≤ _
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h := dot_sq_le (fun j => A i j) y
  calc (A *ᵥ y) i * (A *ᵥ y) i = ((fun j => A i j) ⬝ᵥ y) ^ 2 := by rw [sq]; rfl
    _ ≤ ((fun j => A i j) ⬝ᵥ fun j => A i j) * (y ⬝ᵥ y) := h
    _ = (∑ j, A i j ^ 2) * (y ⬝ᵥ y) := by simp [dotProduct, sq]

/-- A symmetric positive definite real matrix (`V ≻ 0`, Mathlib's `Matrix.PosDef`) is
`Coercive V lam` for some `lam > 0`.  Hence every result of this file stated for
`Coercive V lam`, `0 < lam`, holds for every `V ≻ 0`. -/
theorem posDef_coercive {V : Matrix r r ℝ} (hV : V.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ Coercive V lam := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hV.posSemidef.nonneg
  have hC' : V = Cᵀ * C := by
    rw [hC, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdet : IsUnit C.det := by
    have h := hV.det_pos.ne'.isUnit
    rw [hC', Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_of_mul_isUnit_left h
  have hκ : 0 ≤ ∑ i, ∑ j, C⁻¹ i j ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  refine ⟨(1 + ∑ i, ∑ j, C⁻¹ i j ^ 2)⁻¹, by positivity, posDef_symm hV, fun x => ?_⟩
  have e1 : x ⬝ᵥ V *ᵥ x = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [hC', ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have e2 : C⁻¹ *ᵥ (C *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have h := frobenius_bound C⁻¹ (C *ᵥ x)
  rw [e2] at h
  have h0 := dotProduct_self_nonneg' (C *ᵥ x)
  rw [e1, inv_mul_le_iff₀ (by positivity)]
  nlinarith

end Bridge

section NonVacuity

/-- The hypotheses of `v13_b_cost` / `v13_b_sample_bound` are jointly satisfiable: one
measurement in dimension one (`V_0 = 1`, `φ = 1`, `S = ℝ`, all constants `1`), where the
accepted first query has contrast rate `log 2 ≥ T/2 = 1/16`.  The conclusion of
`v13_b_cost` then reads `1 ≤ 16 log 2`. -/
theorem v13_b_cost_instance : (1 : ℝ) ≤ 16 * Real.log 2 := by
  have hV0 : Coercive (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    have := coercive_smul_one (n := Fin 1) (lam := (1 : ℝ))
    rwa [one_smul] at this
  have hinj : Function.Injective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := by
    intro x y h
    simpa using h
  have hsurj : Function.Surjective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := by
    intro x
    exact ⟨x, by simp⟩
  have hq : qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (1 : ℝ)) = 1 := by
    simp [qinv, dotProduct]
  have hrate : crate (dsg (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => (1 : ℝ)) 0)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (1 : ℝ)) 1 = Real.log 2 := by
    unfold crate
    rw [dsg_zero, (cinfo_full hV0 one_pos hinj hsurj _).2, hq, div_one]
    norm_num
  have hlog := Real.log_two_gt_d9
  have h := v13_b_cost (n := Fin 1) (k := Fin 1) hV0 one_pos (Lsq := 1) zero_le_one
    (fun _ _ => (1 : ℝ)) 1 (fun j _ => by simp [dotProduct]) (Ws := 1) hinj {0}
    (by simp) (fun _ => 1) (fun _ => 1) (fun _ _ => hinj) (fun _ _ => subset_rfl)
    (fun _ => (1 : ℝ)) (cmin := 1) (cmax := 1) one_pos (fun _ _ => ⟨le_rfl, le_rfl⟩) 1
    (fun _ => 0) (fun j hj => ⟨by simp, by omega, by omega⟩) (a := 1) (bbar := 1) one_pos
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun _ _ => ⟨one_pos, le_rfl⟩) (fun _ _ => ⟨zero_le_one, by norm_num⟩)
    (fun f hf => by
      have hf0 : f = 0 := by simpa using hf
      subst hf0
      show (1 : ℝ) ^ 2 / (4 * 1 ^ 2 * 1 * (1 + 1)) / 2 ≤
        crate (dsg (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => (1 : ℝ)) 0)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (1 : ℝ)) 1
      rw [hrate]
      norm_num
      linarith)
  norm_num at h
  linarith

end NonVacuity

/-! ### Termination: no infinite sequence of measurements / panels -/

section Terminates

variable {n : Type*} [Fintype n] [DecidableEq n] {V0 : Matrix n n ℝ} {lam : ℝ}

/-- **Theorem `v13-b-termination`, termination of the measurement sequence.**  There is no
infinite run of the contrast safeguard: an infinite sequence of measurements `φ_j`
(`‖φ_j‖² ≤ L²`, costs in `[c_min, c_max]`), grouped in blocks of at most `H` with first
queries `first`, each first query accepted by the gate at a checkpoint whose radius obeys
`b_f² ≤ B_0 + B_1 log (1 + f)` (`f` = number of measurements so far), is impossible.  (The
contrast spaces `range (W f)` are arbitrary; the uniform bound uses `k_* ≤ d`.)  Since the
canonical DAG is finite, fresh one-time expansions are finite as well, so the run stops. -/
theorem v13_b_terminates (hV0 : Coercive V0 lam) (hlam : 0 < lam) {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (hφ : ∀ j, φ j ⬝ᵥ φ j ≤ Lsq)
    (first : ℕ → Prop) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j, first j → Function.Injective (W j).mulVec)
    (c : ℕ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin) (hc : ∀ j, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ) (g : ℕ → ℕ) (hg : ∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H)
    {a B0 B1 : ℝ} (ha : 0 < a) (hB0 : 0 < B0) (hB1 : 0 ≤ B1) (b cmt νmt : ℕ → ℝ)
    (hb : ∀ f, first f → 0 < b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + f))
    (hcmt : ∀ f, first f → 0 < cmt f ∧ cmt f ≤ cmax)
    (hνmt : ∀ f, first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam)
    (hacc : ∀ f, first f → a ^ 2 / (4 * b f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
      crate (dsg V0 φ f) (W f) (φ f) (c f)) : False := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt
    (256 * (8 * H * cmax ^ 2 * (1 + Lsq / lam) * (B0 + B1) / (cmin ^ 2 * a ^ 2) *
      (Fintype.card n * (1 + Real.log (1 + Lsq / lam)))) ^ 2)
  have hpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hpos)
  have hinj1 : Function.Injective (1 : Matrix n n ℝ).mulVec := fun x y h => by simpa using h
  have h := (v13_b_sample_bound hV0 hlam hL φ N hN1 (fun j _ => hφ j) (Ws := 1) hinj1
    ((range N).filter first) (filter_subset _ _) r W
    (fun j hj => hW j (mem_filter.mp hj).2) (fun j _ u _ => ⟨u, one_mulVec u⟩)
    c hcmin (fun j _ => hc j) H g
    (fun j hj => ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (hg j).2.1 hj), (hg j).1⟩,
      (hg j).2.1, (hg j).2.2⟩) ha hB0 hB1 b cmt νmt
    (fun f hf => by
      obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
      have hfN : (f : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hf1).le
      have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
      refine ⟨(hb f hf2).1, (hb f hf2).2.trans ?_⟩
      have := Real.log_le_log (by linarith : (0 : ℝ) < 1 + f) (by linarith : (1 : ℝ) + f ≤ 1 + N)
      nlinarith)
    (fun f hf => hcmt f (mem_filter.mp hf).2) (fun f hf => hνmt f (mem_filter.mp hf).2)
    (fun f hf => hacc f (mem_filter.mp hf).2)).2
  exact absurd h (not_lt.mpr hN.le)

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- **Theorem `thm:panel-complete`, termination.**  There is no infinite run of the uncapped
panel policy with `b_n² ≤ B_0 + B_1 log (1 + n)`: an infinite sequence of panels
(`B_j ⪰ 0`, `tr B_j ≤ L_B`, costs in `[c_min, c_max]`) grouped in blocks of at most `H`,
whose first panels are accepted with rate at least `T_n(g)/2`, `Γ_g ≤ Γ`, is impossible. -/
theorem panel_terminates [Nonempty r] (hlam : 0 < lam) (B : ℕ → Matrix r r ℝ)
    (hB : ∀ t, (B t).PosSemidef) {LB : ℝ} (hLB : 0 ≤ LB) (htr : ∀ j, (B j).trace ≤ LB)
    (first : ℕ → Prop) (c : ℕ → ℝ) {cmin cmax : ℝ} (hcmin : 0 < cmin)
    (hc : ∀ j, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ) (g : ℕ → ℕ) (hg : ∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H)
    {a Γ B0 B1 : ℝ} (ha : 0 < a) (hB0 : 0 < B0) (hB1 : 0 ≤ B1) (b Γg : ℕ → ℝ)
    (hb : ∀ f, first f → 0 < b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + f))
    (hΓg : ∀ f, first f → 0 ≤ Γg f ∧ Γg f ≤ Γ)
    (hacc : ∀ f, first f → a ^ 2 / (b f ^ 2 * Γg f + cmax * a ^ 2) / 2 ≤
      Real.log ((pdsg lam B (f + 1)).det / (pdsg lam B f).det) / c f) : False := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt
    (256 * (2 * H * cmax / cmin ^ 2 * ((B0 + B1) * Γ / a ^ 2 + cmax) *
      (Fintype.card r * (1 + Real.log (1 + LB / (Fintype.card r * lam))))) ^ 2)
  have hpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hpos)
  have h := panel_sample_bound hlam B hB hLB N hN1 (fun j _ => htr j)
    ((range N).filter first) (filter_subset _ _) c hcmin (fun j _ => hc j) H g
    (fun j hj => ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (hg j).2.1 hj), (hg j).1⟩,
      (hg j).2.1, (hg j).2.2⟩) ha hB0 hB1 b Γg
    (fun f hf => by
      obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
      have hfN : (f : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hf1).le
      have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
      refine ⟨(hb f hf2).1, (hb f hf2).2.trans ?_⟩
      have := Real.log_le_log (by linarith : (0 : ℝ) < 1 + f) (by linarith : (1 : ℝ) + f ≤ 1 + N)
      nlinarith)
    (fun f hf => hΓg f (mem_filter.mp hf).2) (fun f hf => hacc f (mem_filter.mp hf).2)
  exact absurd h (not_lt.mpr hN.le)

end Terminates

end JointRootCert.NewV13b
