/-
Audit round 3, closing pass for block V13: `v13-b-termination` (legal next step, soundness of
the returned action, `δ`-correctness on a probability space), `prop:panel-confidence` and
`thm:panel-complete` (the probability-`(1-δ)` panel radius and the `δ` of
`(ε,δ)`-correctness), `thm:intrinsic-contrast-unified` for a general `V_0 ⪰ λ I`, and
`thm:factor-frontier` (transition count as a cardinality, bin-mass enclosure propagation).

Main results.

* `v13_b_legal_next_step`, `v13_b_sound`, `v13_b_delta_correct`, `v13_b_delta_complete`
  (`v13-b-termination`: legal next step, soundness, `δ`-correctness with cost and termination).
* `contrast_potential_bound_general`, `intrinsic_contrast_unified_general`
  (`thm:intrinsic-contrast-unified` for a general symmetric `V_0 ⪰ λ I`).
* `transition_count_card`, `fdpBin_accept_perturb`, `frontier_enclosure_bound`
  (`thm:factor-frontier`: transition count, `∑ r_i` enclosure bound).
* `panel_radius_whp_diag`, `panel_complete_diag` (`prop:panel-confidence`,
  `thm:panel-complete` for sequentially sub-Gaussian assays with a diagonal proxy, through
  `self_normalized_bound` with `M` sub-steps per panel).
* `lintegral_gauss_quad`, `vector_self_normalized_bound`, `panel_radius_whp`, `panel_complete`
  (the general case: vector noise with a joint matrix proxy, by the fixed-`v`
  supermartingale, the `r`-dimensional Gaussian mixture and Ville's inequality).
-/
import JointRootCert.NewV13b
import JointRootCert.NewV13e

namespace JointRootCert.CloseV13

open Matrix Finset MeasureTheory
open JointRootCert.NewV13b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### `v13-b-termination`: a legal next step exists; the returned action is correct -/

section Legal

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
  {V : Matrix n n ℝ} {lam : ℝ}

/-- The threshold `T_t = a_*² / (4 b_t² c_max,t (1 + ν_max,t))` of `eq. v13-b-floor-value`. -/
noncomputable def floorT (a b cmax νmax : ℝ) : ℝ := a ^ 2 / (4 * b ^ 2 * cmax * (1 + νmax))

/-- **Theorem `v13-b-termination`, "there is a legal next step"** (third sentence of the
proof: "if no query passes, the terminal floor proves the active challenger is an expandable
frontier").

Checkpoint data: nodes `Nd` of the current outside cover together with the leader; `term x`
says that `x` is a revealed (materialized, available) terminal, the other nodes are
expandable frontier nodes.  `y` is the approximate empirical leader (`dm z = m_z - m_y ≤ ε/8`
for terminals), `U z` the verified upper bound of node `z`, which for a terminal exceeds the
singleton cap `m_z - m_y + b ‖φ_z - φ_y‖_{V⁻¹}` by at most `ε/8`; the contrast list contains
`φ_z - φ_y` for every terminal (`hS`); `c_max,t`, `ν_max,t` bound the costs and leverages of
the available terminals; `L x` are certified lower endpoints of the contrast rates
`J_{S_t}(V, x)` of width at most `T_t / 8`, `a_* = 3ε/4`.

This composes `active_reserve`, `v13_b_floor` and `contrast_gate` (their hypotheses on the
active terminal are derived here, not assumed):

1. if the active challenger `z` (`U z > ε`) is a terminal, one of the available queries
   `y`, `z` has lower endpoint `> 7 T_t / 8`, so the query fallback passes;
2. if no available query passes (`L x < T_t / 2` for all terminals), no terminal is active:
   every active challenger is an expandable frontier node;
3. hence one of the three legal steps always exists: stop (all bounds `≤ ε`), measure a
   terminal passing the gate, or expand an active frontier node. -/
theorem v13_b_legal_next_step (hV : Coercive V lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) {Nd : Type*} (term : Nd → Prop) (φ : Nd → n → ℝ)
    (c : Nd → ℝ) (y : Nd) (hy : term y) {ε b cmax νmax : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hc : ∀ x, term x → 0 < c x ∧ c x ≤ cmax) (hν : ∀ x, term x → qinv V (φ x) ≤ νmax)
    (hS : ∀ z, term z → φ z - φ y ∈ Set.range W.mulVec) (U dm : Nd → ℝ)
    (hcap : ∀ z, term z → U z ≤ dm z + b * Real.sqrt (qinv V (φ z - φ y)) + ε / 8)
    (hlead : ∀ z, term z → dm z ≤ ε / 8)
    (L : Nd → ℝ) (hL : ∀ x, L x ≤ crate V W (φ x) (c x))
    (hw : ∀ x, crate V W (φ x) (c x) - L x ≤ floorT (3 * ε / 4) b cmax νmax / 8) :
    (∀ z, term z → ε < U z →
      7 * floorT (3 * ε / 4) b cmax νmax / 8 < L y ∨
        7 * floorT (3 * ε / 4) b cmax νmax / 8 < L z) ∧
    ((∀ x, term x → L x < floorT (3 * ε / 4) b cmax νmax / 2) → ∀ z, ε < U z → ¬ term z) ∧
    ((∀ z, U z ≤ ε) ∨ (∃ x, term x ∧ floorT (3 * ε / 4) b cmax νmax / 2 ≤ L x) ∨
      ∃ z, ¬ term z ∧ ε < U z) := by
  have hcm : 0 < cmax := (hc y hy).1.trans_le (hc y hy).2
  have hνm : 0 ≤ νmax := (hV.qinv_nonneg hlam (φ y)).trans (hν y hy)
  have hT : 0 < floorT (3 * ε / 4) b cmax νmax := by
    unfold floorT
    positivity
  have hgate := contrast_gate hT (fun x => crate V W (φ x) (c x)) L hL hw
  have h1 : ∀ z, term z → ε < U z →
      7 * floorT (3 * ε / 4) b cmax νmax / 8 < L y ∨
        7 * floorT (3 * ε / 4) b cmax νmax / 8 < L z := by
    intro z hz hUz
    have hact : 3 * ε / 4 < b * Real.sqrt (qinv V (φ z - φ y)) :=
      active_reserve hUz (hcap z hz) (hlead z hz)
    rcases v13_b_floor hV hlam hW (φ y) (φ z) (hS z hz) (by positivity) hb hact
      (hc y hy).1 (hc z hz).1 (hc y hy).2 (hc z hz).2 (hν y hy) (hν z hz) with h | h
    · exact Or.inl (hgate.2.2.1 y h).1
    · exact Or.inr (hgate.2.2.1 z h).1
  have h2 : (∀ x, term x → L x < floorT (3 * ε / 4) b cmax νmax / 2) →
      ∀ z, ε < U z → ¬ term z := by
    intro hno z hUz hz
    rcases h1 z hz hUz with h | h
    · have := hno y hy; linarith
    · have := hno z hz; linarith
  refine ⟨h1, h2, ?_⟩
  by_cases hstop : ∀ z, U z ≤ ε
  · exact Or.inl hstop
  · push Not at hstop
    obtain ⟨z, hz⟩ := hstop
    by_cases hpass : ∃ x, term x ∧ floorT (3 * ε / 4) b cmax νmax / 2 ≤ L x
    · exact Or.inr (Or.inl hpass)
    · push Not at hpass
      exact Or.inr (Or.inr ⟨z, h2 hpass z hz, hz⟩)

/-- Non-vacuity of `v13_b_legal_next_step`: its hypotheses are jointly satisfiable.  With the
full contrast space (`W = 1`), exact rates (`L = J`), exact singleton caps and every node a
terminal, all hypotheses hold, and the conclusion reads: either the stopping check passes or
some available terminal passes the gate. -/
theorem v13_b_legal_next_step_exact (hV : Coercive V lam) (hlam : 0 < lam) {Nd : Type*}
    (φ : Nd → n → ℝ) (c : Nd → ℝ) (y : Nd) {ε b cmax νmax : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hc : ∀ x, 0 < c x ∧ c x ≤ cmax) (hν : ∀ x, qinv V (φ x) ≤ νmax) :
    (∀ z, b * Real.sqrt (qinv V (φ z - φ y)) + ε / 8 ≤ ε) ∨
      ∃ x, floorT (3 * ε / 4) b cmax νmax / 2 ≤ crate V (1 : Matrix n n ℝ) (φ x) (c x) := by
  have hcm : 0 < cmax := (hc y).1.trans_le (hc y).2
  have hνm : 0 ≤ νmax := (hV.qinv_nonneg hlam (φ y)).trans (hν y)
  have hT : 0 < floorT (3 * ε / 4) b cmax νmax := by
    unfold floorT
    positivity
  have h := (v13_b_legal_next_step hV hlam (W := (1 : Matrix n n ℝ))
    (fun u w h => by simpa using h) (fun _ : Nd => True) φ c y trivial hε hb
    (fun x _ => hc x) (fun x _ => hν x) (fun z _ => ⟨φ z - φ y, one_mulVec _⟩)
    (fun z => b * Real.sqrt (qinv V (φ z - φ y)) + ε / 8) (fun _ => 0)
    (fun z _ => by simp) (fun z _ => by positivity)
    (fun x => crate V (1 : Matrix n n ℝ) (φ x) (c x)) (fun _ => le_rfl)
    (fun x => by rw [sub_self]; positivity)).2.2
  rcases h with h | ⟨x, -, hx⟩ | ⟨z, hz, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx⟩
  · exact absurd trivial hz

/-- **Theorem `v13-b-termination`, "a returned action is correct on the simultaneous
confidence event"** (the analogue of `panel_sound` for the contrast safeguard).

`Tm` are the terminals of the finite DAG with true means `mean`, `under a z` says that `z`
lies below the root action `a`.  Materialized terminals (`mat`) have revealed features and
zero-residual linear means `φ_z ⬝ θ`.  At the stopping checkpoint the action `a` contains the
leader `y`; every materialized outside terminal carries a verified singleton cap
`Ucap z ≥ (φ_z - φ_y)ᵀ θ̂ + b ‖φ_z - φ_y‖_{V⁻¹}` and every other outside terminal is covered
by a frontier bound `Ufr v` that is sound on the confidence event (the "sound outside cover"
contract of the theorem).  If the stopping check passes (all caps and frontier bounds are
`≤ ε`) then on the confidence event `‖θ - θ̂‖_V ≤ b` the action `a` is `ε`-optimal: every
terminal of every action is beaten up to `ε` by a terminal below `a`. -/
theorem v13_b_sound (hV : Coercive V lam) (hlam : 0 < lam) {Tm Act Fr : Type*}
    (mean : Tm → ℝ) (under : Act → Tm → Prop) (mat : Tm → Prop) (φ : Tm → n → ℝ)
    (θ θh : n → ℝ) (hlin : ∀ z, mat z → mean z = φ z ⬝ᵥ θ) {b ε : ℝ} (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hconf : (θ - θh) ⬝ᵥ V *ᵥ (θ - θh) ≤ b ^ 2)
    (a : Act) (y : Tm) (hya : under a y) (hym : mat y) (Ucap : Tm → ℝ)
    (hcap : ∀ z, mat z → ¬ under a z →
      (φ z - φ y) ⬝ᵥ θh + b * Real.sqrt (qinv V (φ z - φ y)) ≤ Ucap z)
    (hstopT : ∀ z, mat z → ¬ under a z → Ucap z ≤ ε)
    (Ufr : Fr → ℝ) (hcover : ∀ z, ¬ mat z → ¬ under a z → ∃ v, mean z - mean y ≤ Ufr v)
    (hstopF : ∀ v, Ufr v ≤ ε) :
    ∀ a' z', under a' z' → ∃ z, under a z ∧ mean z' ≤ mean z + ε := by
  intro a' z' _
  by_cases hin : under a z'
  · exact ⟨z', hin, by linarith⟩
  refine ⟨y, hya, ?_⟩
  by_cases hm : mat z'
  · have hcs := mixed_cs hV hlam (φ z' - φ y) (θ - θh)
    have hq0 := hV.qinv_nonneg hlam (φ z' - φ y)
    have h1 : ((φ z' - φ y) ⬝ᵥ (θ - θh)) ^ 2 ≤
        (b * Real.sqrt (qinv V (φ z' - φ y))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq0]
      calc _ ≤ qinv V (φ z' - φ y) * ((θ - θh) ⬝ᵥ V *ᵥ (θ - θh)) := hcs
        _ ≤ qinv V (φ z' - φ y) * b ^ 2 := mul_le_mul_of_nonneg_left hconf hq0
        _ = b ^ 2 * qinv V (φ z' - φ y) := by ring
    have h2 := (abs_le_of_sq_le_sq' h1 (mul_nonneg hb (Real.sqrt_nonneg _))).2
    rw [dotProduct_sub] at h2
    have h3 : mean z' - mean y = (φ z' - φ y) ⬝ᵥ θ := by
      rw [hlin z' hm, hlin y hym, sub_dotProduct]
    linarith [hcap z' hm hin, hstopT z' hm hin]
  · obtain ⟨v, hv⟩ := hcover z' hm hin
    linarith [hstopF v]

end Legal

/-! ### `thm:intrinsic-contrast-unified` for a general symmetric `V_0 ⪰ λ I` -/

section General

open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
  {V V0 : Matrix n n ℝ} {lam : ℝ}

/-- Any injective `W` has a basis matrix `U` of the same range that is orthonormal in the
`V_0⁻¹` metric: `Σ_{V_0}(U) = Uᵀ V_0⁻¹ U = 1` (this replaces `Uᵀ U = 1` of
`exists_orthonormal`). -/
lemma exists_sig_orthonormal (hV0 : Coercive V0 lam) (hlam : 0 < lam) {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec) :
    ∃ U : Matrix n k ℝ, sig V0 U = 1 ∧ Function.Injective U.mulVec ∧
      Set.range U.mulVec = Set.range W.mulVec := by
  have hpd := sig_posDef hV0 hlam hW
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpd.posSemidef.nonneg
  have hC' : sig V0 W = Cᵀ * C := by
    rw [hC, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdet : IsUnit C.det := by
    have h := hpd.det_pos.ne'.isUnit
    rw [hC', Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_of_mul_isUnit_left h
  have hdetT : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have hUU : sig V0 (W * C⁻¹) = 1 := by
    have e : sig V0 (W * C⁻¹) = (C⁻¹)ᵀ * sig V0 W * C⁻¹ := by
      unfold sig
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, hC', transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetT]
  refine ⟨W * C⁻¹, hUU, ?_, ?_⟩
  · intro x y hxy
    have h1 : W *ᵥ (C⁻¹ *ᵥ x) = W *ᵥ (C⁻¹ *ᵥ y) := by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hxy
    have h2 := congrArg (fun z => C *ᵥ z) (hW h1)
    simp only [mulVec_mulVec] at h2
    rwa [Matrix.mul_nonsing_inv _ hdet, one_mulVec, one_mulVec] at h2
  · ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨C⁻¹ *ᵥ x, by rw [mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨C *ᵥ x, ?_⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- The variational (Schur complement) bound `xᵀ Σ_U(V)⁻¹ x ≤ yᵀ V y` for every `y` with
`Uᵀ y = x` (so `xᵀ Σ_U(V)⁻¹ x = min {yᵀ V y : Uᵀ y = x}`); no orthonormality of `U`. -/
lemma inv_sig_quad_le_of_constraint (hV : Coercive V lam) (hlam : 0 < lam) {U : Matrix n k ℝ}
    (hUi : Function.Injective U.mulVec) (y : n → ℝ) :
    (Uᵀ *ᵥ y) ⬝ᵥ (sig V U)⁻¹ *ᵥ (Uᵀ *ᵥ y) ≤ y ⬝ᵥ V *ᵥ y := by
  obtain ⟨x, hx⟩ : ∃ x, x = Uᵀ *ᵥ y := ⟨_, rfl⟩
  rw [← hx]
  set β := (sig V U)⁻¹ *ᵥ x with hβ
  have hSb : sig V U *ᵥ β = x := sig_mul_inv_mulVec hV hlam hUi x
  have ht : β ⬝ᵥ x = (U *ᵥ β) ⬝ᵥ y := by
    rw [hx, dotProduct_mulVec, vecMul_transpose]
  have hq : qinv V (U *ᵥ β) = β ⬝ᵥ x := by
    unfold qinv
    rw [← sig_bilin, hSb]
  have hcs := mixed_cs hV hlam (U *ᵥ β) y
  rw [← ht, hq] at hcs
  have ht0 : 0 ≤ β ⬝ᵥ x := by rw [← hq]; exact hV.qinv_nonneg hlam _
  rw [dotProduct_comm x β]
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hV.psd hlam _
  · exact le_of_mul_le_mul_left (by nlinarith) hpos

lemma dsg_quad (V0 : Matrix n n ℝ) (φ : ℕ → n → ℝ) (y : n → ℝ) :
    ∀ N : ℕ, y ⬝ᵥ dsg V0 φ N *ᵥ y = y ⬝ᵥ V0 *ᵥ y + ∑ j ∈ range N, (φ j ⬝ᵥ y) ^ 2
  | 0 => by simp [dsg_zero]
  | N + 1 => by
    rw [dsg_succ, add_mulVec, dotProduct_add, dsg_quad V0 φ y N, vecMulVec_self_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_comm y (φ N), sum_range_succ]
    ring

/-- `tr (Σ_U(V_N)⁻¹) ≤ k + N L² / λ` when `Σ_U(V_0) = 1`: plug the `V_0`-minimiser
`y_i = V_0⁻¹ U e_i` of the constraint `Uᵀ y = e_i` into `V_N`. -/
lemma trace_inv_sig_dsg_le (hV0 : Coercive V0 lam) (hlam : 0 < lam) {U : Matrix n k ℝ}
    (hU : sig V0 U = 1) (hUi : Function.Injective U.mulVec) (φ : ℕ → n → ℝ) {Lsq : ℝ}
    (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq) :
    ((sig (dsg V0 φ N) U)⁻¹).trace ≤ Fintype.card k + N * Lsq / lam := by
  have hN := dsg_coercive hV0 φ N
  have hdiag : ∀ i : k, (sig (dsg V0 φ N) U)⁻¹ i i ≤
      1 + ∑ j ∈ range N, (wvec V0 U (φ j) i) ^ 2 := by
    intro i
    set e : k → ℝ := Pi.single i 1 with he
    set y : n → ℝ := V0⁻¹ *ᵥ (U *ᵥ e) with hy
    have hUy : Uᵀ *ᵥ y = e := by
      rw [hy, mulVec_mulVec, mulVec_mulVec]
      show sig V0 U *ᵥ e = e
      rw [hU, one_mulVec]
    have h1 := inv_sig_quad_le_of_constraint hN hlam hUi y
    rw [hUy, dsg_quad] at h1
    have h2 : y ⬝ᵥ V0 *ᵥ y = 1 := by
      rw [hy, ← hV0.qinv_eq hlam]
      unfold qinv
      rw [← sig_bilin, hU, one_mulVec, he]
      simp
    have h3 : ∀ j, φ j ⬝ᵥ y = wvec V0 U (φ j) i := by
      intro j
      rw [hy, dotProduct_mulVec_symm hV0.inv_symm, ← wvec_dot, he]
      simp
    rw [h2] at h1
    simp only [h3] at h1
    exact (diag_eq_quad _ i).trans_le h1
  have hw : ∀ j < N, ∑ i, (wvec V0 U (φ j) i) ^ 2 ≤ Lsq / lam := by
    intro j hj
    have h1 : ∑ i, (wvec V0 U (φ j) i) ^ 2 = eta V0 U (φ j) := by
      unfold eta
      rw [hU, inv_one, one_mulVec]
      simp [dotProduct, sq]
    rw [h1]
    refine (eta_le_nu hV0 hlam hUi (φ j)).trans ((hV0.qinv_le hlam _).trans ?_)
    exact div_le_div_of_nonneg_right (hφ j hj) hlam.le
  calc ((sig (dsg V0 φ N) U)⁻¹).trace
      = ∑ i, (sig (dsg V0 φ N) U)⁻¹ i i := rfl
    _ ≤ ∑ i : k, (1 + ∑ j ∈ range N, (wvec V0 U (φ j) i) ^ 2) :=
        sum_le_sum fun i _ => hdiag i
    _ = Fintype.card k + ∑ j ∈ range N, ∑ i, (wvec V0 U (φ j) i) ^ 2 := by
        rw [sum_add_distrib, sum_comm]
        simp
    _ ≤ Fintype.card k + ∑ _j ∈ range N, Lsq / lam := by
        have := sum_le_sum fun j hj => hw j (mem_range.mp hj)
        linarith
    _ = Fintype.card k + N * Lsq / lam := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- **Proposition `thm:intrinsic-contrast-unified`, `eq:contrast-potential-bound`, for a
general symmetric `V_0 ⪰ λ I`** (the printed proof and `contrast_potential_bound` cover
`V_0 = λ I` only).  For `V_t = V_0 + ∑_{s<t} φ_s φ_sᵀ`, `‖φ‖² ≤ L_φ²`, and any basis `W_*`
of a `k_*`-dimensional space (`k_* > 0`),
`log (det Σ_*(V_0) / det Σ_*(V_n)) ≤ k_* log (1 + n L_φ² / (λ k_*))`.

Proof: pass to a basis `U` with `Σ_{V_0}(U) = 1` (`exists_sig_orthonormal`), bound
`tr Σ_U(V_n)⁻¹ ≤ k_* + n L² / λ` through the variational formula
(`trace_inv_sig_dsg_le`), and apply AM--GM (`det_le_trace_div_pow`). -/
theorem contrast_potential_bound_general [Nonempty k] (hV0 : Coercive V0 lam) (hlam : 0 < lam)
    {Lsq : ℝ} (hL : 0 ≤ Lsq) (φ : ℕ → n → ℝ) (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec) :
    Real.log ((sig V0 Ws).det / (sig (dsg V0 φ N) Ws).det) ≤
      Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) := by
  obtain ⟨U, hU, hUi, hUr⟩ := exists_sig_orthonormal hV0 hlam hWs
  have hk : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hsw : Real.log ((sig V0 Ws).det / (sig (dsg V0 φ N) Ws).det) =
      Real.log ((sig V0 U).det / (sig (dsg V0 φ N) U).det) := by
    rw [← sum_cinfo_telescope hV0 hlam hWs φ N, ← sum_cinfo_telescope hV0 hlam hUi φ N]
    refine sum_congr rfl fun j _ => ?_
    exact le_antisymm (cinfo_mono (dsg_coercive hV0 φ j) hlam hWs hUi hUr.ge (φ j))
      (cinfo_mono (dsg_coercive hV0 φ j) hlam hUi hWs hUr.le (φ j))
  rw [hsw, hU, det_one]
  have hN := dsg_coercive hV0 φ N
  have hpdN := sig_posDef hN hlam hUi
  have hdN := sig_det_pos hN hlam hUi
  have hinvpd := hpdN.inv
  have hsymm : ((sig (dsg V0 φ N) U)⁻¹)ᵀ = (sig (dsg V0 φ N) U)⁻¹ := by
    rw [transpose_nonsing_inv, sig_symm hN]
  have hpsd : ∀ x : k → ℝ, 0 ≤ x ⬝ᵥ (sig (dsg V0 φ N) U)⁻¹ *ᵥ x := by
    intro x
    have := hinvpd.posSemidef.dotProduct_mulVec_nonneg x
    rwa [star_trivial] at this
  have hamgm := det_le_trace_div_pow hsymm hpsd
  have htr := trace_inv_sig_dsg_le hV0 hlam hU hUi φ N hφ
  have htr0 : 0 ≤ ((sig (dsg V0 φ N) U)⁻¹).trace := hinvpd.posSemidef.trace_nonneg
  have hdetinv : ((sig (dsg V0 φ N) U)⁻¹).det = ((sig (dsg V0 φ N) U).det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hdetinv] at hamgm
  have hc : 0 < 1 + N * Lsq / (lam * Fintype.card k) := by positivity
  rw [← Real.log_pow]
  refine Real.log_le_log (div_pos one_pos hdN) ?_
  rw [one_div]
  refine hamgm.trans ?_
  refine pow_le_pow_left₀ (div_nonneg htr0 hk.le) ?_ _
  rw [div_le_iff₀ hk]
  refine htr.trans (le_of_eq ?_)
  field_simp

/-- **Proposition `thm:intrinsic-contrast-unified` for a general symmetric `V_0 ⪰ λ I`**
(`intrinsic_contrast_unified` is the case `V_0 = λ I` of the printed statement; the audit
asks for the general prior precision, for which the printed proof does not apply).

Setting: `V_t = V_0 + ∑_{s<t} φ_{x_s} φ_{x_s}ᵀ` (`dsg V0 φ t`), `V_0` symmetric with
`V_0 ⪰ λ I` (`Coercive V0 lam`), `‖φ‖² ≤ L_φ²`; at measurement `t` the revealed contrast
space is `C_t = range (W t)`; `W_*` is a basis of a `k_*`-dimensional space (`k_* > 0`)
containing every `C_t`.  The three clauses are those of `intrinsic_contrast_unified`:

1. (`eq:contrast-one-step-gain`) `Δ_C(x) = log (det I_{C,t+1} / det I_{C,t})
   = log (1 + s_x / (1 + r_x))`, `r_x = ν_x - s_x = min_v ‖φ_x - U v‖²_{V⁻¹}`;
2. (`eq:contrast-potential-bound`) `∑_t Δ_{C_t}(x_t) ≤ k_* log (1 + n L_φ² / (λ k_*))`, from
   `v13_b_final_span` and `contrast_potential_bound_general`;
3. (`eq:intrinsic-sample-bound`) the sample bound for the cost-normalized gate, with the same
   hypotheses as in `intrinsic_contrast_unified`. -/
theorem intrinsic_contrast_unified_general [Nonempty k] (hV0 : Coercive V0 lam) (hlam : 0 < lam)
    {Lsq : ℝ} (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ) (N : ℕ) (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ} (hWs : Function.Injective Ws.mulVec)
    (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j < N, Function.Injective (W j).mulVec)
    (hsub : ∀ j < N, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) :
    (∀ j < N, ∀ ψ : n → ℝ,
      cinfo (dsg V0 φ j) (W j) ψ =
        Real.log (((sig (dsg V0 φ j + vecMulVec ψ ψ) (W j))⁻¹).det /
          ((sig (dsg V0 φ j) (W j))⁻¹).det) ∧
      cinfo (dsg V0 φ j) (W j) ψ =
        Real.log (1 + eta (dsg V0 φ j) (W j) ψ /
          (1 + (qinv (dsg V0 φ j) ψ -
            eta (dsg V0 φ j) (W j) ψ))) ∧
      (∃ v, qinv (dsg V0 φ j) (ψ - W j *ᵥ v) =
        qinv (dsg V0 φ j) ψ -
          eta (dsg V0 φ j) (W j) ψ) ∧
      ∀ v, qinv (dsg V0 φ j) ψ -
          eta (dsg V0 φ j) (W j) ψ ≤
        qinv (dsg V0 φ j) (ψ - W j *ᵥ v)) ∧
    ∑ j ∈ range N, cinfo (dsg V0 φ j) (W j) (φ j) ≤
      Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) ∧
    ∀ (c : ℕ → ℝ) (cmin cmax ε βbar κ ϑ : ℝ) (β : ℕ → ℝ) (φz φy : ℕ → n → ℝ) (cz cy : ℕ → ℝ),
      0 < cmin → 0 < ε → 0 < ϑ → 0 ≤ κ →
      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j < N, 0 < cz j ∧ cz j ≤ cmax) → (∀ j < N, 0 < cy j ∧ cy j ≤ cmax) →
      (∀ j < N, 0 < β j ∧ β j ≤ βbar) →
      (∀ j < N, (ε / (2 * β j)) ^ 2 <
        eta (dsg V0 φ j) (W j) (φz j - φy j)) →
      (∀ j < N, qinv (dsg V0 φ j) (φz j) -
          eta (dsg V0 φ j) (W j) (φz j) ≤ κ ∧
        qinv (dsg V0 φ j) (φy j) -
          eta (dsg V0 φ j) (W j) (φy j) ≤ κ) →
      (∀ j < N,
        ϑ * (cinfo (dsg V0 φ j) (W j) (φz j) / cz j) ≤
          cinfo (dsg V0 φ j) (W j) (φ j) / c j ∧
        ϑ * (cinfo (dsg V0 φ j) (W j) (φy j) / cy j) ≤
          cinfo (dsg V0 φ j) (W j) (φ j) / c j) →
      (N : ℝ) ≤ Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) /
        (ϑ * cmin / cmax * Real.log (1 + ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)))) := by
  have hsum : ∑ j ∈ range N, cinfo (dsg V0 φ j) (W j) (φ j) ≤
      Fintype.card k * Real.log (1 + N * Lsq / (lam * Fintype.card k)) := by
    refine le_trans ?_ (contrast_potential_bound_general hV0 hlam hL φ N hφ hWs)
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
      cinfo (dsg V0 φ j) (W j) (φ j) := by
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
        (ε / (2 * β j)) ^ 2 / 4 < eta (dsg V0 φ j) (W j) ψ →
        qinv (dsg V0 φ j) ψ -
          eta (dsg V0 φ j) (W j) ψ ≤ κ →
        ϑ * (cinfo (dsg V0 φ j) (W j) ψ / cψ) ≤
          cinfo (dsg V0 φ j) (W j) (φ j) / c j →
        ϑ * cmin / cmax * G0 ≤ cinfo (dsg V0 φ j) (W j) (φ j) := by
      intro ψ cψ hcψ hcψ' hs hr hg
      have hηle := eta_le_nu hVj hlam hWj ψ
      have hgain : G0 ≤ cinfo (dsg V0 φ j) (W j) ψ := by
        rw [cinfo_eq_gain hVj hlam hWj, hG0]
        refine Real.log_le_log (by positivity) ?_
        have h1 : ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)) = ε ^ 2 / (16 * βbar ^ 2) / (1 + κ) := by
          rw [div_div]
        rw [h1]
        have h2 : ε ^ 2 / (16 * βbar ^ 2) / (1 + κ) ≤
            eta (dsg V0 φ j) (W j) ψ /
              (1 + (qinv (dsg V0 φ j) ψ -
                eta (dsg V0 φ j) (W j) ψ)) :=
          div_le_div₀ (eta_nonneg hVj hlam hWj ψ) (by linarith) (by linarith) (by linarith)
        linarith
      have h3 : G0 / cmax ≤ cinfo (dsg V0 φ j) (W j) ψ / cψ :=
        div_le_div₀ (cinfo_nonneg hVj hlam hWj ψ) hgain hcψ hcψ'
      have h4 : ϑ * (G0 / cmax) ≤
          cinfo (dsg V0 φ j) (W j) (φ j) / c j :=
        (mul_le_mul_of_nonneg_left h3 hϑ.le).trans hg
      rw [le_div_iff₀ hcj] at h4
      have h5 : ϑ * (G0 / cmax) * cmin ≤ ϑ * (G0 / cmax) * c j :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      calc ϑ * cmin / cmax * G0 = ϑ * (G0 / cmax) * cmin := by ring
        _ ≤ _ := h5.trans h4
    by_cases hz : (ε / (2 * β j)) ^ 2 / 4 <
        eta (dsg V0 φ j) (W j) (φz j)
    · exact key (φz j) (cz j) (hcz j hjN).1 (hcz j hjN).2 hz (hres j hjN).1 (hgate j hjN).1
    · have hy : (ε / (2 * β j)) ^ 2 / 4 <
          eta (dsg V0 φ j) (W j) (φy j) := by
        push Not at hz
        linarith
      exact key (φy j) (cy j) (hcy j hjN).1 (hcy j hjN).2 hy (hres j hjN).2 (hgate j hjN).2
  calc (N : ℝ) * (ϑ * cmin / cmax * G0) = ∑ _j ∈ range N, ϑ * cmin / cmax * G0 := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hper

end General

/-! ### `thm:factor-frontier`: the transition count as a cardinality; bin-mass enclosures -/

section FrontierCount

open Classical
open JointRootCert.NewV13e
open scoped ENNReal

variable {C : Type*} [Fintype C]

/-- The distinct thresholds `t_{k1} < ⋯ < t_{k q_k}` of row `k` (so `q_k = (thrN rows t k).card`). -/
noncomputable def thrN (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (k : ℕ) : Finset ℝ :=
  (Finset.univ.filter fun c => k ∈ rows c).image fun c => t c k

/-- The index of the bin of row `k` containing `y`, for the partition
`(-∞, t_{k1}], (t_{k1}, t_{k2}], …, (t_{k q_k}, ∞)`: the number of thresholds strictly below
`y`, a number in `{0, …, q_k}`. -/
noncomputable def binIdx (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (k : ℕ) (y : ℝ) : ℕ :=
  ((thrN rows t k).filter fun τ => τ < y).card

/-- The (zero-based) rank of the threshold of clause `c` among the thresholds of row `k`. -/
noncomputable def thrRank (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (c : C) (k : ℕ) : ℕ :=
  ((thrN rows t k).filter fun τ => τ < t c k).card

variable {rows : C → Finset ℕ} {t : C → ℕ → ℝ} {f l : C → ℕ}

lemma binIdx_le (k : ℕ) (y : ℝ) : binIdx rows t k y ≤ (thrN rows t k).card :=
  Finset.card_filter_le _ _

/-- "A strict test `X_i > t_{ij}` holds exactly in bins of index at least `j`": the test of
clause `c` at row `k` passes iff the bin index of the row value exceeds the rank of its
threshold. -/
lemma lt_iff_rank_lt {c : C} {k : ℕ} (hk : k ∈ rows c) (y : ℝ) :
    t c k < y ↔ thrRank rows t c k < binIdx rows t k y := by
  have hmem : t c k ∈ thrN rows t k :=
    Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  constructor
  · intro h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨t c k, Finset.mem_filter.mpr ⟨hmem, h⟩,
        fun h' => lt_irrefl _ (Finset.mem_filter.mp h').2⟩
    · intro τ hτ
      have := Finset.mem_filter.mp hτ
      exact Finset.mem_filter.mpr ⟨this.1, this.2.trans h⟩
  · intro h
    by_contra hcon
    push Not at hcon
    have hle : binIdx rows t k y ≤ thrRank rows t c k :=
      Finset.card_le_card fun τ hτ => by
        have := Finset.mem_filter.mp hτ
        exact Finset.mem_filter.mpr ⟨this.1, this.2.trans_le hcon⟩
    omega

/-- The clauses passing (or not tested at) row `k` when the row value lies in bin `j`. -/
noncomputable def psetBin (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (k j : ℕ) : Finset C :=
  Finset.univ.filter fun c => k ∈ rows c → thrRank rows t c k < j

lemma pset_eq_psetBin (k : ℕ) (y : ℝ) :
    pset rows t k y = psetBin rows t k (binIdx rows t k y) := by
  ext c
  simp only [pset, psetBin, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h hk
    exact (lt_iff_rank_lt hk y).mp (h hk)
  · intro h hk
    exact (lt_iff_rank_lt hk y).mpr (h hk)

/-- The transition function of the frontier diagram on bins: reading bin `j` of row `k`. -/
noncomputable def fstepBin (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (k j : ℕ) :
    Option (Finset C) → Option (Finset C)
  | none => none
  | some A => fnext f l k A (psetBin rows t k j)

/-- The diagram depends on the row value only through its bin. -/
lemma fstep_eq_fstepBin (k : ℕ) (y : ℝ) (σ : Option (Finset C)) :
    fstep rows t f l k y σ = fstepBin rows t f l k (binIdx rows t k y) σ := by
  cases σ with
  | none => rfl
  | some A =>
    show fnext f l k A (pset rows t k y) = _
    rw [pset_eq_psetBin]
    rfl

/-- The transitions at row `i` that are executed by some input and do not leave the absorbing
accepting state: triples (non-accepting source state, bin, target state). -/
def execTrans (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (i : ℕ) :
    Set (Finset C × ℕ × Option (Finset C)) :=
  {τ | ∃ x : ℕ → ℝ, frun rows t f l x i = some τ.1 ∧ binIdx rows t i (x i) = τ.2.1 ∧
    frun rows t f l x (i + 1) = τ.2.2}

/-- The set of executed transitions of the frontier diagram over the rows `0, …, m - 1`,
excluding those from the absorbing state: `(row, source state, bin, target state)`. -/
def execTransAll (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (m : ℕ) :
    Set (ℕ × Finset C × ℕ × Option (Finset C)) :=
  {τ | τ.1 < m ∧ τ.2 ∈ execTrans rows t f l τ.1}

lemma execTrans_subset (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i) (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ c, f c ≤ l c) (i : ℕ) :
    execTrans rows t f l i ⊆
      ↑(((frontier f l i).powerset ×ˢ Finset.range ((thrN rows t i).card + 1)).image
        fun a : Finset C × ℕ => (a.1, a.2, fstepBin rows t f l i a.2 (some a.1))) := by
  rintro ⟨A, j, σ'⟩ ⟨x, hA, hj, hσ⟩
  simp only at hA hj hσ
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(A, j), Finset.mem_product.mpr ⟨(frun_state_subset hf hl hfl x i hA).1, ?_⟩, ?_⟩
  · rw [← hj]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (binIdx_le _ _))
  · have h1 : frun rows t f l x (i + 1) =
        fstep rows t f l i (x i) (frun rows t f l x i) := rfl
    rw [h1, hA, fstep_eq_fstepBin, hj] at hσ
    simp only [hσ]

/-- **Theorem `thm:factor-frontier`, the transition count as a cardinality.**  The set of
executed transitions of the frontier diagram at row `i` (excluding the absorbing state) is
finite, with at most `(q_i + 1) 2^{|𝓕_{i-1}|}` elements (`frontier f l i` is the manuscript's
`𝓕_{i-1}`, the clauses crossing the cut before row `i`). -/
theorem execTrans_ncard_le (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i) (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ c, f c ≤ l c) (i : ℕ) :
    (execTrans rows t f l i).Finite ∧
      (execTrans rows t f l i).ncard ≤
        ((thrN rows t i).card + 1) * 2 ^ (frontier f l i).card := by
  have hsub := execTrans_subset (t := t) hf hl hfl i
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_powerset, Finset.card_range, mul_comm]

/-- **Theorem `thm:factor-frontier`, transition count.**  The set of all executed transitions
of the frontier diagram over `m` rows, excluding the absorbing state, is finite and its
cardinality is at most `𝓛 = ∑_i (q_i + 1) 2^{|𝓕_{i-1}|} ≤ 2^w ∑_i (q_i + 1)`, where `q_i` is
the number of distinct thresholds of row `i` and `w` bounds the frontier sizes.  (The second
inequality is `transition_count_le`; here the count is a genuine cardinality.) -/
theorem transition_count_card (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i)
    (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c) (hfl : ∀ c, f c ≤ l c) (m : ℕ) {w : ℕ}
    (hw : ∀ i < m, (frontier f l i).card ≤ w) :
    (execTransAll rows t f l m).Finite ∧
      (execTransAll rows t f l m).ncard ≤
        ∑ i ∈ Finset.range m, ((thrN rows t i).card + 1) * 2 ^ (frontier f l i).card ∧
      ∑ i ∈ Finset.range m, ((thrN rows t i).card + 1) * 2 ^ (frontier f l i).card ≤
        2 ^ w * ∑ i ∈ Finset.range m, ((thrN rows t i).card + 1) := by
  set T : ℕ → Finset (Finset C × ℕ × Option (Finset C)) := fun i =>
    ((frontier f l i).powerset ×ˢ Finset.range ((thrN rows t i).card + 1)).image
      fun a : Finset C × ℕ => (a.1, a.2, fstepBin rows t f l i a.2 (some a.1)) with hT
  have hsub : execTransAll rows t f l m ⊆
      ↑((Finset.range m).biUnion fun i => (T i).image (Prod.mk i)) := by
    rintro ⟨i, τ⟩ ⟨hi, hτ⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_range.mpr hi, Finset.mem_image.mpr
      ⟨τ, execTrans_subset (t := t) hf hl hfl i hτ, rfl⟩⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_,
    transition_count_le m (fun i => (thrN rows t i).card) (fun i => (frontier f l i).card) hw⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_powerset, Finset.card_range, mul_comm]

/-! #### Propagation of bin masses and the `∑ r_i` enclosure bound -/

/-- The one-row transition kernel on bin masses: the mass of the bins of row `k` leading from
state `σ` to state `σ'`. -/
noncomputable def fker (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ) (p : ℕ → ℕ → ℝ)
    (k : ℕ) (σ σ' : Option (Finset C)) : ℝ :=
  ∑ j ∈ (Finset.range ((thrN rows t k).card + 1)).filter
    (fun j => fstepBin rows t f l k j σ = σ'), p k j

/-- The forward propagation of the diagram written with row-bin masses `p k j` (the form in
which the diagram is evaluated: "propagating independent row-bin probabilities"). -/
noncomputable def fdpBin (rows : C → Finset ℕ) (t : C → ℕ → ℝ) (f l : C → ℕ)
    (p : ℕ → ℕ → ℝ) : ℕ → Option (Finset C) → ℝ
  | 0, σ => if σ = some ∅ then 1 else 0
  | k + 1, σ' => ∑ σ, fdpBin rows t f l p k σ * fker rows t f l p k σ σ'

lemma fker_sum (p : ℕ → ℕ → ℝ) (k : ℕ) (σ : Option (Finset C)) :
    ∑ σ', fker rows t f l p k σ σ' = ∑ j ∈ Finset.range ((thrN rows t k).card + 1), p k j := by
  unfold fker
  exact Finset.sum_fiberwise _ _ _

lemma fdpBin_nonneg {p : ℕ → ℕ → ℝ} (hp : ∀ i j, 0 ≤ p i j) :
    ∀ (k : ℕ) (σ : Option (Finset C)), 0 ≤ fdpBin rows t f l p k σ := by
  intro k
  induction k with
  | zero =>
    intro σ
    show 0 ≤ (if σ = some ∅ then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  | succ k ih =>
    intro σ'
    exact Finset.sum_nonneg fun σ _ =>
      mul_nonneg (ih σ) (Finset.sum_nonneg fun j _ => hp k j)

lemma fdpBin_sum {p : ℕ → ℕ → ℝ} {m : ℕ}
    (hp1 : ∀ i < m, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), p i j = 1) :
    ∀ k ≤ m, ∑ σ, fdpBin rows t f l p k σ = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    show ∑ σ : Option (Finset C), (if σ = some ∅ then (1 : ℝ) else 0) = 1
    simp
  | succ k ih =>
    intro hk
    show ∑ σ', ∑ σ, fdpBin rows t f l p k σ * fker rows t f l p k σ σ' = 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fker_sum, hp1 k (by omega), mul_one]
    exact ih (by omega)

lemma fdpBin_l1_step {p p' : ℕ → ℕ → ℝ} (hp0 : ∀ i j, 0 ≤ p i j) (hp'0 : ∀ i j, 0 ≤ p' i j)
    (k : ℕ) (hp1 : ∑ j ∈ Finset.range ((thrN rows t k).card + 1), p k j = 1)
    (hsum' : ∑ σ, fdpBin rows t f l p' k σ = 1) :
    ∑ σ', |fdpBin rows t f l p (k + 1) σ' - fdpBin rows t f l p' (k + 1) σ'| ≤
      ∑ σ, |fdpBin rows t f l p k σ - fdpBin rows t f l p' k σ| +
        ∑ j ∈ Finset.range ((thrN rows t k).card + 1), |p k j - p' k j| := by
  have hK0 : ∀ σ σ', 0 ≤ fker rows t f l p k σ σ' := fun σ σ' =>
    Finset.sum_nonneg fun j _ => hp0 k j
  have hπ'0 := fdpBin_nonneg (rows := rows) (t := t) (f := f) (l := l) hp'0 k
  have hKd : ∀ σ σ', |fker rows t f l p k σ σ' - fker rows t f l p' k σ σ'| ≤
      fker rows t f l (fun i j => |p i j - p' i j|) k σ σ' := by
    intro σ σ'
    unfold fker
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hpt : ∀ σ', |fdpBin rows t f l p (k + 1) σ' - fdpBin rows t f l p' (k + 1) σ'| ≤
      ∑ σ, (|fdpBin rows t f l p k σ - fdpBin rows t f l p' k σ| * fker rows t f l p k σ σ' +
        fdpBin rows t f l p' k σ * fker rows t f l (fun i j => |p i j - p' i j|) k σ σ') := by
    intro σ'
    show |∑ σ, fdpBin rows t f l p k σ * fker rows t f l p k σ σ' -
      ∑ σ, fdpBin rows t f l p' k σ * fker rows t f l p' k σ σ'| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have e : fdpBin rows t f l p k σ * fker rows t f l p k σ σ' -
        fdpBin rows t f l p' k σ * fker rows t f l p' k σ σ' =
        (fdpBin rows t f l p k σ - fdpBin rows t f l p' k σ) * fker rows t f l p k σ σ' +
          fdpBin rows t f l p' k σ *
            (fker rows t f l p k σ σ' - fker rows t f l p' k σ σ') := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hK0 σ σ')]
    · rw [abs_mul, abs_of_nonneg (hπ'0 σ)]
      exact mul_le_mul_of_nonneg_left (hKd σ σ') (hπ'0 σ)
  calc ∑ σ', |fdpBin rows t f l p (k + 1) σ' - fdpBin rows t f l p' (k + 1) σ'|
      ≤ ∑ σ', ∑ σ, (|fdpBin rows t f l p k σ - fdpBin rows t f l p' k σ| *
            fker rows t f l p k σ σ' +
          fdpBin rows t f l p' k σ * fker rows t f l (fun i j => |p i j - p' i j|) k σ σ') :=
        Finset.sum_le_sum fun σ' _ => hpt σ'
    _ = ∑ σ, (|fdpBin rows t f l p k σ - fdpBin rows t f l p' k σ| *
            ∑ σ', fker rows t f l p k σ σ' +
          fdpBin rows t f l p' k σ *
            ∑ σ', fker rows t f l (fun i j => |p i j - p' i j|) k σ σ') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
        simp only [fker_sum, hp1, mul_one]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum', one_mul]

/-- `ℓ¹` stability of the propagated state distribution under a change of the bin masses of
the rows (one independent row distribution replaced at a time): no factor for the number of
paths. -/
theorem fdpBin_perturb {p p' : ℕ → ℕ → ℝ} (hp0 : ∀ i j, 0 ≤ p i j) (hp'0 : ∀ i j, 0 ≤ p' i j)
    (m : ℕ) (hp1 : ∀ i < m, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), p i j = 1)
    (hp'1 : ∀ i < m, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), p' i j = 1) :
    ∀ k ≤ m, ∑ σ, |fdpBin rows t f l p k σ - fdpBin rows t f l p' k σ| ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), |p i j - p' i j| := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [fdpBin]
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    exact (fdpBin_l1_step hp0 hp'0 k (hp1 k (by omega))
      (fdpBin_sum hp'1 k (by omega))).trans (add_le_add (ih (by omega)) le_rfl)

/-- **Theorem `thm:factor-frontier`, third paragraph of the proof: total-variation
perturbation of the diagram probability.**  Replacing the row-bin distributions `p i ·` by
`p' i ·` changes the acceptance probability computed by the diagram by at most
`∑_i TV(p_i, p'_i) = ∑_i ½ ∑_j |p_{ij} - p'_{ij}|`. -/
theorem fdpBin_accept_perturb {p p' : ℕ → ℕ → ℝ} (hp0 : ∀ i j, 0 ≤ p i j)
    (hp'0 : ∀ i j, 0 ≤ p' i j) (m : ℕ)
    (hp1 : ∀ i < m, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), p i j = 1)
    (hp'1 : ∀ i < m, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), p' i j = 1) :
    |fdpBin rows t f l p m none - fdpBin rows t f l p' m none| ≤
      ∑ i ∈ Finset.range m,
        (1 / 2) * ∑ j ∈ Finset.range ((thrN rows t i).card + 1), |p i j - p' i j| := by
  have hD := fdpBin_perturb (rows := rows) (t := t) (f := f) (l := l) hp0 hp'0 m hp1 hp'1 m le_rfl
  set d : Option (Finset C) → ℝ := fun σ =>
    fdpBin rows t f l p m σ - fdpBin rows t f l p' m σ with hd
  have hsum0 : ∑ σ, d σ = 0 := by
    simp only [hd, Finset.sum_sub_distrib]
    rw [fdpBin_sum hp1 m le_rfl, fdpBin_sum hp'1 m le_rfl, sub_self]
  have h1 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ none)
  have h2 := Finset.add_sum_erase Finset.univ (fun σ => |d σ|) (Finset.mem_univ none)
  have h3 : |∑ σ ∈ Finset.univ.erase none, d σ| ≤ ∑ σ ∈ Finset.univ.erase none, |d σ| :=
    Finset.abs_sum_le_sum_abs _ _
  have h4 : d none = -∑ σ ∈ Finset.univ.erase none, d σ := by linarith
  have h5 : |d none| ≤ ∑ σ ∈ Finset.univ.erase none, |d σ| := by
    rw [h4, abs_neg]
    exact h3
  have h6 : ∑ σ, |d σ| ≤
      ∑ i ∈ Finset.range m,
        ∑ j ∈ Finset.range ((thrN rows t i).card + 1), |p i j - p' i j| := hD
  rw [← Finset.mul_sum]
  show |d none| ≤ _
  linarith

/-- "Validated lower bin masses `l_{ij}` can be normalized by adding their residual
`r_i = 1 - ∑_j l_{ij}` to one bin.  Their total variation error is at most `r_i`": for true
masses `p` summing to one over `s` and lower bounds `lo ≤ p`, the normalized vector
`lo + r 1_{j₀}` is a probability vector with `∑_j |p_j - (lo_j + r 1_{j = j₀})| ≤ 2 r`. -/
lemma normalize_lower {s : Finset ℕ} {j0 : ℕ} (hj0 : j0 ∈ s) (p lo : ℕ → ℝ)
    (hlo : ∀ j ∈ s, lo j ≤ p j) (hp1 : ∑ j ∈ s, p j = 1) {r : ℝ}
    (hr : r = 1 - ∑ j ∈ s, lo j) :
    0 ≤ r ∧ ∑ j ∈ s, (lo j + if j = j0 then r else 0) = 1 ∧
      ∑ j ∈ s, |p j - (lo j + if j = j0 then r else 0)| ≤ 2 * r := by
  have hsplit := Finset.add_sum_erase s (fun j => p j - lo j) hj0
  have hrsum : r = ∑ j ∈ s, (p j - lo j) := by
    rw [Finset.sum_sub_distrib, hp1, hr]
  have herase : 0 ≤ ∑ j ∈ s.erase j0, (p j - lo j) :=
    Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hlo j (Finset.mem_of_mem_erase hj))
  have hd0 : 0 ≤ p j0 - lo j0 := sub_nonneg.mpr (hlo j0 hj0)
  have hr0 : 0 ≤ r := by
    rw [hrsum]
    exact Finset.sum_nonneg fun j hj => sub_nonneg.mpr (hlo j hj)
  refine ⟨hr0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' s j0 (fun _ => r), ite_eq_left hj0, hr]
    ring
  · rw [← Finset.add_sum_erase s _ hj0]
    have h1 : ∑ j ∈ s.erase j0, |p j - (lo j + if j = j0 then r else 0)| =
        ∑ j ∈ s.erase j0, (p j - lo j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), add_zero,
        abs_of_nonneg (sub_nonneg.mpr (hlo j (Finset.mem_of_mem_erase hj)))]
    have h2 : |p j0 - (lo j0 + if j0 = j0 then r else 0)| = r - (p j0 - lo j0) := by
      rw [ite_eq_left rfl]
      have : p j0 - (lo j0 + r) ≤ 0 := by linarith
      rw [abs_of_nonpos this]
      ring
    simp only at h1 h2 ⊢
    rw [h1, h2]
    linarith

lemma measurable_binIdx (k : ℕ) : Measurable (binIdx rows t k) := by
  have h : binIdx rows t k = fun y => ∑ τ ∈ thrN rows t k, if τ < y then 1 else 0 := by
    funext y
    exact Finset.card_filter _ _
  rw [h]
  exact Finset.measurable_sum _ fun τ _ =>
    Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma measurableSet_bin (k j : ℕ) : MeasurableSet {y : ℝ | binIdx rows t k y = j} :=
  measurable_binIdx k (measurableSet_singleton j)

lemma measure_bins (ρ : Measure ℝ) (k : ℕ) (J : Finset ℕ) :
    ρ {y | binIdx rows t k y ∈ J} = ∑ j ∈ J, ρ {y | binIdx rows t k y = j} := by
  rw [← measure_biUnion_finset]
  · congr 1
    ext y
    simp
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun y hi hj => hij (hi.symm.trans hj)
  · exact fun j _ => measurableSet_bin k j

/-- The bin masses of a probability law on a row sum to one. -/
lemma sum_binmass (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (k : ℕ) :
    ∑ j ∈ Finset.range ((thrN rows t k).card + 1),
      (ρ {y | binIdx rows t k y = j}).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), ← measure_bins]
  have : {y : ℝ | binIdx rows t k y ∈ Finset.range ((thrN rows t k).card + 1)} = Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_univ, iff_true]
    exact Nat.lt_succ_of_le (binIdx_le _ _)
  rw [this, measure_univ, ENNReal.toReal_one]

/-- The measure-valued propagation `fdp` of `NewV13e` is the bin-mass propagation `fdpBin`
applied to the bin masses `ρ_i(bin j)`: the diagram is evaluated from row-bin probabilities
only. -/
theorem fdp_toReal_eq_fdpBin (ρ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (ρ i)] :
    ∀ (k : ℕ) (σ : Option (Finset C)), fdp rows t f l ρ k σ ≠ ∞ ∧
      (fdp rows t f l ρ k σ).toReal =
        fdpBin rows t f l (fun i j => (ρ i {y | binIdx rows t i y = j}).toReal) k σ := by
  intro k
  induction k with
  | zero =>
    intro σ
    by_cases h : σ = some ∅ <;> simp [fdp, fdpBin, h]
  | succ k ih =>
    intro σ'
    have hset : ∀ σ, ρ k {y | fstep rows t f l k y σ = σ'} =
        ∑ j ∈ (Finset.range ((thrN rows t k).card + 1)).filter
          (fun j => fstepBin rows t f l k j σ = σ'), ρ k {y | binIdx rows t k y = j} := by
      intro σ
      rw [← measure_bins]
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range]
      rw [fstep_eq_fstepBin]
      exact ⟨fun h => ⟨Nat.lt_succ_of_le (binIdx_le _ _), h⟩, fun h => h.2⟩
    have hne : ∀ σ, fdp rows t f l ρ k σ * ρ k {y | fstep rows t f l k y σ = σ'} ≠ ∞ :=
      fun σ => ENNReal.mul_ne_top (ih σ).1 (measure_ne_top _ _)
    constructor
    · show (∑ σ, fdp rows t f l ρ k σ * ρ k {y | fstep rows t f l k y σ = σ'}) ≠ ∞
      exact ENNReal.sum_ne_top.mpr fun σ _ => hne σ
    · show (∑ σ, fdp rows t f l ρ k σ * ρ k {y | fstep rows t f l k y σ = σ'}).toReal =
        ∑ σ, fdpBin rows t f l (fun i j => (ρ i {y | binIdx rows t i y = j}).toReal) k σ *
          fker rows t f l (fun i j => (ρ i {y | binIdx rows t i y = j}).toReal) k σ σ'
      rw [ENNReal.toReal_sum (fun σ _ => hne σ)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [ENNReal.toReal_mul, (ih σ).2, hset σ,
        ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
      rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Theorem `thm:factor-frontier`, enclosure propagation (`∑ r_i` bound).**  Independent
rows `X k`, `k < m`, clauses with first and last rows `f c ≤ l c < m`.  Let `lo i j ≥ 0` be
validated lower bounds of the true bin masses `P(X_i ∈ bin j)` of row `i`, with residual
`r_i = 1 - ∑_j lo i j`, normalized by adding the residual to the bin `j0 i`.  Then the
diagram evaluated on the normalized masses differs from the exact union probability
`P(X ∈ H)` by at most `∑_i r_i`: "replacing one independent row distribution at a time
bounds the diagram probability error by `∑_i r_i`, without a factor for the number of
paths".  Combines `frontier_exact`, `fdp_toReal_eq_fdpBin`, `fdpBin_accept_perturb` and
`normalize_lower`. -/
theorem frontier_enclosure_bound [IsProbabilityMeasure P] (rows : C → Finset ℕ)
    (t : C → ℕ → ℝ) (f l : C → ℕ) (hf : ∀ c, ∀ i ∈ rows c, f c ≤ i)
    (hl : ∀ c, ∀ i ∈ rows c, i ≤ l c) (hfl : ∀ c, f c ≤ l c) {m : ℕ} (hm : ∀ c, l c < m)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : ∀ k < m, ProbabilityTheory.IndepFun (fun ω (i : Finset.range k) => X i ω) (X k) P)
    (lo : ℕ → ℕ → ℝ) (j0 : ℕ → ℕ) (hj0 : ∀ i, j0 i ≤ (thrN rows t i).card)
    (hlo0 : ∀ i j, 0 ≤ lo i j)
    (hlo : ∀ i j, lo i j ≤ (P {ω | binIdx rows t i (X i ω) = j}).toReal) :
    (∀ i, 0 ≤ 1 - ∑ j ∈ Finset.range ((thrN rows t i).card + 1), lo i j) ∧
    |(P {ω | ∃ c, ∀ i ∈ rows c, t c i < X i ω}).toReal -
        fdpBin rows t f l (fun i j => lo i j + if j = j0 i then
          1 - ∑ j' ∈ Finset.range ((thrN rows t i).card + 1), lo i j' else 0) m none| ≤
      ∑ i ∈ Finset.range m, (1 - ∑ j ∈ Finset.range ((thrN rows t i).card + 1), lo i j) := by
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    inferInstance
  set ptrue : ℕ → ℕ → ℝ := fun i j => ((P.map (X i)) {y | binIdx rows t i y = j}).toReal
    with hptrue
  have hpe : ∀ i j, ptrue i j = (P {ω | binIdx rows t i (X i ω) = j}).toReal := by
    intro i j
    rw [hptrue]
    simp only
    rw [Measure.map_apply (hX i) (measurableSet_bin i j)]
    rfl
  have hp0 : ∀ i j, 0 ≤ ptrue i j := fun i j => ENNReal.toReal_nonneg
  have hp1 : ∀ i, ∑ j ∈ Finset.range ((thrN rows t i).card + 1), ptrue i j = 1 := fun i =>
    sum_binmass (P.map (X i)) i
  have hnorm : ∀ i, 0 ≤ 1 - ∑ j ∈ Finset.range ((thrN rows t i).card + 1), lo i j ∧
      ∑ j ∈ Finset.range ((thrN rows t i).card + 1), (lo i j + if j = j0 i then
        1 - ∑ j' ∈ Finset.range ((thrN rows t i).card + 1), lo i j' else 0) = 1 ∧
      ∑ j ∈ Finset.range ((thrN rows t i).card + 1), |ptrue i j - (lo i j + if j = j0 i then
        1 - ∑ j' ∈ Finset.range ((thrN rows t i).card + 1), lo i j' else 0)| ≤
        2 * (1 - ∑ j ∈ Finset.range ((thrN rows t i).card + 1), lo i j) := fun i =>
    normalize_lower (Finset.mem_range.mpr (Nat.lt_succ_of_le (hj0 i))) (ptrue i) (lo i)
      (fun j _ => by rw [hpe]; exact hlo i j) (hp1 i) rfl
  refine ⟨fun i => (hnorm i).1, ?_⟩
  have hexact := frontier_exact rows t f l hf hl hfl hm X hX hind
  have hreal := (fdp_toReal_eq_fdpBin (rows := rows) (t := t) (f := f) (l := l)
    (fun i => P.map (X i)) m none).2
  rw [hexact] at hreal
  rw [hreal]
  refine (fdpBin_accept_perturb hp0 (fun i j => ?_) m (fun i _ => hp1 i)
    (fun i _ => (hnorm i).2.1)).trans (Finset.sum_le_sum fun i _ => ?_)
  · have := (hnorm i).1
    have := hlo0 i j
    split_ifs <;> linarith
  · have := (hnorm i).2.2
    linarith

end FrontierCount

/-! ### `prop:panel-confidence`, `thm:panel-complete`: the probability-`(1-δ)` panel radius
for sequentially conditionally sub-Gaussian assays with a diagonal proxy -/

section PanelDiag

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} {Ω : Type*}

lemma posDef_diagonal {k : Type*} [Fintype k] [DecidableEq k] {d : k → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
  · show (Matrix.diagonal d)ᴴ = Matrix.diagonal d
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  · rw [star_trivial]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have e : x ⬝ᵥ Matrix.diagonal d *ᵥ x = ∑ j, d j * (x j * x j) := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hd i) (mul_self_pos.mpr hi)⟩

lemma sum_range_dite {α : Type*} [AddCommMonoid α] {k M : ℕ} (hk : k ≤ M) (g : Fin k → α) :
    ∑ i ∈ range M, (if h : i < k then g ⟨i, h⟩ else 0) = ∑ i : Fin k, g i := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hk)
    (fun i _ hi => by rw [dite_eq_right (by simpa using hi)])]
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]

/-- A public catalogue of raw panels with diagonal noise proxies: panel `p` consists of
`msz p ≥ 1` raw assays (at most `M`), with root-coordinate matrix `X p` and proxy
`C_p = diag (cd p)`, `cd p i > 0` (e.g. `m_p` fresh independent assays with variance proxies
`cd p i`; the manuscript's example has `cd ≡ 1`). -/
structure PanelCat (P : Type*) (r : Type*) where
  /-- the maximal panel size -/
  M : ℕ
  /-- the number of raw assays of panel `p` -/
  msz : P → ℕ
  /-- root-coordinate rows -/
  X : ∀ p, Matrix (Fin (msz p)) r ℝ
  /-- diagonal of the sub-Gaussian proxy -/
  cd : ∀ p, Fin (msz p) → ℝ
  hpos : ∀ p, 0 < msz p
  hmsz : ∀ p, msz p ≤ M
  hcd : ∀ p i, 0 < cd p i

namespace PanelCat

variable (K : PanelCat P r)

lemma M_pos [Nonempty P] : 0 < K.M :=
  (K.hpos (Classical.arbitrary P)).trans_le (K.hmsz _)

instance (p : P) : Nonempty (Fin (K.msz p)) := ⟨⟨0, K.hpos p⟩⟩

/-- `C_p = diag (cd p)`. -/
noncomputable def C (p : P) : Matrix (Fin (K.msz p)) (Fin (K.msz p)) ℝ := Matrix.diagonal (K.cd p)

lemma C_posDef (p : P) : (K.C p).PosDef := posDef_diagonal (K.hcd p)

/-- `B_p = X_pᵀ A_p X_p`. -/
noncomputable def B (p : P) : Matrix r r ℝ := panelB (K.C p) (K.X p)

lemma B_posSemidef (p : P) : (K.B p).PosSemidef := panelB_posSemidef (K.C_posDef p) (K.X p)

/-- The score matrix `X_pᵀ A_p`; `ζ = (X_pᵀ A_p) η`. -/
noncomputable def Kmat (p : P) : Matrix r (Fin (K.msz p)) ℝ := (K.X p)ᵀ * panelA (K.C p)

/-- The whitened feature of assay `i` of panel `p`: `√(c_i) col_i (X_pᵀ A_p)`, padded by `0`
for `i ≥ m_p`. -/
noncomputable def padFeat (p : P) (i : ℕ) : r → ℝ :=
  if h : i < K.msz p then Real.sqrt (K.cd p ⟨i, h⟩) • (fun a => K.Kmat p a ⟨i, h⟩) else 0

/-- The whitening scale `1 / √(c_i)` of assay `i` of panel `p`, padded by `0`. -/
noncomputable def padScale (p : P) (i : ℕ) : ℝ :=
  if h : i < K.msz p then (Real.sqrt (K.cd p ⟨i, h⟩))⁻¹ else 0

/-- `∑_i c_i col_i col_iᵀ = Xᵀ A C A X = B`. -/
lemma sum_pad_outer (p : P) :
    ∑ i ∈ range K.M, vecMulVec (K.padFeat p i) (K.padFeat p i) = K.B p := by
  have h : ∀ i, vecMulVec (K.padFeat p i) (K.padFeat p i) =
      if h : i < K.msz p then K.cd p ⟨i, h⟩ •
        vecMulVec (fun a => K.Kmat p a ⟨i, h⟩) (fun a => K.Kmat p a ⟨i, h⟩) else 0 := by
    intro i
    unfold padFeat
    split_ifs with h
    · have hs := Real.mul_self_sqrt (K.hcd p ⟨i, h⟩).le
      ext a b
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      linear_combination (K.Kmat p a ⟨i, h⟩ * K.Kmat p b ⟨i, h⟩) * hs
    · ext a b
      simp [vecMulVec_apply]
  simp_rw [h]
  refine (sum_range_dite (K.hmsz p) (fun i : Fin (K.msz p) => K.cd p i •
    vecMulVec (fun a => K.Kmat p a i) (fun a => K.Kmat p a i))).trans ?_
  have h2 : ∑ i : Fin (K.msz p), K.cd p i •
      vecMulVec (fun a => K.Kmat p a i) (fun a => K.Kmat p a i) =
      K.Kmat p * K.C p * (K.Kmat p)ᵀ := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, C,
      Matrix.mul_apply (M := K.Kmat p * Matrix.diagonal (K.cd p))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [h2]
  unfold Kmat B panelB
  rw [transpose_mul, transpose_transpose, panelA_symm (K.C_posDef p)]
  calc (K.X p)ᵀ * panelA (K.C p) * K.C p * (panelA (K.C p) * K.X p)
      = (K.X p)ᵀ * (panelA (K.C p) * K.C p * panelA (K.C p)) * K.X p := by
        simp only [Matrix.mul_assoc]
    _ = (K.X p)ᵀ * panelA (K.C p) * K.X p := by rw [panelA_C_panelA (K.C_posDef p)]

/-- `∑_i (η_i / √c_i) (√c_i col_i) = Xᵀ A η = ζ`. -/
lemma sum_pad_noise (p : P) (e : ℕ → ℝ) :
    ∑ i ∈ range K.M, (K.padScale p i * e i) • K.padFeat p i =
      (K.X p)ᵀ *ᵥ (panelA (K.C p) *ᵥ fun i : Fin (K.msz p) => e i) := by
  have h : ∀ i, (K.padScale p i * e i) • K.padFeat p i =
      if h : i < K.msz p then e i • (fun a => K.Kmat p a ⟨i, h⟩) else 0 := by
    intro i
    unfold padScale padFeat
    split_ifs with h
    · have hs : Real.sqrt (K.cd p ⟨i, h⟩) ≠ 0 := (Real.sqrt_pos.mpr (K.hcd p ⟨i, h⟩)).ne'
      rw [smul_smul]
      congr 1
      field_simp
    · simp
  simp_rw [h]
  refine (sum_range_dite (K.hmsz p)
    (fun i : Fin (K.msz p) => e i • (fun a => K.Kmat p a i))).trans ?_
  rw [mulVec_mulVec]
  ext a
  show _ = (K.Kmat p *ᵥ fun i : Fin (K.msz p) => e i) a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The whitened feature of sub-step `s` (assay `s % M` of panel number `s / M`). -/
noncomputable def flatFeat (pt : ℕ → Ω → P) (s : ℕ) (ω : Ω) : r → ℝ :=
  K.padFeat (pt (s / K.M) ω) (s % K.M)

/-- The whitened noise of sub-step `s`; `ν s` is the raw noise of that assay. -/
noncomputable def flatNoise (pt : ℕ → Ω → P) (ν : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  K.padScale (pt (s / K.M) ω) (s % K.M) * ν s ω

/-- The raw noise vector `η_t` of panel number `t`. -/
def noiseVec (pt : ℕ → Ω → P) (ν : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin (K.msz (pt t ω)) → ℝ :=
  fun i => ν (K.M * t + i) ω

/-- The design `G_n = λ I + ∑_{t<n} B_{p_t}`. -/
noncomputable def G (lam : ℝ) (pt : ℕ → Ω → P) (n : ℕ) (ω : Ω) : Matrix r r ℝ :=
  pdsg lam (fun t => K.B (pt t ω)) n

/-- The score `z_t = X_{p_t}ᵀ A_{p_t} Y_t` of the raw panel response
`Y_t = X_{p_t} ξ + h 1 + η_t` (`eq:panel-score`), `hoff t ω` the nuisance offset. -/
noncomputable def score (pt : ℕ → Ω → P) (ν : ℕ → Ω → ℝ) (ξ : r → ℝ) (hoff : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : r → ℝ :=
  (K.X (pt t ω))ᵀ *ᵥ (panelA (K.C (pt t ω)) *ᵥ
    (K.X (pt t ω) *ᵥ ξ + hoff t ω • (1 : Fin (K.msz (pt t ω)) → ℝ) + K.noiseVec pt ν t ω))

/-- The ridge estimate `ξ̂_n = G_n⁻¹ (λ ξ₀ + ∑_{t<n} z_t)`. -/
noncomputable def est (lam : ℝ) (pt : ℕ → Ω → P) (ν : ℕ → Ω → ℝ) (ξ ξ0 : r → ℝ)
    (hoff : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : r → ℝ :=
  (K.G lam pt n ω)⁻¹ *ᵥ (lam • ξ0 + ∑ t ∈ range n, K.score pt ν ξ hoff t ω)

/-- The radius `β_n = √(log (det G_n / λ^r) + 2 log (1/δ)) + √λ R` of `eq:panel-radius`. -/
noncomputable def beta (lam δ R : ℝ) (pt : ℕ → Ω → P) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (Real.log ((K.G lam pt n ω).det / lam ^ Fintype.card r) + 2 * Real.log (1 / δ)) +
    Real.sqrt lam * R

lemma flat_index [Nonempty P] (t : ℕ) {i : ℕ} (hi : i < K.M) :
    (K.M * t + i) / K.M = t ∧ (K.M * t + i) % K.M = i := by
  constructor
  · rw [Nat.mul_add_div K.M_pos, Nat.div_eq_of_lt hi, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

lemma flat_design [Nonempty P] (lam : ℝ) (pt : ℕ → Ω → P) (ω : Ω) (n : ℕ) :
    snDesign (lam • (1 : Matrix r r ℝ)) (K.flatFeat pt) (K.M * n) ω = K.G lam pt n ω := by
  unfold snDesign G pdsg
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [← K.sum_pad_outer (pt n ω)]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold flatFeat
    rw [(K.flat_index n (Finset.mem_range.mp hi)).1, (K.flat_index n (Finset.mem_range.mp hi)).2]

lemma flat_sum [Nonempty P] (pt : ℕ → Ω → P) (ν : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    snSum 0 (K.flatNoise pt ν) (K.flatFeat pt) (K.M * n) ω =
      ∑ t ∈ range n, (K.X (pt t ω))ᵀ *ᵥ (panelA (K.C (pt t ω)) *ᵥ K.noiseVec pt ν t ω) := by
  unfold snSum
  rw [zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have h := K.sum_pad_noise (pt n ω) (fun i => ν (K.M * n + i) ω)
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h
    unfold flatFeat flatNoise
    rw [(K.flat_index n (Finset.mem_range.mp hi)).1, (K.flat_index n (Finset.mem_range.mp hi)).2]

/-- The exact cancellation of the nuisance offsets along the run:
`∑_{t<n} z_t = (G_n - λ I) ξ + ∑_{t<n} ζ_t`. -/
lemma sum_score (lam : ℝ) (pt : ℕ → Ω → P) (ν : ℕ → Ω → ℝ) (ξ : r → ℝ) (hoff : ℕ → Ω → ℝ)
    (ω : Ω) (n : ℕ) :
    ∑ t ∈ range n, K.score pt ν ξ hoff t ω =
      (K.G lam pt n ω - lam • (1 : Matrix r r ℝ)) *ᵥ ξ +
        ∑ t ∈ range n, (K.X (pt t ω))ᵀ *ᵥ (panelA (K.C (pt t ω)) *ᵥ K.noiseVec pt ν t ω) := by
  have hG : K.G lam pt n ω - lam • (1 : Matrix r r ℝ) = ∑ t ∈ range n, K.B (pt t ω) := by
    unfold G pdsg
    rw [add_sub_cancel_left]
  rw [hG, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact panel_score (K.C_posDef (pt t ω)) (K.X (pt t ω)) ξ (hoff t ω) (K.noiseVec pt ν t ω)

end PanelCat

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Whitening on a finite catalogue: if on each event `{p_t = p₀}` the raw noise of the
current assay is conditionally sub-Gaussian with proxy `cd p₀ i` given the past (including
the earlier assays of the same panel), the whitened flattened noise is conditionally
`1`-sub-Gaussian. -/
lemma condSubG_flat [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (K : PanelCat P r) (ℱ : Filtration ℕ m0) (pt : ℕ → Ω → P)
    (hpt : ∀ t, Measurable[ℱ (K.M * t)] (pt t)) (ν : ℕ → Ω → ℝ)
    (hsub : ∀ (s : ℕ) (p0 : P) (h : s % K.M < K.msz p0),
      CondSubG (μ.restrict {ω | pt (s / K.M) ω = p0}) (ℱ s) (ν s)
        (Real.sqrt (K.cd p0 ⟨s % K.M, h⟩))) (s : ℕ) :
    CondSubG μ (ℱ s) (K.flatNoise pt ν s) 1 := by
  intro c A hA
  have hptm : Measurable[ℱ s] (pt (s / K.M)) :=
    (hpt (s / K.M)).mono (ℱ.mono (Nat.mul_div_le s K.M)) le_rfl
  have hE : ∀ p0, MeasurableSet[ℱ s] {ω | pt (s / K.M) ω = p0} := fun p0 =>
    hptm (measurableSet_singleton p0)
  have hA0 : MeasurableSet A := ℱ.le s A hA
  have hE0 : ∀ p0, MeasurableSet {ω | pt (s / K.M) ω = p0} := fun p0 => ℱ.le s _ (hE p0)
  have hcover : A = ⋃ p0 ∈ (Finset.univ : Finset P), A ∩ {ω | pt (s / K.M) ω = p0} := by
    ext ω
    simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P))
      fun p0 => A ∩ {ω | pt (s / K.M) ω = p0} := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.2.symm.trans hj.2)
  have hmeas : ∀ p0 ∈ (Finset.univ : Finset P),
      MeasurableSet (A ∩ {ω | pt (s / K.M) ω = p0}) := fun p0 _ => hA0.inter (hE0 p0)
  have hpiece : ∀ p0 : P,
      ∫⁻ ω in A ∩ {ω | pt (s / K.M) ω = p0},
        ENNReal.ofReal (Real.exp (c * K.flatNoise pt ν s ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (c ^ 2 * 1 ^ 2 / 2)) * μ (A ∩ {ω | pt (s / K.M) ω = p0}) := by
    intro p0
    have hcongr : ∫⁻ ω in A ∩ {ω | pt (s / K.M) ω = p0},
          ENNReal.ofReal (Real.exp (c * K.flatNoise pt ν s ω)) ∂μ =
        ∫⁻ ω in A ∩ {ω | pt (s / K.M) ω = p0},
          ENNReal.ofReal (Real.exp (c * K.padScale p0 (s % K.M) * ν s ω)) ∂μ := by
      refine setLIntegral_congr_fun (hA0.inter (hE0 p0)) fun ω hω => ?_
      have hp : pt (s / K.M) ω = p0 := hω.2
      show ENNReal.ofReal (Real.exp (c * (K.padScale (pt (s / K.M) ω) (s % K.M) * ν s ω))) = _
      rw [hp, mul_assoc]
    rw [hcongr]
    by_cases h : s % K.M < K.msz p0
    · have h1 := hsub s p0 h (c * K.padScale p0 (s % K.M)) A hA
      rw [Measure.restrict_restrict hA0, Measure.restrict_apply hA0] at h1
      refine h1.trans (le_of_eq ?_)
      congr 3
      have hs : Real.sqrt (K.cd p0 ⟨s % K.M, h⟩) ≠ 0 :=
        (Real.sqrt_pos.mpr (K.hcd p0 ⟨s % K.M, h⟩)).ne'
      unfold PanelCat.padScale
      rw [dite_eq_left h]
      field_simp
    · have h0 : K.padScale p0 (s % K.M) = 0 := by
        unfold PanelCat.padScale
        rw [dite_eq_right h]
      simp only [h0, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      rw [setLIntegral_const, one_mul]
      refine le_mul_of_one_le_left bot_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (c * K.flatNoise pt ν s ω)) ∂μ
      = ∑ p0, ∫⁻ ω in A ∩ {ω | pt (s / K.M) ω = p0},
          ENNReal.ofReal (Real.exp (c * K.flatNoise pt ν s ω)) ∂μ := by
        conv_lhs => rw [hcover]
        exact lintegral_biUnion_finset hdisj hmeas _
    _ ≤ ∑ p0, ENNReal.ofReal (Real.exp (c ^ 2 * 1 ^ 2 / 2)) *
          μ (A ∩ {ω | pt (s / K.M) ω = p0}) := Finset.sum_le_sum fun p0 _ => hpiece p0
    _ = ENNReal.ofReal (Real.exp (c ^ 2 * 1 ^ 2 / 2)) * μ A := by
        rw [← Finset.mul_sum, ← measure_biUnion_finset hdisj hmeas, ← hcover]

/-- **Proposition `prop:panel-confidence`, `eq:panel-radius`, for sequentially conditionally
sub-Gaussian assays with a diagonal proxy** (in particular independent fresh assays, the
manuscript's example).

Setting: a finite public catalogue `K` of raw panels; the panel `p_t` is chosen predictably
(`pt t` is measurable for the σ-algebra `ℱ (M t)` before any response of that panel; the
choice may depend on all past responses); assay `i` of panel `t` is sub-step `s = M t + i` with
raw noise `ν s`, `ℱ (s + 1)`-measurable and, on the event `{p_t = p₀}`, conditionally
sub-Gaussian given `ℱ s` with variance proxy `cd p₀ i` (`hsub`).  The raw response is
`Y_t = X_{p_t} ξ + h_t 1 + η_t` with an arbitrary nuisance offset `h_t` (no measurability
needed: it cancels exactly), `‖ξ - ξ₀‖ ≤ R`, and
`G_n = λ I + ∑_{t<n} B_{p_t}`, `ξ̂_n = G_n⁻¹ (λ ξ₀ + ∑_{t<n} z_t)`.

Then with probability at least `1 - δ`, simultaneously at every completed panel,
`‖ξ̂_n - ξ‖_{G_n} ≤ β_n = √(log (det G_n / λ^r) + 2 log (1/δ)) + √λ R`.

Proof: `ζ_t = ∑_i η_i col_i(X_pᵀ A_p)` and `∑_i C_ii col_i col_iᵀ = Xᵀ A C A X = B_p`
(`sum_pad_noise`, `sum_pad_outer`), so `self_normalized_bound` applies with `M` whitened
sub-steps per panel; `panel_radius_reduction` gives the radius.  No hypothesis stands for
the self-normalized bound. -/
theorem panel_radius_whp_diag [Fintype P] [Nonempty P] [MeasurableSpace P]
    [MeasurableSingletonClass P] [IsProbabilityMeasure μ] (K : PanelCat P r)
    (ℱ : Filtration ℕ m0) {lam δ R : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hR : 0 ≤ R)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ (K.M * t)] (pt t))
    (ν : ℕ → Ω → ℝ) (hν : ∀ s, Measurable[ℱ (s + 1)] (ν s))
    (hsub : ∀ (s : ℕ) (p0 : P) (h : s % K.M < K.msz p0),
      CondSubG (μ.restrict {ω | pt (s / K.M) ω = p0}) (ℱ s) (ν s)
        (Real.sqrt (K.cd p0 ⟨s % K.M, h⟩)))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ) :
    μ {ω | ∃ n : ℕ, K.beta lam δ R pt n ω <
        Real.sqrt ((K.est lam pt ν ξ ξ0 hoff n ω - ξ) ⬝ᵥ
          K.G lam pt n ω *ᵥ (K.est lam pt ν ξ ξ0 hoff n ω - ξ))} ≤ ENNReal.ofReal δ := by
  have hφ : ∀ s, Measurable[ℱ s] (K.flatFeat pt s) := fun s =>
    (Measurable.of_discrete (f := fun p => K.padFeat p (s % K.M))).comp
      ((hpt (s / K.M)).mono (ℱ.mono (Nat.mul_div_le s K.M)) le_rfl)
  have hη : ∀ s, Measurable[ℱ (s + 1)] (K.flatNoise pt ν s) := fun s =>
    ((Measurable.of_discrete (f := fun p => K.padScale p (s % K.M))).comp
      ((hpt (s / K.M)).mono (ℱ.mono ((Nat.mul_div_le s K.M).trans (Nat.le_succ s))) le_rfl)).mul
      (hν s)
  refine (measure_mono ?_).trans (self_normalized_bound ℱ one_pos hlam hδ
    (coercive_smul_one (n := r) (lam := lam)) 0 hφ hη (condSubG_flat K ℱ pt hpt ν hsub))
  rintro ω ⟨n, hn⟩
  refine ⟨K.M * n, ?_⟩
  rw [K.flat_design, K.flat_sum]
  have hG : Coercive (K.G lam pt n ω) lam := pdsg_coercive hlam (fun t => K.B_posSemidef _) n
  have hdet0 : (lam • (1 : Matrix r r ℝ)).det = lam ^ Fintype.card r := by
    rw [det_smul, det_one, mul_one]
  have hq0 : qinv (lam • (1 : Matrix r r ℝ)) 0 = 0 := by simp [qinv]
  rw [hq0, sub_zero, hdet0, one_pow, one_mul]
  by_contra hcon
  have hρ : Real.sqrt (qinv (K.G lam pt n ω) (∑ t ∈ range n,
        (K.X (pt t ω))ᵀ *ᵥ (panelA (K.C (pt t ω)) *ᵥ K.noiseVec pt ν t ω))) ≤
      Real.sqrt (Real.log ((K.G lam pt n ω).det / lam ^ Fintype.card r) +
        2 * Real.log (1 / δ)) :=
    Real.sqrt_le_sqrt (by linarith [not_le.mp hcon])
  have h := panel_radius_reduction hG hlam ξ ξ0 _ _ hR
    (K.sum_score lam pt ν ξ hoff ω n) hξ hρ
  exact absurd hn (not_lt.mpr h)

/-- `vᵀ G v` is even in `v`. -/
lemma quad_neg_sub (G : Matrix r r ℝ) (a b : r → ℝ) :
    (a - b) ⬝ᵥ G *ᵥ (a - b) = (b - a) ⬝ᵥ G *ᵥ (b - a) := by
  have h : a - b = -(b - a) := by abel
  rw [h, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **Theorem `thm:panel-complete`, the `δ` of `(ε,δ)`-correctness, diagonal-proxy case.**
Same probabilistic setting as `panel_radius_whp_diag`.  Roots `Rt` with root coordinates `x`.
The policy stops at a completed-panel checkpoint (`stop ω n`) with the root `a ω n` when all
upper enclosures `U ω n b ≥ (x_b - x_a)ᵀ ξ̂_n + b_n ‖x_b - x_a‖_{G_n⁻¹}` are at most `ε`,
where `b_n ≥ β_n` is its verified radius.  Then the probability that the policy ever stops
at a root that is not `ε`-optimal (some root `b` has `(x_b - x_a)ᵀ ξ > ε`, i.e. regret `> ε`
by `shared_suffix_regret`) is at most `δ`.  Combines `panel_radius_whp_diag` with
`panel_sound`; termination is `panel_terminates` (see `panel_complete_diag`). -/
theorem panel_delta_correct_diag [Fintype P] [Nonempty P] [MeasurableSpace P]
    [MeasurableSingletonClass P] [IsProbabilityMeasure μ] (K : PanelCat P r)
    (ℱ : Filtration ℕ m0) {lam δ R ε : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hR : 0 ≤ R)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ (K.M * t)] (pt t))
    (ν : ℕ → Ω → ℝ) (hν : ∀ s, Measurable[ℱ (s + 1)] (ν s))
    (hsub : ∀ (s : ℕ) (p0 : P) (h : s % K.M < K.msz p0),
      CondSubG (μ.restrict {ω | pt (s / K.M) ω = p0}) (ℱ s) (ν s)
        (Real.sqrt (K.cd p0 ⟨s % K.M, h⟩)))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ)
    {Rt : Type*} (x : Rt → r → ℝ) (stop : Ω → ℕ → Prop) (a : Ω → ℕ → Rt)
    (bn : Ω → ℕ → ℝ) (U : Ω → ℕ → Rt → ℝ)
    (hbn : ∀ ω n, stop ω n → K.beta lam δ R pt n ω ≤ bn ω n)
    (hU : ∀ ω n, stop ω n → ∀ b, (x b - x (a ω n)) ⬝ᵥ K.est lam pt ν ξ ξ0 hoff n ω +
      bn ω n * Real.sqrt (qinv (K.G lam pt n ω) (x b - x (a ω n))) ≤ U ω n b)
    (hstop : ∀ ω n, stop ω n → ∀ b, U ω n b ≤ ε) :
    μ {ω | ∃ n, stop ω n ∧ ∃ b, ε < (x b - x (a ω n)) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (panel_radius_whp_diag K ℱ hlam hδ hR pt hpt ν hν hsub ξ ξ0 hξ hoff)
  rintro ω ⟨n, hs, b, hb⟩
  refine ⟨n, ?_⟩
  by_contra hcon
  have hrad := not_lt.mp hcon
  have hG : Coercive (K.G lam pt n ω) lam := pdsg_coercive hlam (fun t => K.B_posSemidef _) n
  have hb0 : 0 ≤ bn ω n := (Real.sqrt_nonneg _).trans (hrad.trans (hbn ω n hs))
  have hconf : (ξ - K.est lam pt ν ξ ξ0 hoff n ω) ⬝ᵥ
      K.G lam pt n ω *ᵥ (ξ - K.est lam pt ν ξ ξ0 hoff n ω) ≤ bn ω n ^ 2 := by
    rw [quad_neg_sub]
    have h1 := hrad.trans (hbn ω n hs)
    exact (Real.sqrt_le_left hb0).mp h1
  exact absurd hb (not_lt.mpr
    (panel_sound hG hlam x ξ _ hb0 hconf (a ω n) (U ω n) (hU ω n hs) (hstop ω n hs) b))

end PanelDiag

/-! ### Radius growth; the bundled `thm:panel-complete` (diagonal case) and the `δ`-correct
clause of `v13-b-termination` -/

section Growth

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r]

lemma pdsg_det_ge {lam : ℝ} (hlam : 0 < lam) {B : ℕ → Matrix r r ℝ}
    (hB : ∀ t, (B t).PosSemidef) : ∀ n, lam ^ Fintype.card r ≤ (pdsg lam B n).det
  | 0 => by
    unfold pdsg
    rw [Finset.sum_range_zero, add_zero, det_smul, det_one, mul_one]
  | n + 1 => (pdsg_det_ge hlam hB n).trans (pdsg_det_le hlam hB n)

/-- A self-normalized radius `ρ_N = σ √(log (det G_N / λ^r) + u) + D` over a design
`G_N = λ I + ∑_{j<N} B_j` with `tr B_j ≤ L_B` is positive and grows logarithmically:
`ρ_N² ≤ B_0 + B_1 log (1 + N)` with explicit `B_0`, `B_1 = 2 σ² r`.  So the growth hypothesis
`b_n² = O(1 + log (1 + n))` of the termination theorems is met by the confidence radius
itself. -/
lemma radius_growth [Nonempty r] {lam : ℝ} (hlam : 0 < lam) {B : ℕ → Matrix r r ℝ}
    (hB : ∀ t, (B t).PosSemidef) {LB : ℝ} (hLB : 0 ≤ LB) (N : ℕ)
    (htr : ∀ j < N, (B j).trace ≤ LB) {σ u D : ℝ} (hσ : 0 < σ) (hu : 0 < u) (hD : 0 ≤ D) :
    0 < σ * Real.sqrt (Real.log ((pdsg lam B N).det / lam ^ Fintype.card r) + u) + D ∧
    (σ * Real.sqrt (Real.log ((pdsg lam B N).det / lam ^ Fintype.card r) + u) + D) ^ 2 ≤
      (2 * σ ^ 2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) + u) +
        2 * D ^ 2) + 2 * σ ^ 2 * Fintype.card r * Real.log (1 + N) := by
  have hk : (0 : ℝ) < Fintype.card r := by exact_mod_cast Fintype.card_pos
  have hpow : 0 < lam ^ Fintype.card r := pow_pos hlam _
  have hL0 : 0 ≤ Real.log ((pdsg lam B N).det / lam ^ Fintype.card r) :=
    Real.log_nonneg ((one_le_div hpow).mpr (pdsg_det_ge hlam hB N))
  have hL1 := pdsg_logdet_le hlam hB hLB N htr
  have hx : 0 ≤ LB / (Fintype.card r * lam) := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : Real.log (1 + N * LB / (Fintype.card r * lam)) ≤
      Real.log (1 + LB / (Fintype.card r * lam)) + Real.log (1 + N) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have e : (N : ℝ) * LB / (Fintype.card r * lam) = N * (LB / (Fintype.card r * lam)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hN0 hx]
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = Real.log ((pdsg lam B N).det / lam ^ Fintype.card r) :=
    ⟨_, rfl⟩
  rw [← hLg] at hL0 hL1 ⊢
  have hs := Real.sq_sqrt (show 0 ≤ Lg + u by linarith)
  have hspos : 0 < Real.sqrt (Lg + u) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos hσ hspos) hD, ?_⟩
  have h1 : (σ * Real.sqrt (Lg + u) + D) ^ 2 ≤ 2 * σ ^ 2 * (Lg + u) + 2 * D ^ 2 := by
    have h3 : (σ * Real.sqrt (Lg + u)) ^ 2 = σ ^ 2 * (Lg + u) := by rw [mul_pow, hs]
    nlinarith [sq_nonneg (σ * Real.sqrt (Lg + u) - D)]
  have h2 : Lg ≤ Fintype.card r *
      (Real.log (1 + LB / (Fintype.card r * lam)) + Real.log (1 + N)) :=
    hL1.trans (mul_le_mul_of_nonneg_left hlog hk.le)
  have hσ2 : 0 < σ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hσ2.le]

variable {P : Type*} {Ω : Type*}

/-- The panel radius `β_n` of `eq:panel-radius` is positive and satisfies
`β_n² ≤ B_0 + B_1 log (1 + n)` (for `δ < 1`, `L_B ≥ tr B_p`). -/
lemma PanelCat.beta_growth [Nonempty r] (K : PanelCat P r) {lam δ R LB : ℝ} (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 ≤ R) (hLB0 : 0 ≤ LB)
    (hLB : ∀ p, (K.B p).trace ≤ LB) (pt : ℕ → Ω → P) (ω : Ω) (n : ℕ) :
    0 < K.beta lam δ R pt n ω ∧ K.beta lam δ R pt n ω ^ 2 ≤
      (2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * R ^ 2)) + 2 * Fintype.card r * Real.log (1 + n) := by
  have hu : 0 < 2 * Real.log (1 / δ) := by
    have : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    linarith
  have h := radius_growth hlam (fun t => K.B_posSemidef (pt t ω)) hLB0 n (fun j _ => hLB _)
    one_pos hu (mul_nonneg (Real.sqrt_nonneg lam) hR)
  have e : (Real.sqrt lam * R) ^ 2 = lam * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
  rw [e] at h
  simp only [one_mul, one_pow, mul_one] at h
  exact h

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `thm:panel-complete`, "the uncapped policy terminates and is
`(ε,δ)`-correct", for sequentially conditionally sub-Gaussian assays with a diagonal proxy.**

Probabilistic setting of `panel_radius_whp_diag` (finite catalogue, predictable panels,
diagonal proxies, arbitrary nuisance offsets), `0 < δ < 1`, `tr B_p ≤ L_B`.

1. (`(ε,δ)`-correctness) for any stopping rule that stops only when all verified upper
   enclosures (with a verified radius `b_n ≥ β_n`) are at most `ε`, the probability of ever
   stopping at a root of regret `> ε` is at most `δ`;
2. (termination) on every outcome there is no infinite run of the panel policy whose blocks
   (of at most `H` panels) start with a panel accepted by the rate test with the radius
   `β_n` of `eq:panel-radius` and `Γ_g ≤ Γ`: the hypothesis `b_n² = O(1 + log (1 + n))` of
   `panel_terminates` is discharged by `PanelCat.beta_growth`.

Composition of `panel_radius_whp_diag`, `panel_sound`, `panel_terminates`. -/
theorem panel_complete_diag [Nonempty r] [Fintype P] [Nonempty P] [MeasurableSpace P]
    [MeasurableSingletonClass P] [IsProbabilityMeasure μ] (K : PanelCat P r)
    (ℱ : Filtration ℕ m0) {lam δ R ε LB : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hR : 0 ≤ R) (hLB0 : 0 ≤ LB) (hLB : ∀ p, (K.B p).trace ≤ LB)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ (K.M * t)] (pt t))
    (ν : ℕ → Ω → ℝ) (hν : ∀ s, Measurable[ℱ (s + 1)] (ν s))
    (hsub : ∀ (s : ℕ) (p0 : P) (h : s % K.M < K.msz p0),
      CondSubG (μ.restrict {ω | pt (s / K.M) ω = p0}) (ℱ s) (ν s)
        (Real.sqrt (K.cd p0 ⟨s % K.M, h⟩)))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ)
    {Rt : Type*} (x : Rt → r → ℝ) (stop : Ω → ℕ → Prop) (a : Ω → ℕ → Rt)
    (bn : Ω → ℕ → ℝ) (U : Ω → ℕ → Rt → ℝ)
    (hbn : ∀ ω n, stop ω n → K.beta lam δ R pt n ω ≤ bn ω n)
    (hU : ∀ ω n, stop ω n → ∀ b, (x b - x (a ω n)) ⬝ᵥ K.est lam pt ν ξ ξ0 hoff n ω +
      bn ω n * Real.sqrt (qinv (K.G lam pt n ω) (x b - x (a ω n))) ≤ U ω n b)
    (hstop : ∀ ω n, stop ω n → ∀ b, U ω n b ≤ ε) :
    μ {ω | ∃ n, stop ω n ∧ ∃ b, ε < (x b - x (a ω n)) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ ∧
    ∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (as Γ : ℝ) (Γg : ℕ → ℝ), 0 < cmin → (∀ j, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < as →
      (∀ f, first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
      (∀ f, first f → as ^ 2 / (K.beta lam δ R pt f ω ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
        Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) → False := by
  refine ⟨panel_delta_correct_diag K ℱ hlam hδ0 hR pt hpt ν hν hsub ξ ξ0 hξ hoff x stop a bn U
    hbn hU hstop, ?_⟩
  intro ω first c cmin cmax H g as Γ Γg hcmin hc hg has hΓg hacc
  have hlog : 0 ≤ Real.log (1 + LB / (Fintype.card r * lam)) :=
    Real.log_nonneg (by have : 0 ≤ LB / (Fintype.card r * lam) := by positivity
                        linarith)
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hB0 : 0 < 2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) +
      2 * Real.log (1 / δ)) + 2 * (lam * R ^ 2) := by
    have h1 : 0 ≤ (Fintype.card r : ℝ) * Real.log (1 + LB / (Fintype.card r * lam)) :=
      mul_nonneg (Nat.cast_nonneg _) hlog
    have h2 : 0 ≤ lam * R ^ 2 := by positivity
    linarith
  exact panel_terminates hlam (fun t => K.B (pt t ω)) (fun t => K.B_posSemidef _) hLB0
    (fun j => hLB _) first c hcmin hc H g hg has hB0
    (B1 := 2 * Fintype.card r) (by positivity) (fun f => K.beta lam δ R pt f ω) Γg
    (fun f _ => K.beta_growth hlam hδ0 hδ1 hR hLB0 hLB pt ω f) hΓg hacc

end Growth

section DeltaCorrect

open scoped ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : Type*}

/-- The ridge design `V_t = λ I + ∑_{s<t} φ_s φ_sᵀ` along the run. -/
noncomputable def ridgeV (lam : ℝ) (φ : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) : Matrix n n ℝ :=
  ridgeDesign lam (fun s : Fin t => φ s ω)

/-- The ridge estimate `θ̂_t = V_t⁻¹ ∑_{s<t} (Y_s - m₀) φ_s` with `Y_s - m₀ = φ_s·θ* + η_s`. -/
noncomputable def ridgeEst (lam : ℝ) (φ : ℕ → Ω → n → ℝ) (η : ℕ → Ω → ℝ) (θs : n → ℝ) (t : ℕ)
    (ω : Ω) : n → ℝ :=
  (ridgeV lam φ t ω)⁻¹ *ᵥ ∑ s : Fin t, (φ s ω ⬝ᵥ θs + η s ω) • φ s ω

/-- The confidence radius `β_t = √λ B + σ √(2 log (1/δ) + log (det V_t / λ^d))`
(`eq:ay-radius`). -/
noncomputable def ridgeBeta (lam σ δ B : ℝ) (φ : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt lam * B + σ * Real.sqrt (2 * Real.log (1 / δ) +
    Real.log ((ridgeV lam φ t ω).det / lam ^ Fintype.card n))

/-- The ridge design is the design `dsg (λ I)` of `v13_b_cost` / `v13_b_terminates`. -/
lemma ridgeV_eq_dsg (lam : ℝ) (φ : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) :
    ridgeV lam φ t ω = dsg (lam • (1 : Matrix n n ℝ)) (fun s => φ s ω) t := by
  unfold ridgeV
  rw [ridgeDesign_fin_eq]
  rfl

lemma ridgeV_eq_pdsg (lam : ℝ) (φ : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) :
    ridgeV lam φ t ω = pdsg lam (fun s => vecMulVec (φ s ω) (φ s ω)) t := by
  unfold ridgeV
  rw [ridgeDesign_fin_eq]
  rfl

/-- The radius `β_t` of the contrast safeguard is positive and satisfies the growth
condition `b_t² ≤ B_0 + B_1 log (1 + t)` of Theorem `v13-b-termination` (bounded features,
`δ < 1`). -/
lemma ridgeBeta_growth [Nonempty n] {lam σ δ B Lsq : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : 0 ≤ B) (hL : 0 ≤ Lsq) (φ : ℕ → Ω → n → ℝ) (ω : Ω)
    (t : ℕ) (hφ : ∀ s < t, φ s ω ⬝ᵥ φ s ω ≤ Lsq) :
    0 < ridgeBeta lam σ δ B φ t ω ∧ ridgeBeta lam σ δ B φ t ω ^ 2 ≤
      (2 * σ ^ 2 * (Fintype.card n * Real.log (1 + Lsq / (Fintype.card n * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * B ^ 2)) +
      2 * σ ^ 2 * Fintype.card n * Real.log (1 + t) := by
  have hu : 0 < 2 * Real.log (1 / δ) := by
    have : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    linarith
  have hpsd : ∀ s, (vecMulVec (φ s ω) (φ s ω)).PosSemidef := by
    intro s
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · ext i j
      simp [vecMulVec_apply, mul_comm]
    · rw [star_trivial, vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm x (φ s ω)]
      exact mul_self_nonneg _
  have h := radius_growth hlam hpsd hL t
    (fun j hj => by rw [trace_vecMulVec]; exact hφ j hj) hσ hu
    (mul_nonneg (Real.sqrt_nonneg lam) hB)
  have e : (Real.sqrt lam * B) ^ 2 = lam * B ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
  rw [e] at h
  unfold ridgeBeta
  rw [ridgeV_eq_pdsg, add_comm (Real.sqrt lam * B), add_comm (2 * Real.log (1 / δ))]
  exact h

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Theorem `v13-b-termination`, last sentence: "with simultaneous coverage probability at
least `1 - δ`, the unbudgeted rule is uniformly `δ`-correct on the declared class".**

Protocol model on a probability space.  Measurements: predictable features `φ_s` (the query
of step `s` is chosen from the past), responses `φ_s·θ* + η_s` with conditionally
`σ`-sub-Gaussian noise, `‖θ*‖ ≤ B`; `V_t`, `θ̂_t`, `β_t` are the ridge design, estimate and
the self-normalized radius.  Structure: terminals `Tm` of the finite DAG with zero-residual
linear means `mean z = φ_z·θ*`, root actions `Act`.  Checkpoint data (arbitrary functions of
the outcome and time, no measurability needed): the stopping decision, returned action,
leader, set of materialized terminals, verified radius `b_t ≥ β_t`, verified singleton caps
of the materialized outside terminals, and frontier bounds of a sound outside cover (sound
on the event `‖θ* - θ̂_t‖_{V_t} ≤ b_t`: the contract of the theorem).  The rule stops only
if all these bounds are `≤ ε`.

Conclusion: the probability that the rule ever stops and returns an action that is not
`ε`-optimal is at most `δ`.  The simultaneous confidence event is not assumed: it is
`ay_radius_whp` (hence `self_normalized_bound`), and soundness on it is `v13_b_sound`. -/
theorem v13_b_delta_correct [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {σ lam δ B ε : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hδ : 0 < δ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    {η : ℕ → Ω → ℝ} {φ : ℕ → Ω → n → ℝ} (θs : n → ℝ) (hθ : θs ⬝ᵥ θs ≤ B ^ 2)
    (hφ : ∀ s, Measurable[ℱ s] (φ s)) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μ (ℱ s) (η s) σ)
    {Tm Act Fr : Type*} (mean : Tm → ℝ) (under : Act → Tm → Prop) (feat : Tm → n → ℝ)
    (hlin : ∀ z, mean z = feat z ⬝ᵥ θs)
    (stop : Ω → ℕ → Prop) (act : Ω → ℕ → Act) (lead : Ω → ℕ → Tm) (mat : Ω → ℕ → Tm → Prop)
    (b : Ω → ℕ → ℝ) (Ucap : Ω → ℕ → Tm → ℝ) (Ufr : Ω → ℕ → Fr → ℝ)
    (hb : ∀ ω t, stop ω t → ridgeBeta lam σ δ B φ t ω ≤ b ω t)
    (hlead : ∀ ω t, stop ω t → under (act ω t) (lead ω t) ∧ mat ω t (lead ω t))
    (hcap : ∀ ω t, stop ω t → ∀ z, mat ω t z → ¬ under (act ω t) z →
      (feat z - feat (lead ω t)) ⬝ᵥ ridgeEst lam φ η θs t ω +
        b ω t * Real.sqrt (qinv (ridgeV lam φ t ω) (feat z - feat (lead ω t))) ≤ Ucap ω t z ∧
      Ucap ω t z ≤ ε)
    (hcover : ∀ ω t, stop ω t →
      (θs - ridgeEst lam φ η θs t ω) ⬝ᵥ ridgeV lam φ t ω *ᵥ (θs - ridgeEst lam φ η θs t ω) ≤
        b ω t ^ 2 →
      ∀ z, ¬ mat ω t z → ¬ under (act ω t) z → ∃ v, mean z - mean (lead ω t) ≤ Ufr ω t v)
    (hfr : ∀ ω t, stop ω t → ∀ v, Ufr ω t v ≤ ε) :
    μ {ω | ∃ t, stop ω t ∧ ∃ a' z', under a' z' ∧
      ∀ z, under (act ω t) z → mean z + ε < mean z'} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans (ay_radius_whp ℱ hσ hlam hδ hB θs hθ hφ hη hsub)
  rintro ω ⟨t, hs, a', z', hz', hbad⟩
  refine ⟨t, ?_⟩
  by_contra hcon
  have hrad : Real.sqrt ((ridgeEst lam φ η θs t ω - θs) ⬝ᵥ
      ridgeV lam φ t ω *ᵥ (ridgeEst lam φ η θs t ω - θs)) ≤ ridgeBeta lam σ δ B φ t ω :=
    not_lt.mp hcon
  have hV : Coercive (ridgeV lam φ t ω) lam := ridgeDesign_coercive lam _
  have hβb := hrad.trans (hb ω t hs)
  have hb0 : 0 ≤ b ω t := (Real.sqrt_nonneg _).trans hβb
  have hconf : (θs - ridgeEst lam φ η θs t ω) ⬝ᵥ
      ridgeV lam φ t ω *ᵥ (θs - ridgeEst lam φ η θs t ω) ≤ b ω t ^ 2 := by
    rw [quad_neg_sub]
    exact (Real.sqrt_le_left hb0).mp hβb
  obtain ⟨z, hz, hle⟩ := v13_b_sound hV hlam mean under (mat ω t) feat θs
    (ridgeEst lam φ η θs t ω) (fun z _ => hlin z) hb0 hε hconf (act ω t) (lead ω t)
    (hlead ω t hs).1 (hlead ω t hs).2 (Ucap ω t)
    (fun z hm hu => (hcap ω t hs z hm hu).1) (fun z hm hu => (hcap ω t hs z hm hu).2)
    (Ufr ω t) (hcover ω t hs hconf) (hfr ω t hs) a' z' hz'
  linarith [hbad z hz]

/-- **Theorem `v13-b-termination`: `(ε,δ)`-correctness together with the cost bound and
termination**, for the protocol model of `v13_b_delta_correct` with `V_0 = λ I`,
`‖φ‖² ≤ L²`, `0 < δ < 1`, when the gate uses the confidence radius `b_t = β_t` (whose
growth `β_t² ≤ B_0 + B_1 log (1 + t)` is proved in `ridgeBeta_growth`, not assumed):

1. the rule is `δ`-correct (`v13_b_delta_correct`);
2. on every outcome, every measurement prefix whose blocks start with a gate-accepted query
   obeys the cost bound `eq. v13-b-cost` with `b̄` any bound of the checkpoint radii
   (`v13_b_cost`);
3. on every outcome there is no infinite sequence of gate-accepted measurement blocks
   (`v13_b_terminates`); fresh expansions are finite in a finite DAG. -/
theorem v13_b_delta_complete [Nonempty n] [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {σ lam δ B ε Lsq : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hL : 0 ≤ Lsq)
    {η : ℕ → Ω → ℝ} {φ : ℕ → Ω → n → ℝ} (hφL : ∀ s ω, φ s ω ⬝ᵥ φ s ω ≤ Lsq)
    (θs : n → ℝ) (hθ : θs ⬝ᵥ θs ≤ B ^ 2)
    (hφ : ∀ s, Measurable[ℱ s] (φ s)) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μ (ℱ s) (η s) σ)
    {Tm Act Fr : Type*} (mean : Tm → ℝ) (under : Act → Tm → Prop) (feat : Tm → n → ℝ)
    (hlin : ∀ z, mean z = feat z ⬝ᵥ θs)
    (stop : Ω → ℕ → Prop) (act : Ω → ℕ → Act) (lead : Ω → ℕ → Tm) (mat : Ω → ℕ → Tm → Prop)
    (b : Ω → ℕ → ℝ) (Ucap : Ω → ℕ → Tm → ℝ) (Ufr : Ω → ℕ → Fr → ℝ)
    (hb : ∀ ω t, stop ω t → ridgeBeta lam σ δ B φ t ω ≤ b ω t)
    (hlead : ∀ ω t, stop ω t → under (act ω t) (lead ω t) ∧ mat ω t (lead ω t))
    (hcap : ∀ ω t, stop ω t → ∀ z, mat ω t z → ¬ under (act ω t) z →
      (feat z - feat (lead ω t)) ⬝ᵥ ridgeEst lam φ η θs t ω +
        b ω t * Real.sqrt (qinv (ridgeV lam φ t ω) (feat z - feat (lead ω t))) ≤ Ucap ω t z ∧
      Ucap ω t z ≤ ε)
    (hcover : ∀ ω t, stop ω t →
      (θs - ridgeEst lam φ η θs t ω) ⬝ᵥ ridgeV lam φ t ω *ᵥ (θs - ridgeEst lam φ η θs t ω) ≤
        b ω t ^ 2 →
      ∀ z, ¬ mat ω t z → ¬ under (act ω t) z → ∃ v, mean z - mean (lead ω t) ≤ Ufr ω t v)
    (hfr : ∀ ω t, stop ω t → ∀ v, Ufr ω t v ≤ ε) :
    μ {ω | ∃ t, stop ω t ∧ ∃ a' z', under a' z' ∧
      ∀ z, under (act ω t) z → mean z + ε < mean z'} ≤ ENNReal.ofReal δ ∧
    (∀ (ω : Ω) (N kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (F : Finset ℕ) (r : ℕ → ℕ)
      (W : ∀ j, Matrix n (Fin (r j)) ℝ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (a bbar : ℝ) (cmt νmt : ℕ → ℝ),
      Function.Injective Ws.mulVec → F ⊆ range N →
      (∀ j ∈ F, Function.Injective (W j).mulVec) →
      (∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) → 0 < cmin →
      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
      0 < a → (∀ f ∈ F, ridgeBeta lam σ δ B φ f ω ≤ bbar) →
      (∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax) → (∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f ∈ F, a ^ 2 / (4 * ridgeBeta lam σ δ B φ f ω ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (ridgeV lam φ f ω) (W f) (φ f ω) (c f)) →
      ∑ j ∈ range N, c j ≤
        8 * H * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
          (kk * Real.log (1 + N * Lsq / lam))) ∧
    (∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : ∀ j, Matrix n (Fin (r j)) ℝ)
      (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a : ℝ) (cmt νmt : ℕ → ℝ),
      (∀ j, first j → Function.Injective (W j).mulVec) → 0 < cmin →
      (∀ j, cmin ≤ c j ∧ c j ≤ cmax) → (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < a →
      (∀ f, first f → 0 < cmt f ∧ cmt f ≤ cmax) →
      (∀ f, first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
      (∀ f, first f → a ^ 2 / (4 * ridgeBeta lam σ δ B φ f ω ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
        crate (ridgeV lam φ f ω) (W f) (φ f ω) (c f)) → False) := by
  have hV0 : Coercive (lam • (1 : Matrix n n ℝ)) lam := coercive_smul_one
  refine ⟨v13_b_delta_correct ℱ hσ hlam hδ0 hB hε θs hθ hφ hη hsub mean under feat hlin stop
    act lead mat b Ucap Ufr hb hlead hcap hcover hfr, ?_, ?_⟩
  · intro ω N kk Ws F r W c cmin cmax H g a bbar cmt νmt hWs hF hW hsubW hcmin hc hg ha hbb
      hcmt hνmt hacc
    have h := v13_b_cost hV0 hlam hL (fun s => φ s ω) N (fun j _ => hφL j ω) hWs F hF r W hW
      hsubW c hcmin hc H g hg ha (bbar := bbar) (fun f => ridgeBeta lam σ δ B φ f ω) cmt νmt
      (fun f hf => ⟨(ridgeBeta_growth hlam hσ hδ0 hδ1 hB hL φ ω f (fun s _ => hφL s ω)).1,
        hbb f hf⟩) hcmt hνmt
      (fun f hf => by rw [← ridgeV_eq_dsg]; exact hacc f hf)
    rwa [Fintype.card_fin] at h
  · intro ω first r W c cmin cmax H g a cmt νmt hW hcmin hc hg ha hcmt hνmt hacc
    have hlog : 0 ≤ Real.log (1 + Lsq / (Fintype.card n * lam)) :=
      Real.log_nonneg (by have : 0 ≤ Lsq / (Fintype.card n * lam) := by positivity
                          linarith)
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hB0 : 0 < 2 * σ ^ 2 * (Fintype.card n * Real.log (1 + Lsq / (Fintype.card n * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * B ^ 2) := by
      have h1 : 0 ≤ (Fintype.card n : ℝ) * Real.log (1 + Lsq / (Fintype.card n * lam)) :=
        mul_nonneg (Nat.cast_nonneg _) hlog
      have h2 : 0 ≤ lam * B ^ 2 := by positivity
      have h3 : 0 < σ ^ 2 := by positivity
      nlinarith
    exact v13_b_terminates hV0 hlam hL (fun s => φ s ω) (fun j => hφL j ω) first r W hW c
      hcmin hc H g hg ha hB0 (B1 := 2 * σ ^ 2 * Fintype.card n) (by positivity)
      (fun f => ridgeBeta lam σ δ B φ f ω) cmt νmt
      (fun f _ => ridgeBeta_growth hlam hσ hδ0 hδ1 hB hL φ ω f (fun s _ => hφL s ω)) hcmt hνmt
      (fun f hf => by rw [← ridgeV_eq_dsg]; exact hacc f hf)

end DeltaCorrect

/-! ### `prop:panel-confidence`, general case: vector noise with a joint matrix proxy

The fixed-`v` process `exp (vᵀ S_n - ½ vᵀ (G_n - λ I) v)` is a supermartingale; mixing against
`N(0, λ⁻¹ I_r)` and the `r`-dimensional Gaussian integral for a general `G ≻ 0` give the
closed-form mixture `(λ^r / det G_n)^{1/2} exp (½ ‖S_n‖²_{G_n⁻¹})`; Ville's inequality gives
the simultaneous bound. -/

section GaussInt

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r]

open scoped MatrixOrder in
/-- A coercive symmetric matrix factors as `V = Cᵀ C` with `C` invertible. -/
lemma coercive_factor {V : Matrix r r ℝ} {lam : ℝ} (hV : Coercive V lam) (hlam : 0 < lam) :
    ∃ C : Matrix r r ℝ, V = Cᵀ * C ∧ IsUnit C.det := by
  have hpsd : V.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · show Vᴴ = V
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hV.symm]
    · rw [star_trivial]
      exact hV.psd hlam x
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  have hC' : V = Cᵀ * C := by
    rw [hC, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨C, hC', ?_⟩
  have hdet := hV.isUnit_det hlam
  rw [hC', Matrix.det_mul, Matrix.det_transpose] at hdet
  exact isUnit_of_mul_isUnit_left hdet

lemma integral_exp_lin_sq (b : ℝ) :
    Integrable (fun z : ℝ => Real.exp (b * z - z ^ 2 / 2)) ∧
      ∫ z : ℝ, Real.exp (b * z - z ^ 2 / 2) =
        Real.sqrt (2 * Real.pi) * Real.exp (b ^ 2 / 2) := by
  have h := integral_exp_quadratic (b := 1 / 2) (by norm_num) b 0
  have e : (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2 + b * z + 0)) =
      fun z => Real.exp (b * z - z ^ 2 / 2) := by
    funext z
    congr 1
    ring
  rw [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have e1 : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  have e2 : b ^ 2 / (4 * (1 / 2)) + 0 = b ^ 2 / 2 := by ring
  rw [e1, e2]

/-- **The `r`-dimensional Gaussian integral for a general symmetric `G ≻ 0`:**
`∫ exp (vᵀ S - ½ vᵀ G v) dv = ((2π)^r / det G)^{1/2} exp (½ Sᵀ G⁻¹ S)`.
Proof: factor `G = Cᵀ C`, change variables `v = C⁻¹ w` (Lebesgue measure scales by
`|det C|⁻¹`), and use Fubini for the product of one-dimensional Gaussian integrals. -/
theorem lintegral_gauss_quad {G : Matrix r r ℝ} {lam : ℝ} (hG : Coercive G lam)
    (hlam : 0 < lam) (S : r → ℝ) :
    ∫⁻ v : r → ℝ, ENNReal.ofReal (Real.exp (v ⬝ᵥ S - v ⬝ᵥ G *ᵥ v / 2)) =
      ENNReal.ofReal (Real.sqrt ((2 * Real.pi) ^ Fintype.card r / G.det) *
        Real.exp (qinv G S / 2)) := by
  obtain ⟨C, hC, hCdet⟩ := coercive_factor hG hlam
  have hdetT : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have hdetC : C.det ≠ 0 := hCdet.ne_zero
  have hdetM : (C⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdetC
  have hMGM : (C⁻¹)ᵀ * G * C⁻¹ = 1 := by
    rw [hC, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hCdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetT]
  have hGinv : G⁻¹ = C⁻¹ * (C⁻¹)ᵀ := by
    rw [hC, Matrix.mul_inv_rev, transpose_nonsing_inv]
  obtain ⟨f, hf⟩ : ∃ f : (r → ℝ) → ℝ≥0∞,
      f = fun v => ENNReal.ofReal (Real.exp (v ⬝ᵥ S - v ⬝ᵥ G *ᵥ v / 2)) := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_dotProduct measurable_id measurable_const).sub
        ((measurable_qform measurable_id measurable_const measurable_id).div_const 2)))
  have hlin : Measurable (Matrix.toLin' C⁻¹) :=
    (Matrix.toLin' C⁻¹).continuous_of_finiteDimensional.measurable
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdetM
  have h1 : ∫⁻ w : r → ℝ, f (Matrix.toLin' C⁻¹ w) =
      ENNReal.ofReal |((C⁻¹).det)⁻¹| * ∫⁻ v : r → ℝ, f v := by
    calc ∫⁻ w : r → ℝ, f (Matrix.toLin' C⁻¹ w)
        = ∫⁻ v, f v ∂(Measure.map (Matrix.toLin' C⁻¹) volume) := (lintegral_map hfm hlin).symm
      _ = ∫⁻ v, f v ∂(ENNReal.ofReal |((C⁻¹).det)⁻¹| • (volume : Measure (r → ℝ))) := by
          rw [hmap]
      _ = ENNReal.ofReal |((C⁻¹).det)⁻¹| * ∫⁻ v : r → ℝ, f v := lintegral_smul_measure _ _
  obtain ⟨b, hb⟩ : ∃ b : r → ℝ, b = (C⁻¹)ᵀ *ᵥ S := ⟨_, rfl⟩
  have hfw : ∀ w : r → ℝ, f (Matrix.toLin' C⁻¹ w) =
      ENNReal.ofReal (∏ i, Real.exp (b i * w i - w i ^ 2 / 2)) := by
    intro w
    have e1 : (C⁻¹ *ᵥ w) ⬝ᵥ S = ∑ i, b i * w i := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← hb]
      rfl
    have e2 : (C⁻¹ *ᵥ w) ⬝ᵥ G *ᵥ (C⁻¹ *ᵥ w) = ∑ i, w i ^ 2 := by
      rw [← conj_bilin, hMGM, one_mulVec]
      simp [dotProduct, sq]
    have hexp : (C⁻¹ *ᵥ w) ⬝ᵥ S - (C⁻¹ *ᵥ w) ⬝ᵥ G *ᵥ (C⁻¹ *ᵥ w) / 2 =
        ∑ i, (b i * w i - w i ^ 2 / 2) := by
      rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_div]
    rw [hf, Matrix.toLin'_apply]
    show ENNReal.ofReal (Real.exp ((C⁻¹ *ᵥ w) ⬝ᵥ S -
      (C⁻¹ *ᵥ w) ⬝ᵥ G *ᵥ (C⁻¹ *ᵥ w) / 2)) = _
    rw [hexp, Real.exp_sum]
  have hint : Integrable (fun w : r → ℝ => ∏ i, Real.exp (b i * w i - w i ^ 2 / 2)) :=
    Integrable.fintype_prod (f := fun i z => Real.exp (b i * z - z ^ 2 / 2))
      (μ := fun _ => volume) (fun i => (integral_exp_lin_sq (b i)).1)
  have h2 : ∫⁻ w : r → ℝ, ENNReal.ofReal (∏ i, Real.exp (b i * w i - w i ^ 2 / 2)) =
      ENNReal.ofReal (∏ i : r, (Real.sqrt (2 * Real.pi) * Real.exp (b i ^ 2 / 2))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun w => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
    congr 1
    rw [integral_fintype_prod_volume_eq_prod (fun i z => Real.exp (b i * z - z ^ 2 / 2))]
    exact Finset.prod_congr rfl fun i _ => (integral_exp_lin_sq (b i)).2
  have h3 : ∏ i : r, (Real.sqrt (2 * Real.pi) * Real.exp (b i ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) ^ Fintype.card r * Real.exp (qinv G S / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div]
    congr 1
    unfold qinv
    rw [hGinv, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hb]
    simp [dotProduct, sq]
  have hpos : 0 < |((C⁻¹).det)⁻¹| := abs_pos.mpr (inv_ne_zero hdetM)
  have hI : ENNReal.ofReal |((C⁻¹).det)⁻¹| * ∫⁻ v : r → ℝ, f v =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) ^ Fintype.card r * Real.exp (qinv G S / 2)) := by
    rw [← h1]
    simp_rw [hfw]
    rw [h2, h3]
  have hval : Real.sqrt ((2 * Real.pi) ^ Fintype.card r / G.det) * Real.exp (qinv G S / 2) =
      (Real.sqrt (2 * Real.pi) ^ Fintype.card r * Real.exp (qinv G S / 2)) /
        |((C⁻¹).det)⁻¹| := by
    have hdG : G.det = C.det ^ 2 := by
      rw [hC, det_mul, det_transpose]
      ring
    have habs : |((C⁻¹).det)⁻¹| = |C.det| := by
      rw [det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]
    have hsp : Real.sqrt ((2 * Real.pi) ^ Fintype.card r) =
        Real.sqrt (2 * Real.pi) ^ Fintype.card r := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt (by positivity)]
    rw [habs, hdG, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, hsp]
    ring
  have hfv : ∫⁻ v : r → ℝ, ENNReal.ofReal (Real.exp (v ⬝ᵥ S - v ⬝ᵥ G *ᵥ v / 2)) =
      ∫⁻ v : r → ℝ, f v := by rw [hf]
  rw [hfv, hval, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  exact hI

end GaussInt

section VecSN

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {Ω : Type*}

/-- `S_n = ∑_{t<n} ζ_t`. -/
noncomputable def vsum (ζ : ℕ → Ω → r → ℝ) (n : ℕ) (ω : Ω) : r → ℝ := ∑ t ∈ range n, ζ t ω

/-- `G_n = λ I + ∑_{t<n} B_t`. -/
noncomputable def vdes (lam : ℝ) (B : ℕ → Ω → Matrix r r ℝ) (n : ℕ) (ω : Ω) : Matrix r r ℝ :=
  pdsg lam (fun t => B t ω) n

/-- The fixed-`v` exponential process times the prior density factor:
`exp (vᵀ S_n - ½ vᵀ G_n v) = exp (vᵀ S_n - ½ vᵀ (G_n - λ I) v) · exp (-λ ‖v‖² / 2)`. -/
noncomputable def vexp (lam : ℝ) (B : ℕ → Ω → Matrix r r ℝ) (ζ : ℕ → Ω → r → ℝ) (n : ℕ)
    (v : r → ℝ) (ω : Ω) : ℝ :=
  Real.exp (v ⬝ᵥ vsum ζ n ω - v ⬝ᵥ vdes lam B n ω *ᵥ v / 2)

/-- The closed-form Gaussian mixture `(λ^r / det G_n)^{1/2} exp (½ ‖S_n‖²_{G_n⁻¹})`. -/
noncomputable def vmix (lam : ℝ) (B : ℕ → Ω → Matrix r r ℝ) (ζ : ℕ → Ω → r → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  Real.sqrt (lam ^ Fintype.card r / (vdes lam B n ω).det) *
    Real.exp (qinv (vdes lam B n ω) (vsum ζ n ω) / 2)

lemma vdes_coercive {lam : ℝ} (hlam : 0 < lam) {B : ℕ → Ω → Matrix r r ℝ}
    (hB : ∀ t ω, (B t ω).PosSemidef) (n : ℕ) (ω : Ω) : Coercive (vdes lam B n ω) lam :=
  pdsg_coercive hlam (fun t => hB t ω) n

lemma vexp_succ (lam : ℝ) (B : ℕ → Ω → Matrix r r ℝ) (ζ : ℕ → Ω → r → ℝ) (n : ℕ)
    (v : r → ℝ) (ω : Ω) :
    vexp lam B ζ (n + 1) v ω =
      vexp lam B ζ n v ω * Real.exp (v ⬝ᵥ ζ n ω - v ⬝ᵥ B n ω *ᵥ v / 2) := by
  unfold vexp vsum vdes
  rw [pdsg_succ, Finset.sum_range_succ, dotProduct_add, add_mulVec, dotProduct_add,
    ← Real.exp_add]
  congr 1
  ring

lemma vmix_zero {lam : ℝ} (hlam : 0 < lam) (B : ℕ → Ω → Matrix r r ℝ) (ζ : ℕ → Ω → r → ℝ)
    (ω : Ω) : vmix lam B ζ 0 ω = 1 := by
  have h := (pow_pos hlam (Fintype.card r)).ne'
  simp [vmix, vdes, vsum, pdsg, qinv, h]

/-- The closed form is the Gaussian mixture of the fixed-`v` processes (mixing measure
`N(0, λ⁻¹ I_r)`, written with its Lebesgue density). -/
lemma vmix_eq_lintegral {lam : ℝ} (hlam : 0 < lam) {B : ℕ → Ω → Matrix r r ℝ}
    (hB : ∀ t ω, (B t ω).PosSemidef) (ζ : ℕ → Ω → r → ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (vmix lam B ζ n ω) =
      ENNReal.ofReal (Real.sqrt (lam ^ Fintype.card r / (2 * Real.pi) ^ Fintype.card r)) *
        ∫⁻ v : r → ℝ, ENNReal.ofReal (vexp lam B ζ n v ω) := by
  unfold vexp
  rw [lintegral_gauss_quad (vdes_coercive hlam hB n ω) hlam,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  unfold vmix
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2
  have h2 : (2 * Real.pi) ^ Fintype.card r ≠ 0 := by positivity
  have hd := ((vdes_coercive hlam hB n ω).det_pos hlam).ne'
  field_simp

section Meas

variable {mΩ : MeasurableSpace Ω}

lemma measurable_vsum {ζ : ℕ → Ω → r → ℝ} {n : ℕ} (hζ : ∀ t < n, Measurable (ζ t)) :
    Measurable (vsum ζ n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [vsum, Finset.sum_apply]
  exact Finset.measurable_sum _ fun t ht => (measurable_pi_apply i).comp (hζ t (mem_range.mp ht))

lemma measurable_vdes (lam : ℝ) {B : ℕ → Ω → Matrix r r ℝ} {n : ℕ}
    (hB : ∀ t < n, Measurable (B t)) : Measurable (vdes lam B n) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [vdes, pdsg, Matrix.add_apply, Matrix.sum_apply]
  exact measurable_const.add
    (Finset.measurable_sum _ fun t ht => (hB t (mem_range.mp ht)).eval_matrix)

end Meas

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- A nonnegative adapted process whose integrals over `ℱ t`-measurable sets decrease is a
supermartingale (the lower-integral form). -/
theorem supermartingale_of_setLIntegral_succ_le [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℕ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ f t ω) (hmeas : ∀ t, Measurable[ℱ t] (f t))
    (h0 : Integrable (f 0) μ)
    (hset : ∀ t A, MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, ENNReal.ofReal (f (t + 1) ω) ∂μ ≤ ∫⁻ ω in A, ENNReal.ofReal (f t ω) ∂μ) :
    Supermartingale f ℱ μ := by
  have hfin : ∀ t, ∫⁻ ω, ENNReal.ofReal (f t ω) ∂μ < ∞ := by
    intro t
    induction t with
    | zero => exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hnn 0))).mp h0.2
    | succ t ih =>
      have h := hset t Set.univ MeasurableSet.univ
      rw [Measure.restrict_univ] at h
      exact h.trans_lt ih
  have hint : ∀ t, Integrable (f t) μ := fun t =>
    ⟨((hmeas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hnn t))).mpr (hfin t)⟩
  refine supermartingale_of_setIntegral_succ_le
    (fun t => stronglyMeasurable_of_measurable_real (hmeas t)) hint fun t A hA => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn (t + 1)))
      (hint (t + 1)).aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn t))
      (hint t).aestronglyMeasurable.restrict]
  exact ENNReal.toReal_mono
    (ne_of_lt ((setLIntegral_le_lintegral _ _).trans_lt (hfin t))) (hset t A hA)

/-- **The vector-noise Gaussian mixture is a nonnegative supermartingale.**

`B t` is `ℱ t`-measurable (predictable) and positive semidefinite, `ζ t` is
`ℱ (t + 1)`-measurable with conditional moment proxy `B t` in integrated form:
`E[exp (vᵀ ζ_t - ½ vᵀ B_t v) 1_A] ≤ P(A)` for every fixed `v` and `A ∈ ℱ t`
(i.e. `E[e^{vᵀ ζ_t} | ℱ_t] ≤ e^{vᵀ B_t v / 2}`).  Then
`(λ^r / det G_n)^{1/2} exp (½ ‖S_n‖²_{G_n⁻¹})` is a supermartingale with initial value `1`. -/
theorem vmix_supermartingale [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {lam : ℝ}
    (hlam : 0 < lam) {B : ℕ → Ω → Matrix r r ℝ} {ζ : ℕ → Ω → r → ℝ}
    (hBm : ∀ t, Measurable[ℱ t] (B t)) (hBpsd : ∀ t ω, (B t ω).PosSemidef)
    (hζ : ∀ t, Measurable[ℱ (t + 1)] (ζ t))
    (hsub : ∀ t (v : r → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (v ⬝ᵥ ζ t ω - v ⬝ᵥ B t ω *ᵥ v / 2)) ∂μ ≤ μ A) :
    Supermartingale (vmix lam B ζ) ℱ μ := by
  have hSn : ∀ n, Measurable[ℱ n] (vsum ζ n) := fun n =>
    measurable_vsum fun t ht => (hζ t).mono (ℱ.mono (Nat.succ_le_of_lt ht)) le_rfl
  have hGn : ∀ n, Measurable[ℱ n] (vdes lam B n) := fun n =>
    measurable_vdes lam fun t ht => (hBm t).mono (ℱ.mono ht.le) le_rfl
  have hexpn : ∀ n (v : r → ℝ), Measurable[ℱ n] fun ω => ENNReal.ofReal (vexp lam B ζ n v ω) :=
    fun n v => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_dotProduct measurable_const (hSn n)).sub
        ((measurable_qform measurable_const (hGn n) measurable_const).div_const 2)))
  have hjoint : ∀ k, Measurable
      (fun p : Ω × (r → ℝ) => ENNReal.ofReal (vexp lam B ζ k p.2 p.1)) := by
    intro k
    have hS : Measurable (vsum ζ k) := (hSn k).mono (ℱ.le k) le_rfl
    have hGk : Measurable (vdes lam B k) := (hGn k).mono (ℱ.le k) le_rfl
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_dotProduct measurable_snd (hS.comp measurable_fst)).sub
        ((measurable_qform measurable_snd (hGk.comp measurable_fst) measurable_snd).div_const 2)))
  refine supermartingale_of_setLIntegral_succ_le
    (fun t ω => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (fun n => ?_) ?_
    (fun n A hA => ?_)
  · have hq : Measurable[ℱ n] fun ω => qinv (vdes lam B n ω) (vsum ζ n ω) :=
      measurable_qform (hSn n) (measurable_inv_matrix.comp (hGn n)) (hSn n)
    have hd : Measurable[ℱ n] fun ω => (vdes lam B n ω).det := measurable_det_matrix.comp (hGn n)
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.div hd)).mul
      (Real.measurable_exp.comp (hq.div_const 2))
  · have h1 : vmix lam B ζ 0 = fun _ => 1 := funext fun ω => vmix_zero hlam B ζ ω
    rw [h1]
    exact integrable_const _
  · have hA0 : MeasurableSet A := ℱ.le n A hA
    simp_rw [vmix_eq_lintegral hlam hBpsd]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    have hsw : ∀ k, ∫⁻ ω in A, (∫⁻ v : r → ℝ, ENNReal.ofReal (vexp lam B ζ k v ω)) ∂μ =
        ∫⁻ v : r → ℝ, ∫⁻ ω in A, ENNReal.ofReal (vexp lam B ζ k v ω) ∂μ := fun k =>
      lintegral_lintegral_swap (f := fun ω v => ENNReal.ofReal (vexp lam B ζ k v ω))
        (hjoint k).aemeasurable
    rw [hsw (n + 1), hsw n]
    refine lintegral_mono fun v => ?_
    have hfmeas : Measurable fun ω =>
        ENNReal.ofReal (Real.exp (v ⬝ᵥ ζ n ω - v ⬝ᵥ B n ω *ᵥ v / 2)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_dotProduct measurable_const ((hζ n).mono (ℱ.le _) le_rfl)).sub
          ((measurable_qform measurable_const ((hBm n).mono (ℱ.le _) le_rfl)
            measurable_const).div_const 2)))
    have hstep := lintegral_mul_le_of_setLIntegral_le (ℱ.le n) hfmeas (hsub n v)
      (G := A.indicator fun ω => ENNReal.ofReal (vexp lam B ζ n v ω))
      ((hexpn n v).indicator hA)
    calc ∫⁻ ω in A, ENNReal.ofReal (vexp lam B ζ (n + 1) v ω) ∂μ
        = ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (vexp lam B ζ n v ω)) ω *
            ENNReal.ofReal (Real.exp (v ⬝ᵥ ζ n ω - v ⬝ᵥ B n ω *ᵥ v / 2)) ∂μ := by
          rw [← lintegral_indicator hA0]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, vexp_succ,
              ENNReal.ofReal_mul (show 0 ≤ vexp lam B ζ n v ω from (Real.exp_pos _).le)]
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
      _ ≤ ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (vexp lam B ζ n v ω)) ω ∂μ := hstep
      _ = ∫⁻ ω in A, ENNReal.ofReal (vexp lam B ζ n v ω) ∂μ := lintegral_indicator hA0 _

/-- **Self-normalized bound for vector noise with a predictable matrix proxy**, time-uniform
form.  Under the hypotheses of `vmix_supermartingale`, with probability at least `1 - δ`,
for all `n`, `‖S_n‖²_{G_n⁻¹} < 2 log (1/δ) + log (det G_n / λ^r)`. -/
theorem vector_self_normalized_bound [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {B : ℕ → Ω → Matrix r r ℝ}
    {ζ : ℕ → Ω → r → ℝ} (hBm : ∀ t, Measurable[ℱ t] (B t))
    (hBpsd : ∀ t ω, (B t ω).PosSemidef) (hζ : ∀ t, Measurable[ℱ (t + 1)] (ζ t))
    (hsub : ∀ t (v : r → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (v ⬝ᵥ ζ t ω - v ⬝ᵥ B t ω *ᵥ v / 2)) ∂μ ≤ μ A) :
    μ {ω | ∃ n, 2 * Real.log (1 / δ) +
          Real.log ((vdes lam B n ω).det / lam ^ Fintype.card r) ≤
        qinv (vdes lam B n ω) (vsum ζ n ω)} ≤ ENNReal.ofReal δ := by
  have hM := vmix_supermartingale ℱ hlam hBm hBpsd hζ hsub
  have h0 : ∫ ω, vmix lam B ζ 0 ω ∂μ ≤ 1 := by
    have h1 : vmix lam B ζ 0 = fun _ => 1 := funext fun ω => vmix_zero hlam B ζ ω
    rw [h1]
    simp
  have hville := ville_test hM
    (fun t ω => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) h0 (c := 1 / δ)
    (by positivity)
  rw [one_div_one_div] at hville
  refine (measure_mono ?_).trans hville
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hd := (vdes_coercive hlam hBpsd n ω).det_pos hlam
  have hpow : 0 < lam ^ Fintype.card r := pow_pos hlam _
  have hr : 0 < lam ^ Fintype.card r / (vdes lam B n ω).det := div_pos hpow hd
  have hlog : Real.log (lam ^ Fintype.card r / (vdes lam B n ω).det) =
      -Real.log ((vdes lam B n ω).det / lam ^ Fintype.card r) := by
    rw [← Real.log_inv, inv_div]
  have hsqrt : Real.sqrt (lam ^ Fintype.card r / (vdes lam B n ω).det) =
      Real.exp (Real.log (lam ^ Fintype.card r / (vdes lam B n ω).det) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
    congr 1
    ring
  show 1 / δ ≤ vmix lam B ζ n ω
  unfold vmix
  rw [hsqrt, ← Real.exp_add, hlog]
  calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end VecSN

/-! ### `prop:panel-confidence` and `thm:panel-complete` in general: joint matrix proxies -/

section PanelGeneral

open scoped ENNReal

variable {r : Type*} [Fintype r] [DecidableEq r] {P : Type*} {Ω : Type*}

/-- A public catalogue of raw panels with general joint sub-Gaussian proxies: panel `p`
consists of `msz p ≥ 1` raw assays with root-coordinate matrix `X p` and a known joint proxy
`C_p ≻ 0` (`Cm p`), as in the manuscript. -/
structure PanelCatG (P : Type*) (r : Type*) where
  /-- the number of raw assays of panel `p` -/
  msz : P → ℕ
  /-- root-coordinate rows -/
  X : ∀ p, Matrix (Fin (msz p)) r ℝ
  /-- the joint sub-Gaussian proxy `C_p` -/
  Cm : ∀ p, Matrix (Fin (msz p)) (Fin (msz p)) ℝ
  hpos : ∀ p, 0 < msz p
  hC : ∀ p, (Cm p).PosDef

namespace PanelCatG

variable (K : PanelCatG P r)

instance (p : P) : Nonempty (Fin (K.msz p)) := ⟨⟨0, K.hpos p⟩⟩

/-- `B_p = X_pᵀ A_p X_p`. -/
noncomputable def B (p : P) : Matrix r r ℝ := panelB (K.Cm p) (K.X p)

lemma B_posSemidef (p : P) : (K.B p).PosSemidef := panelB_posSemidef (K.hC p) (K.X p)

/-- The score noise `ζ = X_pᵀ A_p η` of panel `p` for the raw noise vector
`η = (e 0, …, e (m_p - 1))`. -/
noncomputable def zeta (p : P) (e : ℕ → ℝ) : r → ℝ :=
  (K.X p)ᵀ *ᵥ (panelA (K.Cm p) *ᵥ fun i : Fin (K.msz p) => e i)

/-- The design `G_n = λ I + ∑_{t<n} B_{p_t}`. -/
noncomputable def G (lam : ℝ) (pt : ℕ → Ω → P) (n : ℕ) (ω : Ω) : Matrix r r ℝ :=
  pdsg lam (fun t => K.B (pt t ω)) n

/-- The score `z_t = X_{p_t}ᵀ A_{p_t} Y_t` of the raw response `Y_t = X_{p_t} ξ + h 1 + η_t`
(`eq:panel-score`); `η t ω i` is the noise of assay `i` of panel number `t`. -/
noncomputable def score (pt : ℕ → Ω → P) (η : ℕ → Ω → ℕ → ℝ) (ξ : r → ℝ) (hoff : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : r → ℝ :=
  (K.X (pt t ω))ᵀ *ᵥ (panelA (K.Cm (pt t ω)) *ᵥ
    (K.X (pt t ω) *ᵥ ξ + hoff t ω • (1 : Fin (K.msz (pt t ω)) → ℝ) +
      fun i : Fin (K.msz (pt t ω)) => η t ω i))

/-- The ridge estimate `ξ̂_n = G_n⁻¹ (λ ξ₀ + ∑_{t<n} z_t)`. -/
noncomputable def est (lam : ℝ) (pt : ℕ → Ω → P) (η : ℕ → Ω → ℕ → ℝ) (ξ ξ0 : r → ℝ)
    (hoff : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : r → ℝ :=
  (K.G lam pt n ω)⁻¹ *ᵥ (lam • ξ0 + ∑ t ∈ range n, K.score pt η ξ hoff t ω)

/-- The radius `β_n = √(log (det G_n / λ^r) + 2 log (1/δ)) + √λ R` of `eq:panel-radius`. -/
noncomputable def beta (lam δ R : ℝ) (pt : ℕ → Ω → P) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (Real.log ((K.G lam pt n ω).det / lam ^ Fintype.card r) + 2 * Real.log (1 / δ)) +
    Real.sqrt lam * R

lemma sum_score (lam : ℝ) (pt : ℕ → Ω → P) (η : ℕ → Ω → ℕ → ℝ) (ξ : r → ℝ)
    (hoff : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    ∑ t ∈ range n, K.score pt η ξ hoff t ω =
      (K.G lam pt n ω - lam • (1 : Matrix r r ℝ)) *ᵥ ξ +
        ∑ t ∈ range n, K.zeta (pt t ω) (η t ω) := by
  have hG : K.G lam pt n ω - lam • (1 : Matrix r r ℝ) = ∑ t ∈ range n, K.B (pt t ω) := by
    unfold G pdsg
    rw [add_sub_cancel_left]
  rw [hG, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact panel_score (K.hC (pt t ω)) (K.X (pt t ω)) ξ (hoff t ω) _

lemma measurable_zeta (p : P) : Measurable fun e : ℕ → ℝ => K.zeta p e := by
  have h1 : Measurable fun e : ℕ → ℝ => fun i : Fin (K.msz p) => e i :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have h2 : Measurable fun y : Fin (K.msz p) → ℝ => (K.X p)ᵀ *ᵥ (panelA (K.Cm p) *ᵥ y) := by
    have : (fun y : Fin (K.msz p) → ℝ => (K.X p)ᵀ *ᵥ (panelA (K.Cm p) *ᵥ y)) =
        Matrix.toLin' ((K.X p)ᵀ * panelA (K.Cm p)) := by
      funext y
      rw [Matrix.toLin'_apply, mulVec_mulVec]
    rw [this]
    exact (Matrix.toLin' ((K.X p)ᵀ * panelA (K.Cm p))).continuous_of_finiteDimensional.measurable
  exact h2.comp h1

/-- `β_n` is positive and `β_n² ≤ B_0 + B_1 log (1 + n)`. -/
lemma beta_growth [Nonempty r] {lam δ R LB : ℝ} (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 ≤ R) (hLB0 : 0 ≤ LB)
    (hLB : ∀ p, (K.B p).trace ≤ LB) (pt : ℕ → Ω → P) (ω : Ω) (n : ℕ) :
    0 < K.beta lam δ R pt n ω ∧ K.beta lam δ R pt n ω ^ 2 ≤
      (2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * R ^ 2)) + 2 * Fintype.card r * Real.log (1 + n) := by
  have hu : 0 < 2 * Real.log (1 / δ) := by
    have : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    linarith
  have h := radius_growth hlam (fun t => K.B_posSemidef (pt t ω)) hLB0 n (fun j _ => hLB _)
    one_pos hu (mul_nonneg (Real.sqrt_nonneg lam) hR)
  have e : (Real.sqrt lam * R) ^ 2 = lam * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
  rw [e] at h
  simp only [one_mul, one_pow, mul_one] at h
  exact h

end PanelCatG

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Proposition `prop:panel-confidence`, score proxy along an adaptive run.**  If on each
event `{p_t = p₀}` the raw panel noise `η_t` has the joint conditional proxy `C_{p₀}` given
the past (`E[e^{uᵀ η_t} | ℱ_t] ≤ e^{uᵀ C_{p₀} u / 2}`, in integrated form), then the score
noise `ζ_t = X_{p_t}ᵀ A_{p_t} η_t` has the predictable conditional proxy `B_{p_t}`:
`E[exp (vᵀ ζ_t - ½ vᵀ B_{p_t} v) 1_A] ≤ P(A)` for `A ∈ ℱ_t`. -/
lemma panel_zeta_proxy [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (K : PanelCatG P r) (ℱ : Filtration ℕ m0) (pt : ℕ → Ω → P)
    (hpt : ∀ t, Measurable[ℱ t] (pt t)) (η : ℕ → Ω → ℕ → ℝ)
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
        ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}))
    (t : ℕ) (v : r → ℝ) (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (v ⬝ᵥ K.zeta (pt t ω) (η t ω) -
      v ⬝ᵥ K.B (pt t ω) *ᵥ v / 2)) ∂μ ≤ μ A := by
  have hA0 : MeasurableSet A := ℱ.le t A hA
  have hE0 : ∀ p0, MeasurableSet {ω | pt t ω = p0} := fun p0 =>
    ℱ.le t _ (hpt t (measurableSet_singleton p0))
  have hcover : A = ⋃ p0 ∈ (Finset.univ : Finset P), A ∩ {ω | pt t ω = p0} := by
    ext ω
    simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P))
      fun p0 => A ∩ {ω | pt t ω = p0} := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.2.symm.trans hj.2)
  have hmeas : ∀ p0 ∈ (Finset.univ : Finset P), MeasurableSet (A ∩ {ω | pt t ω = p0}) :=
    fun p0 _ => hA0.inter (hE0 p0)
  have hpiece : ∀ p0 : P, ∫⁻ ω in A ∩ {ω | pt t ω = p0},
      ENNReal.ofReal (Real.exp (v ⬝ᵥ K.zeta (pt t ω) (η t ω) -
        v ⬝ᵥ K.B (pt t ω) *ᵥ v / 2)) ∂μ ≤ μ (A ∩ {ω | pt t ω = p0}) := by
    intro p0
    obtain ⟨u, hu⟩ : ∃ u : Fin (K.msz p0) → ℝ, u = panelA (K.Cm p0) *ᵥ (K.X p0 *ᵥ v) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = v ⬝ᵥ K.B p0 *ᵥ v / 2 := ⟨_, rfl⟩
    have hquad : u ⬝ᵥ K.Cm p0 *ᵥ u / 2 = c := by
      rw [hu, hc, panel_proxy_quad (K.hC p0) (K.X p0) v]
      rfl
    have hcongr : ∫⁻ ω in A ∩ {ω | pt t ω = p0},
          ENNReal.ofReal (Real.exp (v ⬝ᵥ K.zeta (pt t ω) (η t ω) -
            v ⬝ᵥ K.B (pt t ω) *ᵥ v / 2)) ∂μ =
        ∫⁻ ω in A ∩ {ω | pt t ω = p0},
          ENNReal.ofReal (Real.exp (-c)) *
            ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ := by
      refine setLIntegral_congr_fun (hA0.inter (hE0 p0)) fun ω hω => ?_
      have hp : pt t ω = p0 := hω.2
      show ENNReal.ofReal (Real.exp (v ⬝ᵥ K.zeta (pt t ω) (η t ω) -
        v ⬝ᵥ K.B (pt t ω) *ᵥ v / 2)) = _
      rw [hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hc]
      have hdot : v ⬝ᵥ K.zeta p0 (η t ω) = ∑ i, u i * η t ω i := by
        unfold PanelCatG.zeta
        rw [panel_proxy_dot (K.hC p0), ← hu]
        rfl
      rw [hdot]
      congr 2
      ring
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hsub t p0 u A hA)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hquad, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (v ⬝ᵥ K.zeta (pt t ω) (η t ω) -
        v ⬝ᵥ K.B (pt t ω) *ᵥ v / 2)) ∂μ
      = ∑ p0, ∫⁻ ω in A ∩ {ω | pt t ω = p0},
          ENNReal.ofReal (Real.exp (v ⬝ᵥ K.zeta (pt t ω) (η t ω) -
            v ⬝ᵥ K.B (pt t ω) *ᵥ v / 2)) ∂μ := by
        conv_lhs => rw [hcover]
        exact lintegral_biUnion_finset hdisj hmeas _
    _ ≤ ∑ p0, μ (A ∩ {ω | pt t ω = p0}) := Finset.sum_le_sum fun p0 _ => hpiece p0
    _ = μ A := by rw [← measure_biUnion_finset hdisj hmeas, ← hcover]

/-- **Proposition `prop:panel-confidence`, `eq:panel-radius`, in general** (vector noise with
a joint matrix proxy; the statement of the manuscript).

Setting: a finite public catalogue `K` of raw panels with joint proxies `C_p ≻ 0`; the panel
`p_t` is chosen predictably (`pt t` is `ℱ t`-measurable; the choice may depend on all past
responses); the raw noise vector `η_t` of panel `t` is `ℱ (t + 1)`-measurable and has, on the
event `{p_t = p₀}`, the joint conditional sub-Gaussian proxy `C_{p₀}` given `ℱ t`
(`E[e^{uᵀ η_t} | ℱ_t] ≤ e^{uᵀ C_{p_t} u / 2}` for all `u`, integrated form `hsub`); the raw
response is `Y_t = X_{p_t} ξ + h_t 1 + η_t` with arbitrary nuisance offsets `h_t`,
`‖ξ - ξ₀‖ ≤ R`, `G_n = λ I + ∑_{t<n} B_{p_t}`, `ξ̂_n = G_n⁻¹ (λ ξ₀ + ∑_{t<n} z_t)`.

Then with probability at least `1 - δ`, simultaneously at every completed panel,
`‖ξ̂_n - ξ‖_{G_n} ≤ β_n = √(log (det G_n / λ^r) + 2 log (1/δ)) + √λ R`.

Proof as printed: score proxy (`panel_zeta_proxy`, from `panel_proxy_dot`,
`panel_proxy_quad`), fixed-`v` supermartingale, mixture over `N(0, λ⁻¹ I_r)` with the
`r`-dimensional Gaussian integral (`lintegral_gauss_quad`), Ville's inequality
(`vector_self_normalized_bound`), and the ridge term (`panel_radius_reduction`).  No
hypothesis stands for the self-normalized bound. -/
theorem panel_radius_whp [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    [IsProbabilityMeasure μ] (K : PanelCatG P r) (ℱ : Filtration ℕ m0) {lam δ R : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hR : 0 ≤ R)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ) (hη : ∀ t i, Measurable[ℱ (t + 1)] (fun ω => η t ω i))
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
        ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ) :
    μ {ω | ∃ n : ℕ, K.beta lam δ R pt n ω <
        Real.sqrt ((K.est lam pt η ξ ξ0 hoff n ω - ξ) ⬝ᵥ
          K.G lam pt n ω *ᵥ (K.est lam pt η ξ ξ0 hoff n ω - ξ))} ≤ ENNReal.ofReal δ := by
  have hBm : ∀ t, Measurable[ℱ t] (fun ω => K.B (pt t ω)) := fun t =>
    (Measurable.of_discrete (f := fun p => K.B p)).comp (hpt t)
  have hζ : ∀ t, Measurable[ℱ (t + 1)] (fun ω => K.zeta (pt t ω) (η t ω)) := by
    intro t
    have h1 : Measurable fun q : P × (ℕ → ℝ) => K.zeta q.1 q.2 :=
      measurable_from_prod_countable_right fun p => K.measurable_zeta p
    have h2a : Measurable[ℱ (t + 1)] (pt t) := (hpt t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h2b : Measurable[ℱ (t + 1)] (η t) :=
      (@measurable_pi_iff Ω ℕ (fun _ => ℝ) (ℱ (t + 1)) _ (η t)).mpr (hη t)
    have h2 : Measurable[ℱ (t + 1)] fun ω => (pt t ω, η t ω) := h2a.prodMk h2b
    exact h1.comp h2
  refine (measure_mono ?_).trans (vector_self_normalized_bound ℱ hlam hδ hBm
    (fun t ω => K.B_posSemidef _) hζ (panel_zeta_proxy K ℱ pt hpt η hsub))
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  show 2 * Real.log (1 / δ) + Real.log ((K.G lam pt n ω).det / lam ^ Fintype.card r) ≤
    qinv (K.G lam pt n ω) (∑ t ∈ range n, K.zeta (pt t ω) (η t ω))
  have hG : Coercive (K.G lam pt n ω) lam := pdsg_coercive hlam (fun t => K.B_posSemidef _) n
  by_contra hcon
  have hρ : Real.sqrt (qinv (K.G lam pt n ω) (∑ t ∈ range n, K.zeta (pt t ω) (η t ω))) ≤
      Real.sqrt (Real.log ((K.G lam pt n ω).det / lam ^ Fintype.card r) +
        2 * Real.log (1 / δ)) :=
    Real.sqrt_le_sqrt (by linarith [not_le.mp hcon])
  have h := panel_radius_reduction hG hlam ξ ξ0 _ _ hR
    (K.sum_score lam pt η ξ hoff ω n) hξ hρ
  exact absurd hn (not_lt.mpr h)

/-- **Theorem `thm:panel-complete`: "the uncapped policy terminates and is
`(ε,δ)`-correct", in general** (joint matrix proxies, the manuscript's observation contract).

Probabilistic setting of `panel_radius_whp`, `0 < δ < 1`, `tr B_p ≤ L_B`; roots `Rt` with
root coordinates `x`.

1. (`(ε,δ)`-correctness) for any stopping rule that stops at a completed-panel checkpoint
   with root `a` only when all verified upper enclosures
   `U_b ≥ (x_b - x_a)ᵀ ξ̂_n + b_n ‖x_b - x_a‖_{G_n⁻¹}` (verified radius `b_n ≥ β_n`) are at
   most `ε`, the probability of ever stopping at a root with some `(x_b - x_a)ᵀ ξ > ε`
   (regret `> ε`, by `shared_suffix_regret`) is at most `δ`;
2. (termination) on every outcome there is no infinite run of the panel policy whose blocks
   (of at most `H` panels) start with a panel accepted by the rate test with the radius
   `β_n` and `Γ_g ≤ Γ`; the hypothesis `b_n² = O(1 + log (1 + n))` of `panel_terminates` is
   discharged by `PanelCatG.beta_growth`.

Composition of `panel_radius_whp`, `panel_sound`, `panel_terminates`. -/
theorem panel_complete [Nonempty r] [Fintype P] [MeasurableSpace P]
    [MeasurableSingletonClass P] [IsProbabilityMeasure μ] (K : PanelCatG P r)
    (ℱ : Filtration ℕ m0) {lam δ R ε LB : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hR : 0 ≤ R) (hLB0 : 0 ≤ LB) (hLB : ∀ p, (K.B p).trace ≤ LB)
    (pt : ℕ → Ω → P) (hpt : ∀ t, Measurable[ℱ t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ) (hη : ∀ t i, Measurable[ℱ (t + 1)] (fun ω => η t ω i))
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω i)) ∂μ ≤
        ENNReal.ofReal (Real.exp (u ⬝ᵥ K.Cm p0 *ᵥ u / 2)) * μ (A ∩ {ω | pt t ω = p0}))
    (ξ ξ0 : r → ℝ) (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2) (hoff : ℕ → Ω → ℝ)
    {Rt : Type*} (x : Rt → r → ℝ) (stop : Ω → ℕ → Prop) (a : Ω → ℕ → Rt)
    (bn : Ω → ℕ → ℝ) (U : Ω → ℕ → Rt → ℝ)
    (hbn : ∀ ω n, stop ω n → K.beta lam δ R pt n ω ≤ bn ω n)
    (hU : ∀ ω n, stop ω n → ∀ b, (x b - x (a ω n)) ⬝ᵥ K.est lam pt η ξ ξ0 hoff n ω +
      bn ω n * Real.sqrt (qinv (K.G lam pt n ω) (x b - x (a ω n))) ≤ U ω n b)
    (hstop : ∀ ω n, stop ω n → ∀ b, U ω n b ≤ ε) :
    μ {ω | ∃ n, stop ω n ∧ ∃ b, ε < (x b - x (a ω n)) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ ∧
    ∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ)
      (as Γ : ℝ) (Γg : ℕ → ℝ), 0 < cmin → (∀ j, cmin ≤ c j ∧ c j ≤ cmax) →
      (∀ j, first (g j) ∧ g j ≤ j ∧ j < g j + H) → 0 < as →
      (∀ f, first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
      (∀ f, first f → as ^ 2 / (K.beta lam δ R pt f ω ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
        Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) → False := by
  constructor
  · refine (measure_mono ?_).trans
      (panel_radius_whp K ℱ hlam hδ0 hR pt hpt η hη hsub ξ ξ0 hξ hoff)
    rintro ω ⟨n, hs, b, hb⟩
    refine ⟨n, ?_⟩
    by_contra hcon
    have hrad := not_lt.mp hcon
    have hG : Coercive (K.G lam pt n ω) lam :=
      pdsg_coercive hlam (fun t => K.B_posSemidef _) n
    have hb0 : 0 ≤ bn ω n := (Real.sqrt_nonneg _).trans (hrad.trans (hbn ω n hs))
    have hconf : (ξ - K.est lam pt η ξ ξ0 hoff n ω) ⬝ᵥ
        K.G lam pt n ω *ᵥ (ξ - K.est lam pt η ξ ξ0 hoff n ω) ≤ bn ω n ^ 2 := by
      rw [quad_neg_sub]
      exact (Real.sqrt_le_left hb0).mp (hrad.trans (hbn ω n hs))
    exact absurd hb (not_lt.mpr
      (panel_sound hG hlam x ξ _ hb0 hconf (a ω n) (U ω n) (hU ω n hs) (hstop ω n hs) b))
  · intro ω first c cmin cmax H g as Γ Γg hcmin hc hg has hΓg hacc
    have hlog : 0 ≤ Real.log (1 + LB / (Fintype.card r * lam)) :=
      Real.log_nonneg (by have : 0 ≤ LB / (Fintype.card r * lam) := by positivity
                          linarith)
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    have hB0 : 0 < 2 * (Fintype.card r * Real.log (1 + LB / (Fintype.card r * lam)) +
        2 * Real.log (1 / δ)) + 2 * (lam * R ^ 2) := by
      have h1 : 0 ≤ (Fintype.card r : ℝ) * Real.log (1 + LB / (Fintype.card r * lam)) :=
        mul_nonneg (Nat.cast_nonneg _) hlog
      have h2 : 0 ≤ lam * R ^ 2 := by positivity
      linarith
    exact panel_terminates hlam (fun t => K.B (pt t ω)) (fun t => K.B_posSemidef _) hLB0
      (fun j => hLB _) first c hcmin hc H g hg has hB0
      (B1 := 2 * Fintype.card r) (by positivity) (fun f => K.beta lam δ R pt f ω) Γg
      (fun f _ => K.beta_growth hlam hδ0 hδ1 hR hLB0 hLB pt ω f) hΓg hacc

end PanelGeneral

end JointRootCert.CloseV13
