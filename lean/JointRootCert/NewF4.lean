/-
The bounded-feature mixture-versus-singleton acquisition separation
(manuscript section "Acquisition-complexity separation under identical stopping").

Model.  Two independent standard Gaussian noise tapes `ω (i, j)`, `i : Fin 2`, live on the
product space `Ω = Fin 2 × ℕ → ℝ` with the product measure `μ`.  A policy queries the coordinate
experiments `e₀`, `e₁`; with `n_i` queries of coordinate `i`, the ridge mean is
`m_i = (n_i θ_i + S_{i,n_i}) / (n_i + 1)`.  The exact root stopping rule is expressed by the
manuscript formulas `eq:f4-D`, `eq:f4-B` (`regA`, `regB`).
-/
import JointRootCert.ChiSquare
import JointRootCert.BernoulliInfo
import JointRootCert.RandomisedGauss

namespace JointRootCert.NewF4

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

/-! ### Parameters and the confidence radius -/

/-- `A_δ = 8 / δ`. -/
def Aδ (δ : ℝ) : ℝ := 8 / δ

/-- `L_t = log (A_δ (t+1)²)`. -/
def Lg (δ : ℝ) (t : ℕ) : ℝ := Real.log (Aδ δ * ((t : ℝ) + 1) ^ 2)

/-- `β_t = 1 + 2 √(log (A_δ (t+1)²))`. -/
def β (δ : ℝ) (t : ℕ) : ℝ := 1 + 2 * √(Lg δ t)

section Beta
variable {δ : ℝ}

lemma Aδ_gt (h0 : 0 < δ) (h1 : δ < 1) : 8 < Aδ δ := by
  unfold Aδ
  rw [lt_div_iff₀ h0]
  linarith

lemma logA_pos (h0 : 0 < δ) (h1 : δ < 1) : 0 < Real.log (Aδ δ) :=
  Real.log_pos (by linarith [Aδ_gt h0 h1])

lemma Lg_eq (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) :
    Lg δ t = Real.log (Aδ δ) + 2 * Real.log ((t : ℝ) + 1) := by
  have hA := Aδ_gt h0 h1
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  unfold Lg
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  push_cast
  ring

lemma Lg_pos (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) : 0 < Lg δ t := by
  rw [Lg_eq h0 h1]
  have := logA_pos h0 h1
  have : 0 ≤ Real.log ((t : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  linarith

lemma Lg_mono (h0 : 0 < δ) (h1 : δ < 1) {s t : ℕ} (hst : s ≤ t) : Lg δ s ≤ Lg δ t := by
  rw [Lg_eq h0 h1, Lg_eq h0 h1]
  have : Real.log ((s : ℝ) + 1) ≤ Real.log ((t : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hst)
  linarith

lemma beta_ge_one (δ : ℝ) (t : ℕ) : 1 ≤ β δ t := by
  unfold β
  have := Real.sqrt_nonneg (Lg δ t)
  linarith

lemma beta_pos (δ : ℝ) (t : ℕ) : 0 < β δ t := by linarith [beta_ge_one δ t]

lemma beta_mono (h0 : 0 < δ) (h1 : δ < 1) {s t : ℕ} (hst : s ≤ t) : β δ s ≤ β δ t := by
  unfold β
  have := Real.sqrt_le_sqrt (Lg_mono h0 h1 hst)
  linarith

lemma four_Lg_le_beta_sq (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) : 4 * Lg δ t ≤ β δ t ^ 2 := by
  unfold β
  have hs := Real.sq_sqrt (Lg_pos h0 h1 t).le
  have := Real.sqrt_nonneg (Lg δ t)
  nlinarith

lemma beta_sq_le (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) : β δ t ^ 2 ≤ 2 + 8 * Lg δ t := by
  unfold β
  have hs := Real.sq_sqrt (Lg_pos h0 h1 t).le
  nlinarith [sq_nonneg (1 - 2 * √(Lg δ t))]

/-- The explicit threshold constant: `β_t² ≤ t / (64 H)` once `t ≥ Tthr δ H`. -/
def Tthr (δ H : ℝ) : ℝ :=
  128 * H * (8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16 * Real.log H)

/-- Elementary rate (manuscript eq. `eq:f4-T`): `β_t² ≤ t / (64 H)` for `t ≥ Tthr δ H`. -/
lemma beta_sq_le_lin (h0 : 0 < δ) (h1 : δ < 1) {H : ℝ} (hH : 1 ≤ H) {t : ℕ}
    (ht : Tthr δ H ≤ t) : β δ t ^ 2 ≤ t / (64 * H) := by
  have hHpos : 0 < H := by linarith
  have h1' := beta_sq_le h0 h1 t
  rw [Lg_eq h0 h1] at h1'
  have htp : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < 2048 * H := by positivity
  have hlog : Real.log ((t : ℝ) + 1) ≤
      Real.log 2048 + Real.log H + ((t : ℝ) + 1) / (2048 * H) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos htp hc)
    rw [Real.log_div htp.ne' hc.ne', Real.log_mul (by norm_num) hHpos.ne'] at h
    linarith
  have e1 : ((t : ℝ) + 1) / (2048 * H) * 16 = t / (128 * H) + 1 / (128 * H) := by
    field_simp; ring
  have e2 : (t : ℝ) / (64 * H) = 2 * (t / (128 * H)) := by field_simp; ring
  have h3 : 8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16 * Real.log H ≤ t / (128 * H) := by
    rw [le_div_iff₀ (by positivity)]
    unfold Tthr at ht
    linarith
  have h4 : 1 / (128 * H) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [e2]
  linarith

lemma Tthr_nonneg (h0 : 0 < δ) (h1 : δ < 1) {H : ℝ} (hH : 1 ≤ H) : 0 ≤ Tthr δ H := by
  unfold Tthr
  have := logA_pos h0 h1
  have := Real.log_nonneg hH
  have : 0 ≤ Real.log 2048 := Real.log_nonneg (by norm_num)
  positivity

end Beta

/-! ### Ridge mean, certificate formulas -/

/-- Ridge posterior mean of one coordinate: `(n θ + S) / (n + 1)`. -/
def pmean (θ : ℝ) (n : ℕ) (s : ℝ) : ℝ := (n * θ + s) / (n + 1)

/-- The objective in `eq:f4-D`. -/
def obj (a b : ℝ) (n0 n1 : ℕ) (m0 m1 h : ℝ) : ℝ :=
  a * m0 - h * m1 + b * √(a ^ 2 / (n0 + 1) + h ^ 2 / (n1 + 1))

/-- `D_t` of `eq:f4-D`: the minimum over `h ∈ [-1, 1]`. -/
def Dval (a b : ℝ) (n0 n1 : ℕ) (m0 m1 : ℝ) : ℝ :=
  sInf (obj a b n0 n1 m0 m1 '' Set.Icc (-1) 1)

/-- `𝓡_t(A) = max {0, D_t}`. -/
def regA (a b : ℝ) (n0 n1 : ℕ) (m0 m1 : ℝ) : ℝ := max 0 (Dval a b n0 n1 m0 m1)

/-- `𝓡_t(B)` of `eq:f4-B`. -/
def regB (a b : ℝ) (n0 n1 : ℕ) (m0 m1 : ℝ) : ℝ :=
  max 0 (|m1| - a * m0 + b * √(1 / (n1 + 1) + a ^ 2 / (n0 + 1)))

lemma continuous_obj (a b : ℝ) (n0 n1 : ℕ) (m0 m1 : ℝ) : Continuous (obj a b n0 n1 m0 m1) := by
  unfold obj
  fun_prop

/-- The minimum in `eq:f4-D` is attained. -/
lemma exists_obj_eq_Dval (a b : ℝ) (n0 n1 : ℕ) (m0 m1 : ℝ) :
    ∃ h ∈ Set.Icc (-1 : ℝ) 1, obj a b n0 n1 m0 m1 h = Dval a b n0 n1 m0 m1 ∧
      ∀ h' ∈ Set.Icc (-1 : ℝ) 1, Dval a b n0 n1 m0 m1 ≤ obj a b n0 n1 m0 m1 h' := by
  obtain ⟨h, hh, hmin⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
    ⟨0, by constructor <;> norm_num⟩ (continuous_obj a b n0 n1 m0 m1).continuousOn
  have hbdd : BddBelow (obj a b n0 n1 m0 m1 '' Set.Icc (-1) 1) :=
    ⟨obj a b n0 n1 m0 m1 h, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  have hD : Dval a b n0 n1 m0 m1 = obj a b n0 n1 m0 m1 h := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨h, hh, rfl⟩
    · exact le_csInf ⟨_, ⟨h, hh, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)
  exact ⟨h, hh, hD.symm, fun h' hh' => hD ▸ hmin hh'⟩

/-- `𝓡_t(A) ≤ ε` iff some `h ∈ [-1,1]` has objective at most `ε`. -/
lemma regA_le_iff {a b : ℝ} {n0 n1 : ℕ} {m0 m1 ε : ℝ} (hε : 0 ≤ ε) :
    regA a b n0 n1 m0 m1 ≤ ε ↔ ∃ h ∈ Set.Icc (-1 : ℝ) 1, obj a b n0 n1 m0 m1 h ≤ ε := by
  obtain ⟨h, hh, hD, hmin⟩ := exists_obj_eq_Dval a b n0 n1 m0 m1
  unfold regA
  rw [max_le_iff]
  constructor
  · rintro ⟨-, h2⟩
    exact ⟨h, hh, hD ▸ h2⟩
  · rintro ⟨h', hh', h2⟩
    exact ⟨hε, (hmin h' hh').trans h2⟩

lemma regB_le_iff {a b : ℝ} {n0 n1 : ℕ} {m0 m1 ε : ℝ} (hε : 0 ≤ ε) :
    regB a b n0 n1 m0 m1 ≤ ε ↔
      |m1| - a * m0 + b * √(1 / (n1 + 1) + a ^ 2 / (n0 + 1)) ≤ ε := by
  unfold regB
  rw [max_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hε, h⟩⟩

/-- Cauchy–Schwarz in the `V_t`-norm (weak duality for `eq:f4-D`): every point `λ` of the
confidence ellipsoid satisfies `a λ₀ - h λ₁ ≤ obj h`. -/
lemma lin_le_obj {a b : ℝ} (hb : 0 ≤ b) (n0 n1 : ℕ) {m0 m1 l0 l1 : ℝ} (h : ℝ)
    (hl : ((n0 : ℝ) + 1) * (l0 - m0) ^ 2 + ((n1 : ℝ) + 1) * (l1 - m1) ^ 2 ≤ b ^ 2) :
    a * l0 - h * l1 ≤ obj a b n0 n1 m0 m1 h := by
  have hp : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hr : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  set p : ℝ := (n0 : ℝ) + 1
  set r : ℝ := (n1 : ℝ) + 1
  set d0 := l0 - m0
  set d1 := l1 - m1
  have hcs : (a * d0 - h * d1) ^ 2 ≤ (a ^ 2 / p + h ^ 2 / r) * (p * d0 ^ 2 + r * d1 ^ 2) := by
    have e : (a ^ 2 / p + h ^ 2 / r) * (p * d0 ^ 2 + r * d1 ^ 2) - (a * d0 - h * d1) ^ 2
        = (a * d1 * r + h * d0 * p) ^ 2 / (p * r) := by
      field_simp; ring
    have : 0 ≤ (a * d1 * r + h * d0 * p) ^ 2 / (p * r) := by positivity
    linarith
  have hA : 0 ≤ a ^ 2 / p + h ^ 2 / r := by positivity
  have h1 : a * d0 - h * d1 ≤ √(a ^ 2 / p + h ^ 2 / r) * b := by
    have h2 : (a * d0 - h * d1) ^ 2 ≤ (√(a ^ 2 / p + h ^ 2 / r) * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA]
      exact hcs.trans (mul_le_mul_of_nonneg_left hl hA)
    exact le_of_abs_le (abs_le_of_sq_le_sq h2 (by positivity))
  unfold obj
  have e : a * l0 - h * l1 = a * m0 - h * m1 + (a * d0 - h * d1) := by
    simp only [d0, d1]; ring
  rw [e]
  nlinarith

/-- Weak duality for `eq:f4-B`: every point of the ellipsoid has `|λ₁| - a λ₀` at most the
quantity inside `𝓡_t(B)`. -/
lemma absdiff_le_regB {a b : ℝ} (hb : 0 ≤ b) (n0 n1 : ℕ) {m0 m1 l0 l1 : ℝ}
    (hl : ((n0 : ℝ) + 1) * (l0 - m0) ^ 2 + ((n1 : ℝ) + 1) * (l1 - m1) ^ 2 ≤ b ^ 2) :
    |l1| - a * l0 ≤ |m1| - a * m0 + b * √(1 / (n1 + 1) + a ^ 2 / (n0 + 1)) := by
  have hl' : ((n0 : ℝ) + 1) * (-l0 - -m0) ^ 2 + ((n1 : ℝ) + 1) * (l1 - m1) ^ 2 ≤ b ^ 2 := by
    have : (-l0 - -m0) ^ 2 = (l0 - m0) ^ 2 := by ring
    rw [this]; exact hl
  have e : ∀ h : ℝ, h ^ 2 = 1 → obj a b n0 n1 (-m0) m1 h =
      -(a * m0) - h * m1 + b * √(1 / (n1 + 1) + a ^ 2 / (n0 + 1)) := by
    intro h hh
    unfold obj
    rw [hh, add_comm (a ^ 2 / ((n0 : ℝ) + 1))]
    ring
  rcases le_total 0 l1 with h | h
  · have := lin_le_obj (a := a) hb n0 n1 (-1) hl'
    rw [e _ (by norm_num)] at this
    rw [abs_of_nonneg h]
    have := le_abs_self m1
    linarith
  · have := lin_le_obj (a := a) hb n0 n1 1 hl'
    rw [e _ (by norm_num)] at this
    rw [abs_of_nonpos h]
    have := neg_abs_le m1
    linarith

/-! ### Acquisition scores and the two contrast rules -/

/-- The variance-reduction score `Q_t(e_i; g) = (g_i s)² / (1 + s)`, `s = 1/(n+1)`, of the
coordinate experiment `e_i` for a contrast with `i`-th entry `g`. -/
def Qc (g : ℝ) (n : ℕ) : ℝ := (g * (1 / ((n : ℝ) + 1))) ^ 2 / (1 + 1 / ((n : ℝ) + 1))

/-- The score of the scaled query `c • e_i`: `(g c s)² / (1 + c² s)`.  `Qsc g 1 n = Qc g n`. -/
def Qsc (g c : ℝ) (n : ℕ) : ℝ :=
  (g * c * (1 / ((n : ℝ) + 1))) ^ 2 / (1 + c ^ 2 * (1 / ((n : ℝ) + 1)))

lemma Qc_eq (g : ℝ) (n : ℕ) : Qc g n = g ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  unfold Qc
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

/-- The proxy `e₀` strictly dominates the terminal measurement `a e₀` in the score (`0<a<1`),
and `e₁`, `-e₁` tie; so maximising over the full dictionary `{e₁, -e₁, a e₀, e₀}` with the stated
tie rules is the coordinate comparison of `Qc`. -/
lemma proxy_dominates {a g : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg : g ≠ 0) (n : ℕ) :
    Qsc g a n < Qsc g 1 n ∧ Qsc g 1 n = Qc g n ∧ ∀ h : ℝ, Qsc h (-1) n = Qsc h 1 n := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨?_, by unfold Qsc Qc; simp, fun h => by unfold Qsc; ring_nf⟩
  unfold Qsc
  have hg2 : 0 < g ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : (g * 1 * (1 / ((n : ℝ) + 1))) ^ 2 * (1 + a ^ 2 * (1 / ((n : ℝ) + 1))) -
      (g * a * (1 / ((n : ℝ) + 1))) ^ 2 * (1 + 1 ^ 2 * (1 / ((n : ℝ) + 1))) =
      g ^ 2 * (1 - a ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    field_simp; ring
  have : 0 < g ^ 2 * (1 - a ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  linarith

/-- Singleton contrast: `h = sign m₁`, with `h = 1` at `m₁ = 0`. -/
def hsing (_b : ℝ) (_n0 _n1 : ℕ) (m1 : ℝ) : ℝ := if 0 ≤ m1 then 1 else -1

/-- Mixture contrast (`eq:mixture-clip`): the minimiser of `eq:f4-D`, with
`Z = m₁ √(n₁+1)`. -/
def hmix (a b : ℝ) (n0 n1 : ℕ) (m1 : ℝ) : ℝ :=
  if |m1 * √((n1 : ℝ) + 1)| < b then
    max (-1) (min 1 (a * (m1 * √((n1 : ℝ) + 1)) / √(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) *
      √(((n1 : ℝ) + 1) / ((n0 : ℝ) + 1))))
  else if 0 ≤ m1 then 1 else -1

lemma hsing_sq (b : ℝ) (n0 n1 : ℕ) (m1 : ℝ) : hsing b n0 n1 m1 ^ 2 = 1 := by
  unfold hsing; split_ifs <;> norm_num

lemma hsing_mem (b : ℝ) (n0 n1 : ℕ) (m1 : ℝ) : hsing b n0 n1 m1 ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold hsing; split_ifs <;> constructor <;> norm_num

lemma hmix_mem (a b : ℝ) (n0 n1 : ℕ) (m1 : ℝ) : hmix a b n0 n1 m1 ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold hmix
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · constructor <;> norm_num
  · constructor <;> norm_num

/-- Key score comparison for the mixture rule: if `Z² ≤ β²/2` and `n₀ ≤ n₁` then the greedy
rule (weakly) prefers the critical coordinate. -/
lemma mix_score_le {a b : ℝ} (hb : 0 < b) {n0 n1 : ℕ} (hn : n0 ≤ n1) {m1 : ℝ}
    (hZ : (m1 * √((n1 : ℝ) + 1)) ^ 2 ≤ b ^ 2 / 2) :
    Qc (hmix a b n0 n1 m1) n1 ≤ Qc a n0 := by
  set Z := m1 * √((n1 : ℝ) + 1) with hZdef
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have hlt : |Z| < b := by
    apply abs_lt_of_sq_lt_sq _ hb.le
    linarith
  have hD : 0 < b ^ 2 - Z ^ 2 := by linarith
  set x := a * Z / √(b ^ 2 - Z ^ 2) * √(((n1 : ℝ) + 1) / ((n0 : ℝ) + 1)) with hx
  have hh : hmix a b n0 n1 m1 = max (-1) (min 1 x) := by
    unfold hmix
    rw [ite_eq_left hlt]
  have hclip : (max (-1) (min 1 x)) ^ 2 ≤ x ^ 2 := by
    rcases le_total x (-1) with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h)]
      nlinarith
    · rcases le_total x 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h]
      · rw [min_eq_left h2, max_eq_right (by norm_num)]
        nlinarith
  have hx2 : x ^ 2 ≤ a ^ 2 * (((n1 : ℝ) + 1) / ((n0 : ℝ) + 1)) := by
    rw [hx, mul_pow, div_pow, Real.sq_sqrt hD.le, Real.sq_sqrt (by positivity), mul_pow]
    have : a ^ 2 * Z ^ 2 / (b ^ 2 - Z ^ 2) ≤ a ^ 2 := by
      rw [div_le_iff₀ hD]
      nlinarith [sq_nonneg a]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [Qc_eq, Qc_eq, hh]
  have h1 : (max (-1) (min 1 x)) ^ 2 / (((n1 : ℝ) + 1) * ((n1 : ℝ) + 2)) ≤
      a ^ 2 * (((n1 : ℝ) + 1) / ((n0 : ℝ) + 1)) / (((n1 : ℝ) + 1) * ((n1 : ℝ) + 2)) :=
    div_le_div_of_nonneg_right (hclip.trans hx2) (by positivity)
  have h2 : a ^ 2 * (((n1 : ℝ) + 1) / ((n0 : ℝ) + 1)) / (((n1 : ℝ) + 1) * ((n1 : ℝ) + 2)) =
      a ^ 2 / (((n0 : ℝ) + 1) * ((n1 : ℝ) + 2)) := by
    field_simp
  have h3 : a ^ 2 / (((n0 : ℝ) + 1) * ((n1 : ℝ) + 2)) ≤
      a ^ 2 / (((n0 : ℝ) + 1) * ((n0 : ℝ) + 2)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
    have : (n0 : ℝ) ≤ n1 := by exact_mod_cast hn
    nlinarith
  linarith

/-! ### The noise tapes and the count recursion -/

/-- The sample space: two noise tapes. -/
abbrev Ω := Fin 2 × ℕ → ℝ

/-- Partial sums `S_{i,n} = ∑_{j<n} ξ_{i,j}` (so `S_{i,0} = 0`). -/
def S (i : Fin 2) (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, ω (i, j)

/-- One step of the allocation: forced exploration when `q ∣ t+1` (`e₀` at odd multiples of
`q`, `e₁` at even multiples), otherwise the greedy choice `g` (`true` = critical coordinate
`e₀`). -/
def step (q : ℕ) (g : Bool) (t : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if q ∣ t + 1 then (if ((t + 1) / q) % 2 = 1 then (c.1 + 1, c.2) else (c.1, c.2 + 1))
  else if g then (c.1 + 1, c.2) else (c.1, c.2 + 1)

open Classical in
/-- The greedy choice at state `(t, c)` for a contrast rule `hr`: query `e₀` iff
`Q₁ ≤ Q₀` (ties prefer `e₀`). -/
def pick (a δ : ℝ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ1 : ℝ) (t : ℕ) (c : ℕ × ℕ) (ω : Ω) : Bool :=
  decide (Qc (hr (β δ t) c.1 c.2 (pmean θ1 c.2 (S 1 c.2 ω))) c.2 ≤ Qc a c.1)

/-- The coordinate counts `(n₀(t), n₁(t))` of the indefinitely continued policy with contrast
rule `hr`. -/
def cnt (a δ : ℝ) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ1 : ℝ) (ω : Ω) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => step q (pick a δ hr θ1 t (cnt a δ q hr θ1 ω t) ω) t (cnt a δ q hr θ1 ω t)

/-- Forced critical count `F₀(t) = ⌈⌊t/q⌋/2⌉`. -/
def F0 (q t : ℕ) : ℕ := (t / q + 1) / 2
/-- Forced nuisance count `F₁(t) = ⌊t/(2q)⌋`. -/
def F1 (q t : ℕ) : ℕ := t / q / 2

lemma F1_eq (q t : ℕ) : F1 q t = t / (2 * q) := by
  unfold F1
  rw [Nat.div_div_eq_div_mul, mul_comm]

section Counts
variable {a δ : ℝ} {q : ℕ} {hr : ℝ → ℕ → ℕ → ℝ → ℝ} {θ1 : ℝ} {ω : Ω}

lemma step_cases (q : ℕ) (g : Bool) (t : ℕ) (c : ℕ × ℕ) :
    (step q g t c = (c.1 + 1, c.2) ∧
      ((q ∣ t + 1 ∧ ((t + 1) / q) % 2 = 1) ∨ (¬ q ∣ t + 1 ∧ g = true))) ∨
    (step q g t c = (c.1, c.2 + 1) ∧
      ((q ∣ t + 1 ∧ ((t + 1) / q) % 2 = 0) ∨ (¬ q ∣ t + 1 ∧ g = false))) := by
  unfold step
  by_cases h1 : q ∣ t + 1
  · by_cases h2 : ((t + 1) / q) % 2 = 1
    · left; simp [h1, h2]
    · right; simp only [h1, h2, ite_true, ite_false, true_and, not_true, false_and, or_false]
      omega
  · cases g
    · right; simp [h1]
    · left; simp [h1]

lemma F_step_forced {q t : ℕ} (h : q ∣ t + 1) :
    (((t + 1) / q) % 2 = 1 → F0 q (t + 1) = F0 q t + 1 ∧ F1 q (t + 1) = F1 q t) ∧
    (((t + 1) / q) % 2 = 0 → F0 q (t + 1) = F0 q t ∧ F1 q (t + 1) = F1 q t + 1) := by
  have e : (t + 1) / q = t / q + 1 := by
    rw [Nat.succ_div, ite_eq_left h]
  unfold F0 F1
  rw [e]
  constructor <;> intro h2 <;> omega

lemma F_step_free {q t : ℕ} (h : ¬ q ∣ t + 1) :
    F0 q (t + 1) = F0 q t ∧ F1 q (t + 1) = F1 q t := by
  have e : (t + 1) / q = t / q := by
    rw [Nat.succ_div, ite_eq_right h, add_zero]
  unfold F0 F1
  rw [e]
  exact ⟨rfl, rfl⟩

lemma cnt_succ (t : ℕ) : cnt a δ q hr θ1 ω (t + 1) =
    step q (pick a δ hr θ1 t (cnt a δ q hr θ1 ω t) ω) t (cnt a δ q hr θ1 ω t) := rfl

lemma cnt_sum (t : ℕ) : (cnt a δ q hr θ1 ω t).1 + (cnt a δ q hr θ1 ω t).2 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cnt_succ]
    rcases step_cases q (pick a δ hr θ1 t (cnt a δ q hr θ1 ω t) ω) t (cnt a δ q hr θ1 ω t) with
      ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp only <;> omega

/-- The mandatory schedule: `n_i(t) ≥ F_i(t)` for every policy and every path. -/
lemma cnt_forced (hq : 0 < q) (t : ℕ) :
    F0 q t ≤ (cnt a δ q hr θ1 ω t).1 ∧ F1 q t ≤ (cnt a δ q hr θ1 ω t).2 := by
  induction t with
  | zero => simp [F0, F1, cnt, Nat.div_eq_of_lt hq]
  | succ t ih =>
    rw [cnt_succ]
    by_cases hd : q ∣ t + 1
    · have hF := F_step_forced hd
      rcases step_cases q (pick a δ hr θ1 t (cnt a δ q hr θ1 ω t) ω) t (cnt a δ q hr θ1 ω t) with
        ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · rw [h]; have := hF.1 h'.2; simp only; omega
      · exact absurd hd h'.1
      · rw [h]; have := hF.2 h'.2; simp only; omega
      · exact absurd hd h'.1
    · have hF := F_step_free hd
      rcases step_cases q (pick a δ hr θ1 t (cnt a δ q hr θ1 ω t) ω) t (cnt a δ q hr θ1 ω t) with
        ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp only <;> omega

end Counts

/-! ### `lem:f4-single-counts`: the singleton allocation -/

section Single
variable {a δ : ℝ} {q : ℕ} {θ1 : ℝ} {ω : Ω}

/-- The singleton greedy comparison is the deterministic integer comparison
`R² (n₀+1)(n₀+2) ≤ (n₁+1)(n₁+2)` (scores `Q₀ = 1/(R²(n₀+1)(n₀+2))`, `Q₁ = 1/((n₁+1)(n₁+2))`). -/
lemma pick_sing {R : ℕ} (hR : 0 < R) (ha : a = 1 / (R : ℝ)) (t : ℕ) (c : ℕ × ℕ) (ω : Ω) :
    pick a δ hsing θ1 t c ω = true ↔ R ^ 2 * ((c.1 + 1) * (c.1 + 2)) ≤ (c.2 + 1) * (c.2 + 2) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  unfold pick
  rw [decide_eq_true_iff, Qc_eq, Qc_eq, hsing_sq, ha, div_le_div_iff₀ (by positivity) (by positivity),
    one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul, mul_comm]
  constructor <;> intro h <;> exact_mod_cast h

lemma crit_aux {R x y : ℕ} (h : R ^ 2 * ((x + 1) * (x + 2)) ≤ (y + 1) * (y + 2)) :
    R * (x + 1) ≤ y + 2 := by
  by_contra hc
  push Not at hc
  have h3 : y + 3 ≤ R * (x + 1) := hc
  have h4 := Nat.mul_le_mul h3 h3
  nlinarith

lemma nuis_aux {R x y : ℕ} (h : (y + 1) * (y + 2) < R ^ 2 * ((x + 1) * (x + 2))) :
    y + 1 ≤ R * (x + 2) := by
  by_contra hc
  push Not at hc
  have h3 : R * (x + 2) ≤ y := by omega
  have h4 := Nat.mul_le_mul h3 h3
  nlinarith

/-- Integer form of the invariants `eq:f4-count-exact`. -/
lemma sing_inv {R : ℕ} (hR : 0 < R) (ha : a = 1 / (R : ℝ)) (t : ℕ) :
    R * (cnt a δ q hsing θ1 ω t).1 ≤ (cnt a δ q hsing θ1 ω t).2 + 2 + R * F0 q t ∧
    (cnt a δ q hsing θ1 ω t).2 ≤ R * ((cnt a δ q hsing θ1 ω t).1 + 2) + F1 q t := by
  induction t with
  | zero => simp [cnt]
  | succ t ih =>
    rw [cnt_succ]
    set c := cnt a δ q hsing θ1 ω t with hc
    obtain ⟨i1, i2⟩ := ih
    by_cases hd : q ∣ t + 1
    · have hF := F_step_forced hd
      rcases step_cases q (pick a δ hsing θ1 t c ω) t c with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · rw [h]; obtain ⟨e0, e1⟩ := hF.1 h'.2; rw [e0, e1]; simp only
        constructor <;> nlinarith
      · exact absurd hd h'.1
      · rw [h]; obtain ⟨e0, e1⟩ := hF.2 h'.2; rw [e0, e1]; simp only
        constructor <;> nlinarith
      · exact absurd hd h'.1
    · obtain ⟨e0, e1⟩ := F_step_free hd
      rcases step_cases q (pick a δ hsing θ1 t c ω) t c with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · exact absurd h'.1 hd
      · rw [h, e0, e1]; simp only
        have := crit_aux ((pick_sing hR ha t c ω).1 h'.2)
        constructor <;> nlinarith
      · exact absurd h'.1 hd
      · rw [h, e0, e1]; simp only
        have hp : ¬ (R ^ 2 * ((c.1 + 1) * (c.1 + 2)) ≤ (c.2 + 1) * (c.2 + 2)) := by
          rw [← pick_sing (a := a) (δ := δ) (θ1 := θ1) hR ha t c ω, h'.2]; simp
        have := nuis_aux (not_le.1 hp)
        constructor <;> nlinarith

lemma F0_cast_le {q : ℕ} (t : ℕ) : (F0 q t : ℝ) ≤ (t : ℝ) / q / 2 + 1 / 2 := by
  unfold F0
  have h1 : (((t / q + 1) / 2 : ℕ) : ℝ) ≤ ((t / q + 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
  have h2 : ((t / q : ℕ) : ℝ) ≤ (t : ℝ) / q := Nat.cast_div_le
  push_cast at h1
  linarith

lemma F1_cast_le {q : ℕ} (t : ℕ) : (F1 q t : ℝ) ≤ (t : ℝ) / q / 2 := by
  unfold F1
  have h1 : ((t / q / 2 : ℕ) : ℝ) ≤ ((t / q : ℕ) : ℝ) / 2 := Nat.cast_div_le
  have h2 : ((t / q : ℕ) : ℝ) ≤ (t : ℝ) / q := Nat.cast_div_le
  linarith

lemma F0_cast_ge {q : ℕ} (hq : 0 < q) (t : ℕ) : (t : ℝ) / q / 2 - 1 ≤ (F0 q t : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : t < q * (t / q + 1) := Nat.lt_mul_div_succ t hq
  have h1' : (t : ℝ) / q < ((t / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqr]
    have : (t : ℝ) < (q : ℝ) * (((t / q : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have h2 : t / q ≤ 2 * F0 q t := by unfold F0; omega
  have h2' : ((t / q : ℕ) : ℝ) ≤ 2 * (F0 q t : ℝ) := by exact_mod_cast h2
  linarith

/-- **Lemma `lem:f4-single-counts`** (a pathwise allocation sandwich).  For the indefinitely
continued singleton policy (any `θ`, any noise path `ω`, any `δ`), every `t ≥ 0`, `R, q ≥ 2`,
`a = 1/R`, `H = min R q`:
`n₀ ≤ (n₁+2)/R + F₀(t)`, `n₁ ≤ R(n₀+2) + F₁(t)`, `t/(2H) - 2 ≤ n₀(t) ≤ 2t/H + 2`. -/
theorem f4_single_counts {R : ℕ} (hR : 2 ≤ R) (hq : 2 ≤ q) (ha : a = 1 / (R : ℝ)) (t : ℕ) :
    ((cnt a δ q hsing θ1 ω t).1 : ℝ) ≤ (((cnt a δ q hsing θ1 ω t).2 : ℝ) + 2) / R + F0 q t ∧
    ((cnt a δ q hsing θ1 ω t).2 : ℝ) ≤ R * (((cnt a δ q hsing θ1 ω t).1 : ℝ) + 2) + F1 q t ∧
    (t : ℝ) / (2 * (min R q : ℕ)) - 2 ≤ ((cnt a δ q hsing θ1 ω t).1 : ℝ) ∧
    ((cnt a δ q hsing θ1 ω t).1 : ℝ) ≤ 2 * t / (min R q : ℕ) + 2 := by
  obtain ⟨i1, i2⟩ := sing_inv (δ := δ) (q := q) (θ1 := θ1) (ω := ω) (by omega : 0 < R) ha t
  have hsum := cnt_sum (a := a) (δ := δ) (q := q) (hr := hsing) (θ1 := θ1) (ω := ω) t
  have hf := (cnt_forced (a := a) (δ := δ) (hr := hsing) (θ1 := θ1) (ω := ω)
    (by omega : 0 < q) t).1
  set n0 := (cnt a δ q hsing θ1 ω t).1
  set n1 := (cnt a δ q hsing θ1 ω t).2
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have j1 : (R : ℝ) * n0 ≤ (n1 : ℝ) + 2 + R * F0 q t := by exact_mod_cast i1
  have j2 : (n1 : ℝ) ≤ R * ((n0 : ℝ) + 2) + F1 q t := by exact_mod_cast i2
  have hs : (n0 : ℝ) + n1 = t := by exact_mod_cast hsum
  have hf' : (F0 q t : ℝ) ≤ n0 := by exact_mod_cast hf
  have hn0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have hn1 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have k1 : (n0 : ℝ) ≤ ((n1 : ℝ) + 2) / R + F0 q t := by
    have e : ((n1 : ℝ) + 2) / R + F0 q t = ((n1 : ℝ) + 2 + R * F0 q t) / R := by
      field_simp
    rw [e, le_div_iff₀ (by linarith)]
    linarith
  have hF0 := F0_cast_le (q := q) t
  have hF1 := F1_cast_le (q := q) t
  have hF0' := F0_cast_ge (by omega : 0 < q) t
  have htq : (t : ℝ) / q ≤ t / 2 := div_le_div_of_nonneg_left ht0 (by norm_num) hqr
  have htq0 : 0 ≤ (t : ℝ) / q := by positivity
  -- lower bounds
  have lowR : (t : ℝ) / (2 * R) - 2 ≤ n0 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ (R : ℝ) - 2)]
  have lowq : (t : ℝ) / (2 * q) - 2 ≤ n0 := by
    have : (t : ℝ) / (2 * q) = t / q / 2 := by field_simp
    rw [this]; linarith
  -- upper bounds
  have upp : (n0 : ℝ) ≤ t / R + t / q / 2 + 3 / 2 := by
    have h2R : (2 : ℝ) / R ≤ 1 := by rw [div_le_one (by linarith)]; exact hRr
    have : ((n1 : ℝ) + 2) / R ≤ t / R + 2 / R := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine ⟨k1, j2, ?_, ?_⟩
  · rcases min_choice R q with h | h <;> rw [h]
    · exact lowR
    · exact lowq
  · have hHle1 : ((min R q : ℕ) : ℝ) ≤ R := by exact_mod_cast min_le_left R q
    have hHle2 : ((min R q : ℕ) : ℝ) ≤ q := by exact_mod_cast min_le_right R q
    have hH2 : (2 : ℝ) ≤ ((min R q : ℕ) : ℝ) := by exact_mod_cast le_min hR hq
    have hHpos : (0 : ℝ) < ((min R q : ℕ) : ℝ) := by linarith
    have a1 : (t : ℝ) / R ≤ t / ((min R q : ℕ) : ℝ) := div_le_div_of_nonneg_left ht0 hHpos hHle1
    have a2 : (t : ℝ) / q ≤ t / ((min R q : ℕ) : ℝ) := div_le_div_of_nonneg_left ht0 hHpos hHle2
    have a3 : 2 * (t : ℝ) / ((min R q : ℕ) : ℝ) = 2 * (t / ((min R q : ℕ) : ℝ)) := by ring
    have a4 : 0 ≤ (t : ℝ) / ((min R q : ℕ) : ℝ) := by positivity
    rw [a3]
    linarith

/-- **Lemma `lem:f4-single-counts`, last clause**: `n₀(t) = 0` for every `0 ≤ t < H`. -/
theorem f4_single_counts_zero {R : ℕ} (hR : 2 ≤ R) (ha : a = 1 / (R : ℝ)) {t : ℕ}
    (ht : t < min R q) : (cnt a δ q hsing θ1 ω t).1 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (by omega)
    have hsum := cnt_sum (a := a) (δ := δ) (q := q) (hr := hsing) (θ1 := θ1) (ω := ω) t
    rw [cnt_succ]
    set c := cnt a δ q hsing θ1 ω t with hc
    have htR : t + 1 < R := lt_of_lt_of_le ht (min_le_left _ _)
    have htq : t + 1 < q := lt_of_lt_of_le ht (min_le_right _ _)
    have hd : ¬ q ∣ t + 1 := Nat.not_dvd_of_pos_of_lt (by omega) htq
    have hc2 : c.2 = t := by omega
    rcases step_cases q (pick a δ hsing θ1 t c ω) t c with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
    · exact absurd h'.1 hd
    · exfalso
      have := (pick_sing (by omega : 0 < R) ha t c ω).1 h'.2
      rw [ih', hc2] at this
      have h1 : (t + 1) * (t + 2) ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 0 < R * R := Nat.mul_pos (by omega) (by omega)
      nlinarith
    · exact absurd h'.1 hd
    · rw [h]; exact ih'

end Single

/-! ### `lem:f4-mixture-counts`: the mixture allocation at `θ = 0` -/

section Mixture
variable {a δ : ℝ} {q : ℕ} {ω : Ω}

/-- The tape event `|S_{1,j}| / √(j+1) > β_j / √2`. -/
def bad (δ : ℝ) (j : ℕ) (ω : Ω) : Prop := β δ j / √2 < |S 1 j ω| / √((j : ℝ) + 1)

lemma not_bad_zero (δ : ℝ) (ω : Ω) : ¬ bad δ 0 ω := by
  unfold bad S
  simp only [Finset.range_zero, Finset.sum_empty, abs_zero, zero_div, not_lt]
  have := beta_pos δ 0
  positivity

/-- The tape random variable `B = ∑_{j ≥ 1} 1{|S_{1,j}|/√(j+1) > β_j/√2}`. -/
def Bm (δ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j : ℕ, Set.indicator {ω : Ω | bad δ (j + 1) ω} (1 : Ω → ℝ≥0∞) ω

lemma pmean_zero (n : ℕ) (s : ℝ) : pmean 0 n s = s / ((n : ℝ) + 1) := by
  unfold pmean; simp

lemma Zsq (n : ℕ) (s : ℝ) : (s / ((n : ℝ) + 1) * √((n : ℝ) + 1)) ^ 2 = s ^ 2 / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_pow, Real.sq_sqrt hp.le]
  field_simp

lemma absdiv_sq (n : ℕ) (s : ℝ) : (|s| / √((n : ℝ) + 1)) ^ 2 = s ^ 2 / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_pow, sq_abs, Real.sq_sqrt hp.le]

/-- A greedy nuisance step taken while `n₁ ≥ n₀` is harmful: the index `j = n₁` is bad. -/
lemma harmful_bad (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ)
    (hp : pick a δ (hmix a) 0 t (cnt a δ q (hmix a) 0 ω t) ω = false)
    (hn : (cnt a δ q (hmix a) 0 ω t).1 ≤ (cnt a δ q (hmix a) 0 ω t).2) :
    bad δ (cnt a δ q (hmix a) 0 ω t).2 ω := by
  have hsum := cnt_sum (a := a) (δ := δ) (q := q) (hr := hmix a) (θ1 := 0) (ω := ω) t
  set c := cnt a δ q (hmix a) 0 ω t with hc
  by_contra hnb
  unfold bad at hnb
  rw [not_lt] at hnb
  have hbt : β δ c.2 ≤ β δ t := beta_mono h0 h1 (by omega)
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h2 : |S 1 c.2 ω| / √((c.2 : ℝ) + 1) ≤ β δ t / √2 :=
    hnb.trans (div_le_div_of_nonneg_right hbt hs2.le)
  have h3 : (|S 1 c.2 ω| / √((c.2 : ℝ) + 1)) ^ 2 ≤ (β δ t / √2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [absdiv_sq, div_pow, Real.sq_sqrt (by norm_num)] at h3
  have h4 := mix_score_le (a := a) (beta_pos δ t) hn (m1 := pmean 0 c.2 (S 1 c.2 ω))
    (by rw [pmean_zero, Zsq]; exact h3)
  have : pick a δ (hmix a) 0 t c ω = true := by
    unfold pick
    rw [decide_eq_true_iff]
    exact h4
  rw [hp] at this
  exact absurd this (by simp)

/-- The pathwise imbalance invariant `d_t - f_t ≤ 1 + B_t`, with the harmful steps so far
recorded as a finite set of distinct bad tape indices. -/
lemma mix_inv (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) :
    ∃ F : Finset ℕ, (∀ j ∈ F, bad δ j ω ∧ j < (cnt a δ q (hmix a) 0 ω t).2) ∧
      (cnt a δ q (hmix a) 0 ω t).2 + F0 q t ≤
        (cnt a δ q (hmix a) 0 ω t).1 + F1 q t + 1 + F.card := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp [cnt, F0, F1]⟩
  | succ t ih =>
    obtain ⟨F, hF, hi⟩ := ih
    have hpk : pick a δ (hmix a) 0 t (cnt a δ q (hmix a) 0 ω t) ω = false →
        (cnt a δ q (hmix a) 0 ω t).1 ≤ (cnt a δ q (hmix a) 0 ω t).2 →
        bad δ (cnt a δ q (hmix a) 0 ω t).2 ω := harmful_bad h0 h1 t
    rw [cnt_succ]
    set c := cnt a δ q (hmix a) 0 ω t with hc
    have hFF : F0 q t ≤ F1 q t + 1 := by unfold F0 F1; omega
    by_cases hd : q ∣ t + 1
    · have hFs := F_step_forced hd
      rcases step_cases q (pick a δ (hmix a) 0 t c ω) t c with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · rw [h]; obtain ⟨e0, e1⟩ := hFs.1 h'.2
        exact ⟨F, hF, by rw [e0, e1]; simp only; omega⟩
      · exact absurd hd h'.1
      · rw [h]; obtain ⟨e0, e1⟩ := hFs.2 h'.2
        exact ⟨F, fun j hj => ⟨(hF j hj).1, by have := (hF j hj).2; simp only; omega⟩,
          by rw [e0, e1]; simp only; omega⟩
      · exact absurd hd h'.1
    · obtain ⟨e0, e1⟩ := F_step_free hd
      rcases step_cases q (pick a δ (hmix a) 0 t c ω) t c with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
      · exact absurd h'.1 hd
      · rw [h]
        exact ⟨F, hF, by rw [e0, e1]; simp only; omega⟩
      · exact absurd h'.1 hd
      · rw [h]
        by_cases hn : c.1 ≤ c.2
        · have hb := hpk h'.2 hn
          have hnot : c.2 ∉ F := fun hm => by have := (hF _ hm).2; omega
          refine ⟨insert c.2 F, fun j hj => ?_, ?_⟩
          · rcases Finset.mem_insert.1 hj with rfl | hj
            · exact ⟨hb, by simp only; omega⟩
            · exact ⟨(hF j hj).1, by have := (hF j hj).2; simp only; omega⟩
          · rw [Finset.card_insert_of_notMem hnot, e0, e1]; simp only; omega
        · exact ⟨F, fun j hj => ⟨(hF j hj).1, by have := (hF j hj).2; simp only; omega⟩,
            by rw [e0, e1]; simp only; omega⟩

lemma card_le_Bm {F : Finset ℕ} (hF : ∀ j ∈ F, bad δ j ω) : (F.card : ℝ≥0∞) ≤ Bm δ ω := by
  have h1 : (F.card : ℝ≥0∞) =
      ∑ j ∈ F, Set.indicator {ω : Ω | bad δ j ω} (1 : Ω → ℝ≥0∞) ω := by
    rw [Finset.sum_congr rfl (fun j hj => Set.indicator_of_mem (hF j hj) 1)]
    simp
  have h2 : ∑' j : ℕ, Set.indicator {ω : Ω | bad δ j ω} (1 : Ω → ℝ≥0∞) ω = Bm δ ω := by
    rw [tsum_eq_zero_add' CompleteLattice.summable,
      Set.indicator_of_notMem (by exact not_bad_zero δ ω), zero_add]
    rfl
  rw [h1, ← h2]
  exact sum_le_tsum F

/-- Natural-number form of the pathwise count bound: some `k ≤ B` has `n₁ ≤ n₀ + k + 1`. -/
lemma mix_counts_nat (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) :
    ∃ k : ℕ, (k : ℝ≥0∞) ≤ Bm δ ω ∧
      (cnt a δ q (hmix a) 0 ω t).2 ≤ (cnt a δ q (hmix a) 0 ω t).1 + k + 1 ∧
      t ≤ 2 * (cnt a δ q (hmix a) 0 ω t).1 + k + 1 := by
  obtain ⟨F, hF, hi⟩ := mix_inv (a := a) (q := q) (ω := ω) h0 h1 t
  have hsum := cnt_sum (a := a) (δ := δ) (q := q) (hr := hmix a) (θ1 := 0) (ω := ω) t
  have hFF : F1 q t ≤ F0 q t := by unfold F0 F1; omega
  exact ⟨F.card, card_le_Bm fun j hj => (hF j hj).1, by omega, by omega⟩

/-- **Lemma `lem:f4-mixture-counts`, pathwise part** (`eq:f4-mixture-counts`): for the mixture
policy at `θ = 0`, on every noise path and at every `t`,
`n₁(t) - n₀(t) ≤ B + 1` and `n₀(t) ≥ (t - B - 1)/2`
(stated in `ℝ≥0∞` as `n₁ ≤ n₀ + B + 1` and `t ≤ 2 n₀ + B + 1`). -/
theorem f4_mixture_counts_pathwise (h0 : 0 < δ) (h1 : δ < 1) (t : ℕ) :
    ((cnt a δ q (hmix a) 0 ω t).2 : ℝ≥0∞) ≤ (cnt a δ q (hmix a) 0 ω t).1 + Bm δ ω + 1 ∧
    (t : ℝ≥0∞) ≤ 2 * ((cnt a δ q (hmix a) 0 ω t).1 : ℝ≥0∞) + Bm δ ω + 1 := by
  obtain ⟨k, hk, h2, h3⟩ := mix_counts_nat (a := a) (q := q) (ω := ω) h0 h1 t
  constructor
  · calc ((cnt a δ q (hmix a) 0 ω t).2 : ℝ≥0∞)
        ≤ ((cnt a δ q (hmix a) 0 ω t).1 : ℝ≥0∞) + k + 1 := by exact_mod_cast h2
      _ ≤ _ := by gcongr
  · calc (t : ℝ≥0∞) ≤ 2 * ((cnt a δ q (hmix a) 0 ω t).1 : ℝ≥0∞) + k + 1 := by exact_mod_cast h3
      _ ≤ _ := by gcongr

end Mixture

/-! ### The probability space and Gaussian tails for the tapes -/

/-- The law of the two independent standard Gaussian noise tapes. -/
def μ : Measure Ω := Measure.infinitePi (fun _ : Fin 2 × ℕ => gaussianReal 0 1)

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

lemma measurable_S (i : Fin 2) (n : ℕ) : Measurable (S i n) := by
  unfold S
  exact Finset.measurable_sum _ fun j _ => measurable_pi_apply (i, j)

lemma indep_tape (i : Fin 2) : iIndepFun (fun (j : ℕ) (ω : Ω) => ω (i, j)) μ := by
  have h : iIndepFun (fun (p : Fin 2 × ℕ) (ω : Ω) => ω p) μ :=
    iIndepFun_infinitePi (P := fun _ : Fin 2 × ℕ => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => measurable_id)
  exact h.precomp (g := fun j : ℕ => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)

lemma subG_tape (p : Fin 2 × ℕ) : HasSubgaussianMGF (fun ω : Ω => ω p) 1 μ := by
  apply hasSubgaussianMGF_of_gaussian
  exact ⟨(measurable_pi_apply p).aemeasurable, by
    unfold μ; exact Measure.infinitePi_map_eval (fun _ : Fin 2 × ℕ => gaussianReal 0 1) p⟩

/-- One-sided Gaussian tail of a partial sum: `P(S_{i,n} ≥ x) ≤ exp (-x²/(2n))`. -/
lemma tail_up (i : Fin 2) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ S i n ω} ≤ Real.exp (-x ^ 2 / (2 * n)) := by
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (indep_tape i) (n := n)
    (c := 1) (fun j _ => subG_tape (i, j)) hx
  simpa [S] using h

lemma tail_dn (i : Fin 2) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ -S i n ω} ≤ Real.exp (-x ^ 2 / (2 * n)) := by
  have hind : iIndepFun (fun (j : ℕ) (ω : Ω) => -ω (i, j)) μ :=
    (indep_tape i).comp (fun _ x => -x) (fun _ => measurable_neg)
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (n := n)
    (c := 1) (fun j _ => (subG_tape (i, j)).neg) hx
  simpa [S, Finset.sum_neg_distrib] using h

lemma le_ofReal_of_real_le {s : Set Ω} {c : ℝ} (h : μ.real s ≤ c) : μ s ≤ ENNReal.ofReal c := by
  rw [← ofReal_measureReal (measure_ne_top μ s)]
  exact ENNReal.ofReal_le_ofReal h

/-- Two-sided Gaussian tail: `P(|S_{i,n}| ≥ x) ≤ 2 exp (-x²/(2n))`. -/
lemma tail_abs (i : Fin 2) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    μ {ω | x ≤ |S i n ω|} ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * n))) := by
  have hsub : {ω | x ≤ |S i n ω|} ⊆ {ω | x ≤ S i n ω} ∪ {ω | x ≤ -S i n ω} := by
    intro ω h
    rcases le_abs.1 (show x ≤ |S i n ω| from h) with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ {ω | x ≤ |S i n ω|} ≤ μ ({ω | x ≤ S i n ω} ∪ {ω | x ≤ -S i n ω}) := measure_mono hsub
    _ ≤ μ {ω | x ≤ S i n ω} + μ {ω | x ≤ -S i n ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * n))) + ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * n))) :=
        add_le_add (le_ofReal_of_real_le (tail_up i n hx)) (le_ofReal_of_real_le (tail_dn i n hx))
    _ = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * n))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

lemma hasSum_inv_sq_shift1 : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using h

lemma hasSum_inv_sq_shift2 : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2) (π ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
  simpa [Finset.sum_range_succ] using h

lemma pi_sq_lt : π ^ 2 < 12 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

lemma tsum_ofReal_eq {f : ℕ → ℝ} {s : ℝ} (hf : HasSum f s) (h0 : ∀ j, 0 ≤ f j) :
    ∑' j, ENNReal.ofReal (f j) = ENNReal.ofReal s := by
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hf.summable, hf.tsum_eq]

lemma exp_neg_Lg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (j : ℕ) :
    Real.exp (-Lg δ j) = 1 / Aδ δ * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hA := Aδ_gt h0 h1
  unfold Lg
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-! ### The stopping rule and the stopping time -/

/-- Root `A` is certified at time `t`: `𝓡_t(A) ≤ ε = a/2`. -/
def certA (a δ : ℝ) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) : Prop :=
  regA a (β δ t) (cnt a δ q hr θ1 ω t).1 (cnt a δ q hr θ1 ω t).2
    (pmean θ0 (cnt a δ q hr θ1 ω t).1 (S 0 (cnt a δ q hr θ1 ω t).1 ω))
    (pmean θ1 (cnt a δ q hr θ1 ω t).2 (S 1 (cnt a δ q hr θ1 ω t).2 ω)) ≤ a / 2

/-- Root `B` is certified at time `t`: `𝓡_t(B) ≤ ε = a/2`. -/
def certB (a δ : ℝ) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) : Prop :=
  regB a (β δ t) (cnt a δ q hr θ1 ω t).1 (cnt a δ q hr θ1 ω t).2
    (pmean θ0 (cnt a δ q hr θ1 ω t).1 (S 0 (cnt a δ q hr θ1 ω t).1 ω))
    (pmean θ1 (cnt a δ q hr θ1 ω t).2 (S 1 (cnt a δ q hr θ1 ω t).2 ω)) ≤ a / 2

open Classical in
/-- The stopping time: the first `t ≥ 0` at which some root action is certified (`⊤` if
never). -/
def τ (a δ : ℝ) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) : ℕ∞ :=
  if h : ∃ t, certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω then (Nat.find h : ℕ∞) else ⊤

section Tau
variable {a δ : ℝ} {q : ℕ} {hr : ℝ → ℕ → ℕ → ℝ → ℝ} {θ0 θ1 : ℝ} {ω : Ω}

lemma tau_le_of_cert {t : ℕ} (h : certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω) :
    τ a δ q hr θ0 θ1 ω ≤ t := by
  classical
  have hex : ∃ t, certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω := ⟨t, h⟩
  unfold τ
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex h

lemma not_cert_of_lt {t : ℕ} (h : (t : ℕ∞) < τ a δ q hr θ0 θ1 ω) :
    ¬ (certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω) := fun hc =>
  absurd (tau_le_of_cert hc) (not_le.2 h)

lemma lt_tau_of_forall {t : ℕ}
    (h : ∀ s ≤ t, ¬ (certA a δ q hr θ0 θ1 s ω ∨ certB a δ q hr θ0 θ1 s ω)) :
    (t : ℕ∞) < τ a δ q hr θ0 θ1 ω := by
  classical
  unfold τ
  split_ifs with hex
  · have : t < Nat.find hex := by
      by_contra hc
      exact h _ (not_lt.1 hc) (Nat.find_spec hex)
    exact_mod_cast this
  · exact ENat.natCast_lt_top t

end Tau

lemma enat_le_add_tsum (n : ℕ∞) (T : ℕ) :
    (n : ℝ≥0∞) ≤ T + ∑' t : ℕ, Set.indicator {t : ℕ | ((T + t : ℕ) : ℕ∞) < n} (1 : ℕ → ℝ≥0∞) t := by
  induction n using ENat.recTopCoe with
  | top =>
    have : ∑' t : ℕ, Set.indicator {t : ℕ | ((T + t : ℕ) : ℕ∞) < ⊤} (1 : ℕ → ℝ≥0∞) t = ⊤ := by
      have e : ∀ t : ℕ, Set.indicator {t : ℕ | ((T + t : ℕ) : ℕ∞) < ⊤} (1 : ℕ → ℝ≥0∞) t = 1 :=
        fun t => Set.indicator_of_mem (ENat.natCast_lt_top _) 1
      simp only [e]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [this]
    simp
  | coe n =>
    rw [ENat.toENNReal_coe]
    rcases le_total n T with h | h
    · calc (n : ℝ≥0∞) ≤ T := by exact_mod_cast h
        _ ≤ _ := le_self_add
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : (k : ℝ≥0∞) ≤
          ∑' t : ℕ, Set.indicator {t : ℕ | ((T + t : ℕ) : ℕ∞) < ((T + k : ℕ) : ℕ∞)}
            (1 : ℕ → ℝ≥0∞) t := by
        have e : (k : ℝ≥0∞) = ∑ t ∈ Finset.range k,
            Set.indicator {t : ℕ | ((T + t : ℕ) : ℕ∞) < ((T + k : ℕ) : ℕ∞)} (1 : ℕ → ℝ≥0∞) t := by
          rw [Finset.sum_congr rfl (fun t ht => Set.indicator_of_mem (by
            have := Finset.mem_range.1 ht
            show ((T + t : ℕ) : ℕ∞) < ((T + k : ℕ) : ℕ∞)
            exact_mod_cast Nat.add_lt_add_left this T) 1)]
          simp
        rw [e]
        exact sum_le_tsum _
      calc ((T + k : ℕ) : ℝ≥0∞) = (T : ℝ≥0∞) + k := by push_cast; rfl
        _ ≤ _ := add_le_add le_rfl hk

/-- Tail-sum bound for the mean of a stopping time: if `{T + t < τ} ⊆ U_t` with `U_t`
measurable, then `E τ ≤ T + ∑_t P(U_t)`. -/
lemma lint_tau_le (τf : Ω → ℕ∞) (T : ℕ) (U : ℕ → Set Ω) (hU : ∀ t, MeasurableSet (U t))
    (h : ∀ ω t, ((T + t : ℕ) : ℕ∞) < τf ω → ω ∈ U t) :
    ∫⁻ ω, (τf ω : ℝ≥0∞) ∂μ ≤ T + ∑' t, μ (U t) := by
  have h1 : ∀ ω, (τf ω : ℝ≥0∞) ≤ T + ∑' t : ℕ, (U t).indicator (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    refine (enat_le_add_tsum (τf ω) T).trans ?_
    refine add_le_add le_rfl (tsum_le_tsum fun t => ?_)
    refine Set.indicator_apply_le' (fun ht => ?_) (fun _ => zero_le)
    rw [Set.indicator_of_mem (h ω t ht)]
    simp
  calc ∫⁻ ω, (τf ω : ℝ≥0∞) ∂μ
      ≤ ∫⁻ ω, ((T : ℝ≥0∞) + ∑' t : ℕ, (U t).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ := lintegral_mono h1
    _ = T + ∑' t, μ (U t) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum (fun t => (measurable_one.indicator (hU t)).aemeasurable)]
        congr 2
        funext t
        exact lintegral_indicator_one (hU t)

/-! ### `prop:f4-valid`, part 1: uniform correctness -/

/-- The tape event `E`: `|S_{i,j}| ≤ √j √(2 log (A_δ (j+1)²))` for both tapes and all `j`
(for `j = 0` the condition is vacuous, matching the manuscript's `j ≥ 1`). -/
def Egood (δ : ℝ) : Set Ω :=
  {ω | ∀ i : Fin 2, ∀ j : ℕ, |S i j ω| ≤ √(j : ℝ) * √(2 * Lg δ j)}

lemma measurableSet_Egood (δ : ℝ) : MeasurableSet (Egood δ) := by
  unfold Egood
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_S i j)) measurable_const

/-- `P(Eᶜ) ≤ δ`. -/
lemma measure_Egood_compl {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    μ (Egood δ)ᶜ ≤ ENNReal.ofReal δ := by
  have hA := Aδ_gt h0 h1
  have hsub : (Egood δ)ᶜ ⊆ ⋃ i : Fin 2, ⋃ j : ℕ, {ω | √(j : ℝ) * √(2 * Lg δ j) < |S i j ω|} := by
    intro ω hω
    simp only [Egood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨i, j, h⟩ := hω
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩
  have hone : ∀ (i : Fin 2) (j : ℕ), μ {ω | √(j : ℝ) * √(2 * Lg δ j) < |S i j ω|} ≤
      ENNReal.ofReal (2 / Aδ δ * (1 / ((j : ℝ) + 1) ^ 2)) := by
    intro i j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : {ω : Ω | √((0 : ℕ) : ℝ) * √(2 * Lg δ 0) < |S i 0 ω|} = ∅ := by
        ext ω; simp [S]
      rw [this]; simp
    · have hjr : (0 : ℝ) < j := by exact_mod_cast hj
      have hL := Lg_pos h0 h1 j
      refine (measure_mono (fun ω h =>
          show √(j : ℝ) * √(2 * Lg δ j) ≤ |S i j ω| from le_of_lt h)).trans
        ((tail_abs i j (x := √(j : ℝ) * √(2 * Lg δ j)) (by positivity)).trans
          (ENNReal.ofReal_le_ofReal ?_))
      have e : -(√(j : ℝ) * √(2 * Lg δ j)) ^ 2 / (2 * j) = -Lg δ j := by
        rw [mul_pow, Real.sq_sqrt hjr.le, Real.sq_sqrt (by positivity)]
        field_simp
      rw [e, exp_neg_Lg h0 h1]
      apply le_of_eq
      ring
  have hsum : HasSum (fun j : ℕ => 2 / Aδ δ * (1 / ((j : ℝ) + 1) ^ 2)) (2 / Aδ δ * (π ^ 2 / 6)) :=
    hasSum_inv_sq_shift1.mul_left _
  calc μ (Egood δ)ᶜ
      ≤ μ (⋃ i : Fin 2, ⋃ j : ℕ, {ω | √(j : ℝ) * √(2 * Lg δ j) < |S i j ω|}) := measure_mono hsub
    _ ≤ ∑' i : Fin 2, μ (⋃ j : ℕ, {ω | √(j : ℝ) * √(2 * Lg δ j) < |S i j ω|}) :=
        measure_iUnion_le _
    _ ≤ ∑' _i : Fin 2, ENNReal.ofReal (2 / Aδ δ * (π ^ 2 / 6)) := by
        gcongr with i
        refine (measure_iUnion_le _).trans ?_
        rw [← tsum_ofReal_eq hsum (fun j => by positivity)]
        gcongr with j
        exact hone i j
    _ = ENNReal.ofReal (2 * (2 / Aδ δ * (π ^ 2 / 6))) := by
        rw [tsum_fintype, Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
          two_mul]
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        have e : 2 * (2 / Aδ δ * (π ^ 2 / 6)) = δ * (π ^ 2 / 12) := by
          unfold Aδ; field_simp; ring
        rw [e]
        nlinarith [pi_sq_lt]

/-- On `E` the truth lies in every confidence ellipsoid: `‖m_t - θ‖_{V_t} ≤ β_t`, for
arbitrary counts `n₀, n₁ ≤ t` (hence for every adaptive rule). -/
lemma conf_of_good {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {θ0 θ1 : ℝ} (hθ : θ0 ^ 2 + θ1 ^ 2 ≤ 1)
    {t n0 n1 : ℕ} (hn0 : n0 ≤ t) (hn1 : n1 ≤ t) {s0 s1 : ℝ}
    (hs0 : |s0| ≤ √(n0 : ℝ) * √(2 * Lg δ n0)) (hs1 : |s1| ≤ √(n1 : ℝ) * √(2 * Lg δ n1)) :
    ((n0 : ℝ) + 1) * (θ0 - pmean θ0 n0 s0) ^ 2 + ((n1 : ℝ) + 1) * (θ1 - pmean θ1 n1 s1) ^ 2 ≤
      β δ t ^ 2 := by
  have hL := Lg_pos h0 h1 t
  set r := √(Lg δ t) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hL
  have hr2 : r ^ 2 = Lg δ t := Real.sq_sqrt hL.le
  have key : ∀ (θ s : ℝ) (n : ℕ), n ≤ t → |s| ≤ √(n : ℝ) * √(2 * Lg δ n) →
      ((n : ℝ) + 1) * (θ - pmean θ n s) ^ 2 ≤ (1 + 2 * r) * θ ^ 2 + (1 + 1 / (2 * r)) * (2 * r ^ 2) := by
    intro θ s n hn hs
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hLn := Lg_pos h0 h1 n
    have e1 : ((n : ℝ) + 1) * (θ - pmean θ n s) ^ 2 = (θ - s) ^ 2 / ((n : ℝ) + 1) := by
      unfold pmean; field_simp; ring
    have hs2 : s ^ 2 ≤ ((n : ℝ) + 1) * (2 * r ^ 2) := by
      have h2 : s ^ 2 ≤ (√(n : ℝ) * √(2 * Lg δ n)) ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg s) hs 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)] at h2
      have h3 := Lg_mono h0 h1 hn
      rw [hr2]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have young : (θ - s) ^ 2 ≤ (1 + 2 * r) * θ ^ 2 + (1 + 1 / (2 * r)) * s ^ 2 := by
      have e : (1 + 2 * r) * θ ^ 2 + (1 + 1 / (2 * r)) * s ^ 2 - (θ - s) ^ 2 =
          (2 * r * θ + s) ^ 2 / (2 * r) := by
        field_simp; ring
      have : 0 ≤ (2 * r * θ + s) ^ 2 / (2 * r) := by positivity
      linarith
    rw [e1, div_le_iff₀ hp]
    have hc : 0 ≤ 1 + 1 / (2 * r) := by positivity
    have h5 : (1 + 2 * r) * θ ^ 2 ≤ (1 + 2 * r) * θ ^ 2 * ((n : ℝ) + 1) := by
      have : 0 ≤ (1 + 2 * r) * θ ^ 2 := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h6 : (1 + 1 / (2 * r)) * s ^ 2 ≤ (1 + 1 / (2 * r)) * (2 * r ^ 2) * ((n : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left hs2 hc
      linarith
    linarith
  have k0 := key θ0 s0 n0 hn0 hs0
  have k1 := key θ1 s1 n1 hn1 hs1
  have e : (1 + 1 / (2 * r)) * (2 * r ^ 2) = 2 * r ^ 2 + r := by field_simp
  rw [e] at k0 k1
  have hb : β δ t ^ 2 = 1 + 4 * r + 4 * r ^ 2 := by unfold β; rw [← hr]; ring
  rw [hb]
  nlinarith

/-- **Proposition `prop:f4-valid`, first claim** (uniformly correct returns), for *every*
contrast rule `hr` (in particular the mixture rule `hmix a` and the singleton rule `hsing`),
every `R, q ≥ 2` and every `θ` in the unit ball: the probability that at some time an action is
certified (hence could be returned, under any tie rule) whose true regret exceeds `ε = a/2` is
at most `δ`.  The true regrets are `max 0 (a θ₀ - |θ₁|)` for `A` and `max 0 (|θ₁| - a θ₀)`
for `B`. -/
theorem f4_valid_correct {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {R : ℕ} (hR : 2 ≤ R) (q : ℕ)
    (hr : ℝ → ℕ → ℕ → ℝ → ℝ) {θ0 θ1 : ℝ} (hθ : θ0 ^ 2 + θ1 ^ 2 ≤ 1) :
    μ {ω | ∃ t, (certA (1 / (R : ℝ)) δ q hr θ0 θ1 t ω ∧
          1 / (R : ℝ) / 2 < max 0 (1 / (R : ℝ) * θ0 - |θ1|)) ∨
        (certB (1 / (R : ℝ)) δ q hr θ0 θ1 t ω ∧
          1 / (R : ℝ) / 2 < max 0 (|θ1| - 1 / (R : ℝ) * θ0))} ≤ ENNReal.ofReal δ := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  set a : ℝ := 1 / (R : ℝ) with ha
  have ha0 : 0 < a := by positivity
  refine (measure_mono ?_).trans (measure_Egood_compl h0 h1)
  intro ω hω hE
  obtain ⟨t, ht⟩ := hω
  have hsum := cnt_sum (a := a) (δ := δ) (q := q) (hr := hr) (θ1 := θ1) (ω := ω) t
  have hconf := conf_of_good h0 h1 hθ (t := t) (n0 := (cnt a δ q hr θ1 ω t).1)
    (n1 := (cnt a δ q hr θ1 ω t).2) (by omega) (by omega) (hE 0 _) (hE 1 _)
  have hb := (beta_pos δ t).le
  rcases ht with ⟨hc, hbad⟩ | ⟨hc, hbad⟩
  · obtain ⟨h, hh, hobj⟩ := (regA_le_iff (by positivity)).1 hc
    have hl := lin_le_obj (a := a) hb _ _ h hconf
    have h3 : h * θ1 ≤ |θ1| := by
      have : |h * θ1| ≤ |θ1| := by
        rw [abs_mul]
        have : |h| ≤ 1 := abs_le.2 hh
        nlinarith [abs_nonneg θ1]
      exact (le_abs_self _).trans this
    have : max 0 (a * θ0 - |θ1|) ≤ a / 2 := max_le (by positivity) (by linarith)
    linarith
  · have hobj := (regB_le_iff (by positivity)).1 hc
    have hl := absdiff_le_regB (a := a) hb _ _ hconf
    have : max 0 (|θ1| - a * θ0) ≤ a / 2 := max_le (by positivity) (by linarith)
    linarith

/-! ### `prop:f4-valid`, part 2: finite mean stopping time, uniformly over `Θ` -/

lemma pmean_sub (θ : ℝ) (n : ℕ) (s : ℝ) : pmean θ n s - θ = (s - θ) / ((n : ℝ) + 1) := by
  unfold pmean
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

/-- If both tapes are close to their means and both coordinates have at least `k` samples,
with `k` large, then a root action optimal at `θ` is certified. -/
lemma cert_of_close {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {θ0 θ1 : ℝ}
    (hθ : θ0 ^ 2 + θ1 ^ 2 ≤ 1) {n0 n1 k : ℕ} (hk0 : k ≤ n0) (hk1 : k ≤ n1) {s0 s1 : ℝ}
    (hs0 : |s0| ≤ ((n0 : ℝ) + 1) * (a / 24)) (hs1 : |s1| ≤ ((n1 : ℝ) + 1) * (a / 24))
    (hk : 1 / ((k : ℝ) + 1) ≤ a / 24) (hbk : b ^ 2 * (2 / ((k : ℝ) + 1)) ≤ (a / 4) ^ 2) :
    regA a b n0 n1 (pmean θ0 n0 s0) (pmean θ1 n1 s1) ≤ a / 2 ∨
      regB a b n0 n1 (pmean θ0 n0 s0) (pmean θ1 n1 s1) ≤ a / 2 := by
  have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 1 ≤ a / 24 * ((k : ℝ) + 1) := (div_le_iff₀ hkp).1 hk
  have hclose : ∀ (θ s : ℝ) (n : ℕ), k ≤ n → |θ| ≤ 1 → |s| ≤ ((n : ℝ) + 1) * (a / 24) →
      |pmean θ n s - θ| ≤ a / 12 := by
    intro θ s n hn hθ1 hs
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
    rw [pmean_sub, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have := abs_sub s θ
    nlinarith
  have ht0 : |θ0| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg θ1], by nlinarith [sq_nonneg θ1]⟩
  have ht1 : |θ1| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg θ0], by nlinarith [sq_nonneg θ0]⟩
  have c0 := abs_le.1 (hclose θ0 s0 n0 hk0 ht0 hs0)
  have c1 := abs_le.1 (hclose θ1 s1 n1 hk1 ht1 hs1)
  set m0 := pmean θ0 n0 s0
  set m1 := pmean θ1 n1 s1
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have hk0r : (k : ℝ) + 1 ≤ (n0 : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk0
  have hk1r : (k : ℝ) + 1 ≤ (n1 : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk1
  have hunc : ∀ h : ℝ, h ^ 2 ≤ 1 →
      b * √(a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1)) ≤ a / 4 := by
    intro h hh
    have hX : 0 ≤ a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1) := by positivity
    have h1 : a ^ 2 / ((n0 : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      div_le_div₀ zero_le_one (by nlinarith) hkp hk0r
    have h2 : h ^ 2 / ((n1 : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      div_le_div₀ zero_le_one hh hkp hk1r
    have h3 : a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1) ≤ 2 / ((k : ℝ) + 1) := by
      have : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
      linarith
    have h4 : (b * √(a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1))) ^ 2 ≤ (a / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hX]
      exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg b)).trans hbk
    exact le_of_abs_le (abs_le_of_sq_le_sq h4 (by positivity))
  have ham : a * m0 ≤ a * θ0 + a / 12 := by nlinarith
  have ham' : a * θ0 - a / 12 ≤ a * m0 := by nlinarith
  rcases le_total (a * θ0) |θ1| with hA | hB
  · left
    rw [regA_le_iff (by positivity)]
    rcases le_total 0 θ1 with hs | hs
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      have := hunc 1 (by norm_num)
      rw [abs_of_nonneg hs] at hA
      unfold obj
      linarith
    · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
      have := hunc (-1) (by norm_num)
      rw [abs_of_nonpos hs] at hA
      unfold obj
      linarith
  · right
    rw [regB_le_iff (by positivity)]
    have h1 := hunc 1 (by norm_num)
    rw [one_pow, add_comm] at h1
    have h2 : |m1| ≤ |θ1| + a / 12 := by
      have := abs_sub_abs_le_abs_sub m1 θ1
      have := abs_le.2 c1
      linarith
    linarith

lemma measurableSet_absS_gt (i : Fin 2) (n : ℕ) (c : ℝ) : MeasurableSet {ω : Ω | c < |S i n ω|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_S i n))

lemma hasSum_geom_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => c * r ^ (n + k)) (c * r ^ k / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (c * r ^ k)
  have e : (fun n : ℕ => c * r ^ k * r ^ n) = fun n : ℕ => c * r ^ (n + k) := by
    funext n; rw [pow_add]; ring
  rw [e] at h
  exact h

/-- **Proposition `prop:f4-valid`, second claim**: for fixed `R, q ≥ 2` and `δ`, the stopping
time has finite expectation, bounded uniformly over the parameter ball `Θ` (and, in fact,
uniformly over all contrast rules, by forced exploration alone). -/
theorem f4_valid_finite_mean {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {R q : ℕ} (hR : 2 ≤ R)
    (hq : 2 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ), θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hr θ0 θ1 ω : ℝ≥0∞) ∂μ ≤ C := by
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set a : ℝ := 1 / (R : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  set d : ℝ := (a / 24) ^ 2 / 2 with hd
  have hd0 : 0 < d := by positivity
  set r : ℝ := Real.exp (-d) with hrdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hrdef, Real.exp_lt_one_iff]; linarith
  set ρ : ℝ := Real.exp (-d / (2 * q)) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    rw [hρdef, Real.exp_lt_one_iff]
    have : 0 < d / (2 * q) := by positivity
    rw [neg_div]; linarith
  set T : ℕ := ⌈max (Tthr δ ((q : ℝ) * (R : ℝ) ^ 2)) (48 * (q : ℝ) * R)⌉₊ with hT
  have hTle : max (Tthr δ ((q : ℝ) * (R : ℝ) ^ 2)) (48 * (q : ℝ) * R) ≤ (T : ℝ) := Nat.le_ceil _
  set cst : ℝ := 4 * Real.exp d / (1 - r) with hcst
  have hcst0 : 0 ≤ cst := by
    have : 0 < 1 - r := by linarith
    positivity
  refine ⟨T + ENNReal.ofReal (cst / (1 - ρ)), by simp, fun hr θ0 θ1 hθ => ?_⟩
  -- the measurable majorants of `{T + t < τ}`
  let U : ℕ → Set Ω := fun t => ⋃ i : Fin 2, ⋃ n : ℕ,
    {ω : Ω | (((n + F1 q (T + t) : ℕ) : ℝ) + 1) * (a / 24) < |S i (n + F1 q (T + t)) ω|}
  have hU : ∀ t, MeasurableSet (U t) := fun t =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => measurableSet_absS_gt _ _ _
  have hsub : ∀ ω t, ((T + t : ℕ) : ℕ∞) < τ a δ q hr θ0 θ1 ω → ω ∈ U t := by
    intro ω t hlt
    by_contra hnot
    have hall : ∀ (i : Fin 2) (n : ℕ), F1 q (T + t) ≤ n →
        |S i n ω| ≤ ((n : ℝ) + 1) * (a / 24) := by
      intro i n hn
      by_contra hc
      apply hnot
      refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨n - F1 q (T + t), ?_⟩⟩
      have e : n - F1 q (T + t) + F1 q (T + t) = n := Nat.sub_add_cancel hn
      show (((n - F1 q (T + t) + F1 q (T + t) : ℕ) : ℝ) + 1) * (a / 24) <
        |S i (n - F1 q (T + t) + F1 q (T + t)) ω|
      rw [e]
      exact not_le.1 hc
    have hf := cnt_forced (a := a) (δ := δ) (hr := hr) (θ1 := θ1) (ω := ω)
      (by omega : 0 < q) (T + t)
    have hFF : F1 q (T + t) ≤ F0 q (T + t) := by unfold F0 F1; omega
    set k := F1 q (T + t) with hk
    set t' := T + t with ht'
    -- k + 1 ≥ t' / (2q)
    have hk1 : (t' : ℝ) / (2 * q) ≤ (k : ℝ) + 1 := by
      have h := Nat.lt_mul_div_succ t' (by omega : 0 < 2 * q)
      rw [← F1_eq] at h
      have h' : (t' : ℝ) < (2 * (q : ℝ)) * ((k : ℝ) + 1) := by exact_mod_cast h
      rw [div_le_iff₀ (by positivity)]
      linarith
    have ht'T : (T : ℝ) ≤ t' := by exact_mod_cast Nat.le_add_right T t
    have hc1 : 1 / ((k : ℝ) + 1) ≤ a / 24 := by
      have h48 : 48 * (q : ℝ) * R ≤ t' := (le_max_right _ _).trans (hTle.trans ht'T)
      have : 24 * (R : ℝ) ≤ (t' : ℝ) / (2 * q) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [ha, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hc2 : β δ t' ^ 2 * (2 / ((k : ℝ) + 1)) ≤ (a / 4) ^ 2 := by
      have hH : (1 : ℝ) ≤ (q : ℝ) * (R : ℝ) ^ 2 := by nlinarith
      have hb := beta_sq_le_lin h0 h1 hH (t := t') ((le_max_left _ _).trans (hTle.trans ht'T))
      have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have e : (t' : ℝ) / (64 * ((q : ℝ) * (R : ℝ) ^ 2)) =
          (t' : ℝ) / (2 * q) * (a / 4) ^ 2 / 2 := by
        rw [ha]; field_simp; ring
      rw [e] at hb
      have h3 : β δ t' ^ 2 ≤ ((k : ℝ) + 1) * (a / 4) ^ 2 / 2 := by
        refine hb.trans ?_
        have : 0 ≤ (a / 4) ^ 2 := by positivity
        nlinarith
      rw [mul_div_assoc', div_le_iff₀ hkp]
      linarith
    have hcert := cert_of_close ha0 ha1 hθ (le_trans hFF hf.1) hf.2
      (hall 0 _ (le_trans hFF hf.1)) (hall 1 _ hf.2) hc1 hc2
    exact not_cert_of_lt hlt hcert
  refine (lint_tau_le _ T U hU hsub).trans ?_
  refine add_le_add le_rfl ?_
  -- bound each `μ (U t)`
  have hone : ∀ (i : Fin 2) (m : ℕ),
      μ {ω : Ω | ((m : ℝ) + 1) * (a / 24) < |S i m ω|} ≤ ENNReal.ofReal (2 * r ^ m) := by
    intro i m
    refine (measure_mono (fun ω h =>
      show ((m : ℝ) + 1) * (a / 24) ≤ |S i m ω| from le_of_lt h)).trans
      ((tail_abs i m (x := ((m : ℝ) + 1) * (a / 24)) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_))
    have hexp : r ^ m = Real.exp ((m : ℝ) * -d) := by rw [hrdef, ← Real.exp_nat_mul]
    rw [hexp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      rw [neg_div, mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity), hd]
      nlinarith [sq_nonneg (a / 24), mul_pos hmr hmr]
  have hUt : ∀ t, μ (U t) ≤ ENNReal.ofReal (cst * ρ ^ t) := by
    intro t
    set k := F1 q (T + t) with hk
    have hgeo := hasSum_geom_shift hr0.le hr1 2 k
    have h1 : μ (U t) ≤ ∑' _i : Fin 2, ENNReal.ofReal (2 * r ^ k / (1 - r)) := by
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_)
      refine (measure_iUnion_le _).trans ?_
      rw [← tsum_ofReal_eq hgeo (fun n => by positivity)]
      exact tsum_le_tsum fun n => hone i (n + k)
    refine h1.trans ?_
    rw [tsum_fintype, Fin.sum_univ_two,
      ← ENNReal.ofReal_add (by have : 0 < 1 - r := by linarith
                               positivity)
        (by have : 0 < 1 - r := by linarith
            positivity)]
    apply ENNReal.ofReal_le_ofReal
    -- r ^ k ≤ e^d ρ^t
    have hkge : (t : ℝ) / (2 * q) ≤ (k : ℝ) + 1 := by
      have h := Nat.lt_mul_div_succ (T + t) (by omega : 0 < 2 * q)
      rw [← F1_eq] at h
      have h' : ((T + t : ℕ) : ℝ) < (2 * (q : ℝ)) * ((k : ℝ) + 1) := by exact_mod_cast h
      rw [div_le_iff₀ (by positivity)]
      push_cast at h'
      have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      linarith
    have hrk : r ^ k ≤ Real.exp d * ρ ^ t := by
      have e1 : r ^ k = Real.exp ((k : ℝ) * -d) := by rw [hrdef, ← Real.exp_nat_mul]
      have e2 : ρ ^ t = Real.exp ((t : ℝ) * (-d / (2 * q))) := by
        rw [hρdef, ← Real.exp_nat_mul]
      rw [e1, e2, ← Real.exp_add, Real.exp_le_exp]
      have e3 : (t : ℝ) * (-d / (2 * q)) = -(d * ((t : ℝ) / (2 * q))) := by ring
      rw [e3]
      nlinarith
    have h1r : 0 < 1 - r := by linarith
    have e : 2 * r ^ k / (1 - r) + 2 * r ^ k / (1 - r) = 4 / (1 - r) * r ^ k := by ring
    have e' : cst * ρ ^ t = 4 / (1 - r) * (Real.exp d * ρ ^ t) := by rw [hcst]; ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hrk (by positivity)
  have hsumρ : HasSum (fun t : ℕ => cst * ρ ^ t) (cst / (1 - ρ)) := by
    have h := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left cst
    rwa [← div_eq_mul_inv] at h
  rw [← tsum_ofReal_eq hsumρ (fun t => by positivity)]
  exact tsum_le_tsum hUt

/-! ### `lem:f4-mixture-counts`: `E B < 2 / A_δ` -/

lemma measurableSet_bad (δ : ℝ) (j : ℕ) : MeasurableSet {ω : Ω | bad δ j ω} :=
  measurableSet_lt measurable_const
    ((continuous_abs.measurable.comp (measurable_S 1 j)).div_const _)

lemma measurable_Bm (δ : ℝ) : Measurable (Bm δ) := by
  unfold Bm
  exact Measurable.tsum fun j => measurable_one.indicator (measurableSet_bad δ (j + 1))

lemma measure_bad_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (j : ℕ) :
    μ {ω : Ω | bad δ (j + 1) ω} ≤ ENNReal.ofReal (2 / Aδ δ * (1 / ((j : ℝ) + 2) ^ 2)) := by
  have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hsq : (0 : ℝ) < √(((j + 1 : ℕ) : ℝ) + 1) := by positivity
  have hb := beta_pos δ (j + 1)
  refine (measure_mono (fun ω h =>
    show β δ (j + 1) / √2 * √(((j + 1 : ℕ) : ℝ) + 1) ≤ |S 1 (j + 1) ω| from
      le_of_lt ((lt_div_iff₀ hsq).1 h))).trans
    ((tail_abs 1 (j + 1) (x := β δ (j + 1) / √2 * √(((j + 1 : ℕ) : ℝ) + 1))
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  have hle : -(β δ (j + 1) / √2 * √(((j + 1 : ℕ) : ℝ) + 1)) ^ 2 / (2 * ((j + 1 : ℕ) : ℝ)) ≤
      -Lg δ (j + 1) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    have := four_Lg_le_beta_sq h0 h1 (j + 1)
    have hL := Lg_pos h0 h1 (j + 1)
    nlinarith
  have e : 2 / Aδ δ * (1 / ((j : ℝ) + 2) ^ 2) = 2 * Real.exp (-Lg δ (j + 1)) := by
    rw [exp_neg_Lg h0 h1]
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (by norm_num)

/-- **Lemma `lem:f4-mixture-counts`, expectation part**: `E B < 2 / A_δ`. -/
theorem f4_mixture_B_mean {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∫⁻ ω, Bm δ ω ∂μ < ENNReal.ofReal (2 / Aδ δ) := by
  have hA := Aδ_gt h0 h1
  have hsum : HasSum (fun j : ℕ => 2 / Aδ δ * (1 / ((j : ℝ) + 2) ^ 2))
      (2 / Aδ δ * (π ^ 2 / 6 - 1)) := hasSum_inv_sq_shift2.mul_left _
  have h : ∫⁻ ω, Bm δ ω ∂μ ≤ ENNReal.ofReal (2 / Aδ δ * (π ^ 2 / 6 - 1)) := by
    unfold Bm
    rw [lintegral_tsum (fun j =>
      (measurable_one.indicator (measurableSet_bad δ (j + 1))).aemeasurable),
      ← tsum_ofReal_eq hsum (fun j => by positivity)]
    refine tsum_le_tsum fun j => ?_
    rw [lintegral_indicator_one (measurableSet_bad δ (j + 1))]
    exact measure_bad_le h0 h1 j
  refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  have : 0 < 2 / Aδ δ := by positivity
  nlinarith [pi_sq_lt]

/-! ### `prop:f4-mixture-mean`: uniform constant expected mixture cost at `θ = 0` -/

/-- `eq:f4-uniform-mixture` with `h = 0`: `A` is certified once `m₀ ≤ 1/4` and
`β_t / √(n₀+1) ≤ 1/4`. -/
lemma certA_of_small {a b : ℝ} (ha0 : 0 < a) {n0 n1 : ℕ} {m0 m1 : ℝ}
    (hbn : b ^ 2 ≤ ((n0 : ℝ) + 1) / 16) (hm : m0 ≤ 1 / 4) : regA a b n0 n1 m0 m1 ≤ a / 2 := by
  rw [regA_le_iff (by positivity)]
  refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hp : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hs : √(a ^ 2 / ((n0 : ℝ) + 1) + 0 ^ 2 / ((n1 : ℝ) + 1)) = a / √((n0 : ℝ) + 1) := by
    rw [zero_pow two_ne_zero, zero_div, add_zero, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha0.le]
  have h1 : b / √((n0 : ℝ) + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hp)]
    have : b ^ 2 ≤ (1 / 4 * √((n0 : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]; linarith
    exact le_of_abs_le (abs_le_of_sq_le_sq this (by positivity))
  unfold obj
  rw [hs]
  have e : b * (a / √((n0 : ℝ) + 1)) = a * (b / √((n0 : ℝ) + 1)) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha0.le, mul_le_mul_of_nonneg_left hm ha0.le]

/-- The tape-zero random variable `K` (an upper bound for the manuscript's
`1 + max {n ≥ 1 : S_{0,n} > (n+1)/4}`, namely `1 +` the sum of the exceptional indices). -/
def Km (ω : Ω) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, Set.indicator {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω} (fun _ => (n : ℝ≥0∞)) ω

lemma measurableSet_Kbad (n : ℕ) : MeasurableSet {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω} :=
  measurableSet_lt measurable_const (measurable_S 0 n)

lemma Km_ge {n : ℕ} {ω : Ω} (h : ((n : ℝ) + 1) / 4 < S 0 n ω) : (n : ℝ≥0∞) + 1 ≤ Km ω := by
  unfold Km
  rw [add_comm]
  refine add_le_add le_rfl ?_
  have h2 := sum_le_tsum (f := fun n : ℕ =>
    Set.indicator {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω} (fun _ => (n : ℝ≥0∞)) ω) {n}
  simp only [Finset.sum_singleton] at h2
  rwa [Set.indicator_of_mem (s := {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω}) h] at h2

lemma measurable_Km : Measurable Km := by
  unfold Km
  have h : ∀ n : ℕ, Measurable (fun ω : Ω =>
      Set.indicator {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω} (fun _ => (n : ℝ≥0∞)) ω) :=
    fun n => measurable_const.indicator (measurableSet_Kbad n)
  exact measurable_const.add (Measurable.tsum h)

/-- `P(S_{0,n} > (n+1)/4) ≤ exp (-n/32)`. -/
lemma measure_Kbad_le (n : ℕ) :
    μ {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 32)) := by
  refine (measure_mono (fun ω h => show ((n : ℝ) + 1) / 4 ≤ S 0 n ω from le_of_lt h)).trans
    ((le_ofReal_of_real_le (tail_up 0 n (x := ((n : ℝ) + 1) / 4) (by positivity))).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [neg_div, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith

/-- `r_K = e^{-1/32}`. -/
def rK : ℝ := Real.exp (-1 / 32)

lemma rK_pos : 0 < rK := Real.exp_pos _
lemma rK_lt_one : rK < 1 := by unfold rK; rw [Real.exp_lt_one_iff]; norm_num

lemma lint_Km_le : ∫⁻ ω, Km ω ∂μ ≤ 1 + ENNReal.ofReal (rK / (1 - rK) ^ 2) := by
  have hsum : HasSum (fun n : ℕ => (n : ℝ) * rK ^ n) (rK / (1 - rK) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by
      rw [Real.norm_of_nonneg rK_pos.le]; exact rK_lt_one)
  unfold Km
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun n => (measurable_const.indicator (measurableSet_Kbad n)).aemeasurable),
    ← tsum_ofReal_eq hsum (fun n => by have := rK_pos; positivity)]
  refine add_le_add le_rfl (tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const (measurableSet_Kbad n),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  have hm : μ {ω : Ω | ((n : ℝ) + 1) / 4 < S 0 n ω} ≤ ENNReal.ofReal (rK ^ n) := by
    refine (measure_Kbad_le n).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold rK
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  gcongr

lemma enat_le_of_forall {n : ℕ∞} {G : ℝ≥0∞}
    (h : ∀ t : ℕ, (t : ℕ∞) < n → (t : ℝ≥0∞) + 1 ≤ G) : (n : ℝ≥0∞) ≤ G := by
  induction n using ENat.recTopCoe with
  | top =>
    by_contra hG
    have hG' : G ≠ ⊤ := fun e => hG (by rw [e]; exact le_top)
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hG'
    have h2 := h m (ENat.natCast_lt_top m)
    exact absurd (lt_of_lt_of_le hm (le_self_add.trans h2)) (lt_irrefl _)
  | coe n =>
    rw [ENat.toENNReal_coe]
    cases n with
    | zero => simp
    | succ m =>
      have h2 := h m (by exact_mod_cast Nat.lt_succ_self m)
      push_cast
      exact h2

/-- `T_δ`: an integer with `β_t ≤ √t / 8` for all `t ≥ T_δ`. -/
def Tmix (δ : ℝ) : ℕ := ⌈Tthr δ 1⌉₊

/-- Pathwise bound on the mixture stopping time at `θ = 0`:
`τ_mix ≤ T_δ + 3 + 2 B + 2 K` (on every noise path). -/
lemma mix_tau_pathwise {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {a : ℝ} (ha0 : 0 < a) (q : ℕ)
    (ω : Ω) :
    (τ a δ q (hmix a) 0 0 ω : ℝ≥0∞) ≤ ((Tmix δ : ℝ≥0∞) + 3) + (2 * Bm δ ω + 2 * Km ω) := by
  apply enat_le_of_forall
  intro t hlt
  have hnc := not_cert_of_lt hlt
  obtain ⟨k, hk, -, h3⟩ := mix_counts_nat (a := a) (q := q) (ω := ω) h0 h1 t
  set c := cnt a δ q (hmix a) 0 ω t with hc
  by_cases hT : Tmix δ ≤ t ∧ 2 * k + 2 ≤ t
  · have hbad : ((c.1 : ℝ) + 1) / 4 < S 0 c.1 ω := by
      by_contra hcon
      rw [not_lt] at hcon
      apply hnc
      left
      unfold certA
      rw [← hc]
      apply certA_of_small ha0
      · have hTt : Tthr δ 1 ≤ (t : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hT.1)
        have hb := beta_sq_le_lin h0 h1 le_rfl hTt
        have h4 : t ≤ 4 * c.1 := by omega
        have h4' : (t : ℝ) ≤ 4 * (c.1 : ℝ) := by exact_mod_cast h4
        linarith
      · rw [pmean_zero, div_le_iff₀ (by positivity)]
        linarith
    have hK := Km_ge hbad
    calc (t : ℝ≥0∞) + 1 ≤ 2 * ((c.1 : ℝ≥0∞) + 1) + k := by
          exact_mod_cast (by omega : t + 1 ≤ 2 * (c.1 + 1) + k)
      _ ≤ 2 * Km ω + Bm δ ω := by gcongr
      _ ≤ 2 * Km ω + 2 * Bm δ ω := by
          gcongr
          nth_rw 1 [← one_mul (Bm δ ω)]
          gcongr
          norm_num
      _ = 2 * Bm δ ω + 2 * Km ω := add_comm _ _
      _ ≤ _ := le_add_self
  · calc (t : ℝ≥0∞) + 1 ≤ ((Tmix δ : ℝ≥0∞) + 3) + 2 * k := by
          exact_mod_cast (by omega : t + 1 ≤ Tmix δ + 3 + 2 * k)
      _ ≤ ((Tmix δ : ℝ≥0∞) + 3) + 2 * Bm δ ω := by gcongr
      _ ≤ _ := by gcongr; exact le_self_add

/-- The constant `C_δ` of `prop:f4-mixture-mean`. It depends on `δ` only. -/
def Cmix (δ : ℝ) : ℝ≥0∞ :=
  ((Tmix δ : ℝ≥0∞) + 3) +
    (2 * ENNReal.ofReal (2 / Aδ δ) + 2 * (1 + ENNReal.ofReal (rK / (1 - rK) ^ 2)))

lemma Cmix_lt_top (δ : ℝ) : Cmix δ < ⊤ := by
  unfold Cmix
  refine ENNReal.add_lt_top.2 ⟨by simp, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
  · exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  · exact ENNReal.mul_lt_top (by simp) (by simp)

/-- **Proposition `prop:f4-mixture-mean`** (uniform constant expected mixture cost at zero):
the finite constant `Cmix δ`, independent of `R, q ≥ 2`, bounds `E₀ τ_mix`. -/
theorem f4_mixture_mean {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {R : ℕ} (hR : 2 ≤ R) (q : ℕ) :
    ∫⁻ ω, (τ (1 / (R : ℝ)) δ q (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ≤ Cmix δ := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have ha0 : (0 : ℝ) < 1 / (R : ℝ) := by positivity
  refine (lintegral_mono (fun ω => mix_tau_pathwise h0 h1 ha0 q ω)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_left ((measurable_Bm δ).const_mul 2),
    lintegral_const_mul _ (measurable_Bm δ), lintegral_const_mul _ measurable_Km]
  unfold Cmix
  gcongr
  · exact (f4_mixture_B_mean h0 h1).le
  · exact lint_Km_le

/-! ### Singleton policy: deterministic counts and the upper bound `O(H log(eH))` -/

/-- The singleton counts do not depend on the noise path (nor on `θ`, `δ`). -/
lemma sing_cnt_const {a δ : ℝ} {q R : ℕ} (hR : 0 < R) (ha : a = 1 / (R : ℝ)) (θ1 θ1' : ℝ)
    (ω ω' : Ω) (t : ℕ) : cnt a δ q hsing θ1 ω t = cnt a δ q hsing θ1' ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cnt_succ, cnt_succ, ih]
    congr 1
    rw [Bool.eq_iff_iff, pick_sing hR ha, pick_sing hR ha]

/-- The singleton constant `C'_δ`. -/
def Csing (δ : ℝ) : ℝ := 128 * (8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16) + 200

lemma log_eH {H : ℝ} (hH : 0 < H) : Real.log (Real.exp 1 * H) = 1 + Real.log H := by
  rw [Real.log_mul (Real.exp_pos 1).ne' hH.ne', Real.log_exp]

/-- **Singleton upper bound** of `thm:unbounded-mixture-separation`:
`E₀ τ_sing ≤ C'_δ H log(eH)`, `H = min R q`. -/
theorem f4_sing_upper {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {R q : ℕ} (hR : 2 ≤ R) (hq : 2 ≤ q) :
    ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (Csing δ * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  set a : ℝ := 1 / (R : ℝ) with ha
  have ha0 : 0 < a := by positivity
  set H : ℝ := ((min R q : ℕ) : ℝ) with hH
  have hH2 : (2 : ℝ) ≤ H := by rw [hH]; exact_mod_cast le_min hR hq
  have hHpos : 0 < H := by linarith
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  set T : ℕ := ⌈max (Tthr δ H) (4 * H)⌉₊ with hT
  have hTle : max (Tthr δ H) (4 * H) ≤ (T : ℝ) := Nat.le_ceil _
  set ρ : ℝ := Real.exp (-1 / (64 * H)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff]
    have : 0 < 1 / (64 * H) := by positivity
    rw [neg_div]; linarith
  let ω₀ : Ω := fun _ => 0
  let nS : ℕ → ℕ := fun t => (cnt a δ q hsing 0 ω₀ t).1
  have hnS : ∀ ω t, (cnt a δ q hsing 0 ω t).1 = nS t := fun ω t => by
    show _ = (cnt a δ q hsing 0 ω₀ t).1
    rw [sing_cnt_const (by omega : 0 < R) ha 0 0 ω ω₀ t]
  let U : ℕ → Set Ω := fun s => {ω : Ω | ((nS (T + s) : ℝ) + 1) / 4 < S 0 (nS (T + s)) ω}
  have hU : ∀ s, MeasurableSet (U s) := fun s => measurableSet_Kbad _
  -- count lower bound: n₀ + 1 ≥ t / (4H) for t ≥ 4H
  have hcount : ∀ t : ℕ, (t : ℝ) / (2 * H) - 2 ≤ (nS t : ℝ) := by
    intro t
    have := (f4_single_counts (a := a) (δ := δ) (q := q) (θ1 := 0) (ω := ω₀) hR hq ha t).2.2.1
    exact this
  have hsub : ∀ ω s, ((T + s : ℕ) : ℕ∞) < τ a δ q hsing 0 0 ω → ω ∈ U s := by
    intro ω s hlt
    have hnc := not_cert_of_lt hlt
    by_contra hcon
    have hcon' : S 0 (nS (T + s)) ω ≤ ((nS (T + s) : ℝ) + 1) / 4 := not_lt.1 hcon
    apply hnc
    left
    unfold certA
    rw [hnS ω (T + s)]
    have htT : (T : ℝ) ≤ ((T + s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T s
    apply certA_of_small ha0
    · have hb := beta_sq_le_lin h0 h1 (by linarith : (1 : ℝ) ≤ H)
        ((le_max_left _ _).trans (hTle.trans htT))
      have h4H : 4 * H ≤ ((T + s : ℕ) : ℝ) := (le_max_right _ _).trans (hTle.trans htT)
      have hc := hcount (T + s)
      have e1 : ((T + s : ℕ) : ℝ) / (64 * H) = ((T + s : ℕ) : ℝ) / (2 * H) / 32 := by
        field_simp; ring
      have h5 : (2 : ℝ) ≤ ((T + s : ℕ) : ℝ) / (2 * H) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [e1] at hb
      linarith
    · rw [pmean_zero, div_le_iff₀ (by positivity)]
      linarith
  refine (lint_tau_le _ T U hU hsub).trans ?_
  have hUs : ∀ s, μ (U s) ≤ ENNReal.ofReal (3 * ρ ^ s) := by
    intro s
    refine (measure_Kbad_le _).trans (ENNReal.ofReal_le_ofReal ?_)
    have e2 : ρ ^ s = Real.exp ((s : ℝ) * (-1 / (64 * H))) := by rw [hρ, ← Real.exp_nat_mul]
    have h3 : Real.exp (1 / 16) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num)).trans Real.exp_one_lt_three.le
    have hc := hcount (T + s)
    have hle : -(nS (T + s) : ℝ) / 32 ≤ 1 / 16 + (s : ℝ) * (-1 / (64 * H)) := by
      have e3 : (s : ℝ) * (-1 / (64 * H)) = -((s : ℝ) / (2 * H) / 32) := by
        field_simp
        ring
      have e4 : ((T + s : ℕ) : ℝ) / (2 * H) = (T : ℝ) / (2 * H) + (s : ℝ) / (2 * H) := by
        push_cast; ring
      have h5 : 0 ≤ (T : ℝ) / (2 * H) := by positivity
      rw [e3]
      rw [e4] at hc
      linarith
    calc Real.exp (-(nS (T + s) : ℝ) / 32)
        ≤ Real.exp (1 / 16 + (s : ℝ) * (-1 / (64 * H))) := Real.exp_le_exp.2 hle
      _ = Real.exp (1 / 16) * ρ ^ s := by rw [Real.exp_add, e2]
      _ ≤ 3 * ρ ^ s := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsumρ : HasSum (fun s : ℕ => 3 * ρ ^ s) (3 / (1 - ρ)) := by
    have h := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left 3
    rwa [← div_eq_mul_inv] at h
  have h1ρ : 0 < 1 - ρ := by linarith
  have hgeo : 3 / (1 - ρ) ≤ 3 * (1 + 64 * H) := by
    have hx : 0 < 1 / (64 * H) := by positivity
    have h6 : 1 / (64 * H) + 1 ≤ Real.exp (1 / (64 * H)) := Real.add_one_le_exp _
    have h7 : ρ * Real.exp (1 / (64 * H)) = 1 := by
      rw [hρ, ← Real.exp_add]
      have : -1 / (64 * H) + 1 / (64 * H) = 0 := by ring
      rw [this, Real.exp_zero]
    have h8 : ρ * (1 / (64 * H) + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h6 hρ0.le
      rwa [h7] at this
    have h9 : 1 ≤ (1 - ρ) * (1 + 64 * H) := by
      have e : ρ * (1 / (64 * H) + 1) * (64 * H) = ρ * (1 + 64 * H) := by field_simp
      have : ρ * (1 + 64 * H) ≤ 64 * H := by
        rw [← e]
        nlinarith
      nlinarith
    rw [div_le_iff₀ h1ρ]
    nlinarith
  calc (T : ℝ≥0∞) + ∑' s, μ (U s)
      ≤ ENNReal.ofReal (T : ℝ) + ENNReal.ofReal (3 / (1 - ρ)) := by
        rw [ENNReal.ofReal_natCast, ← tsum_ofReal_eq hsumρ (fun s => by positivity)]
        exact add_le_add le_rfl (tsum_le_tsum hUs)
    _ = ENNReal.ofReal ((T : ℝ) + 3 / (1 - ρ)) :=
        (ENNReal.ofReal_add (Nat.cast_nonneg T) (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [log_eH hHpos]
        have hTup : (T : ℝ) ≤ max (Tthr δ H) (4 * H) + 1 := (Nat.ceil_lt_add_one (by
          exact le_max_of_le_right (by positivity))).le
        have hlA := logA_pos h0 h1
        have hl2048 : 0 ≤ Real.log 2048 := Real.log_nonneg (by norm_num)
        have hmax : max (Tthr δ H) (4 * H) ≤
            (128 * (8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16) + 4) *
              (H * (1 + Real.log H)) := by
          refine max_le ?_ ?_
          · unfold Tthr
            have h10 : 8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16 * Real.log H ≤
                (8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16) * (1 + Real.log H) := by
              nlinarith
            have h11 : 128 * H * (8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16 * Real.log H) ≤
                128 * H * ((8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16) * (1 + Real.log H)) :=
              mul_le_mul_of_nonneg_left h10 (by positivity)
            have h12 : 0 ≤ 4 * (H * (1 + Real.log H)) := by positivity
            linarith
          · have h13 : 0 ≤ 128 * (8 * Real.log (Aδ δ) + 16 * Real.log 2048 + 16) *
                (H * (1 + Real.log H)) := by positivity
            nlinarith
        have hHl : H ≤ H * (1 + Real.log H) := by nlinarith
        unfold Csing
        nlinarith

/-! ### Singleton lower bound: no certificate before `⌊H log H⌋` on the good event -/

lemma good_sq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {n : ℕ} {s : ℝ}
    (hs : |s| ≤ √(n : ℝ) * √(2 * Lg δ n)) : s ^ 2 ≤ (n : ℝ) * (2 * Lg δ n) := by
  have hL := Lg_pos h0 h1 n
  have h2 : s ^ 2 ≤ (√(n : ℝ) * √(2 * Lg δ n)) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)] at h2

/-- On `E` (at `θ = 0`): `(n+1) m² = S²/(n+1) ≤ 2 log (A (n+1)²)`. -/
lemma good_m {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {n : ℕ} {s : ℝ}
    (hs : |s| ≤ √(n : ℝ) * √(2 * Lg δ n)) :
    ((n : ℝ) + 1) * (pmean 0 n s) ^ 2 ≤ 2 * Lg δ n := by
  have hL := Lg_pos h0 h1 n
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 := good_sq h0 h1 hs
  have e : ((n : ℝ) + 1) * (pmean 0 n s) ^ 2 = s ^ 2 / ((n : ℝ) + 1) := by
    rw [pmean_zero]; field_simp
  rw [e, div_le_iff₀ hp]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- On `E` (at `θ = 0`): `|m₀| ≤ M_δ = √(2 log A_δ + 4)`. -/
lemma good_m_abs {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {n : ℕ} {s : ℝ}
    (hs : |s| ≤ √(n : ℝ) * √(2 * Lg δ n)) :
    |pmean 0 n s| ≤ √(2 * Real.log (Aδ δ) + 4) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA := logA_pos h0 h1
  have h2 := good_m h0 h1 hs
  rw [Lg_eq h0 h1] at h2
  have hlog : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos hp
    linarith
  apply Real.abs_le_sqrt
  have h3 : (pmean 0 n s) ^ 2 ≤ ((n : ℝ) + 1) * (pmean 0 n s) ^ 2 := by
    nlinarith [sq_nonneg (pmean 0 n s), Nat.cast_nonneg (α := ℝ) n]
  have h4 : ((n : ℝ) + 1) * (pmean 0 n s) ^ 2 ≤
      ((n : ℝ) + 1) * (2 * Real.log (Aδ δ) + 4) := by
    have e : ((n : ℝ) + 1) * (pmean 0 n s) ^ 2 = s ^ 2 / ((n : ℝ) + 1) := by
      rw [pmean_zero]; field_simp
    have h5 := good_sq h0 h1 hs
    rw [Lg_eq h0 h1] at h5
    rw [e, div_le_iff₀ hp]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hA.le]
  by_contra hc
  rw [not_le] at hc
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- `B` cannot certify while `R β_t / √(n₁+1) - |m₀|` is large. -/
lemma not_certB_of {a b : ℝ} (ha0 : 0 < a) (hb : 1 ≤ b) {n0 n1 t : ℕ} (hn1 : n1 ≤ t)
    {m0 m1 M : ℝ} (hm0 : |m0| ≤ M) (hH : a * (M + 1 / 2) < 1 / √((t : ℝ) + 1)) :
    ¬ regB a b n0 n1 m0 m1 ≤ a / 2 := by
  rw [regB_le_iff (by positivity)]
  intro h
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have hpt : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hle : (n1 : ℝ) + 1 ≤ (t : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn1
  have h1 : 1 / √((t : ℝ) + 1) ≤ √(1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1)) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    have : 1 / ((t : ℝ) + 1) ≤ 1 / ((n1 : ℝ) + 1) := one_div_le_one_div_of_le hp1 hle
    have : 0 ≤ a ^ 2 / ((n0 : ℝ) + 1) := by positivity
    linarith
  have h2 : √(1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1)) ≤
      b * √(1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1)) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hb
  have h3 : a * m0 ≤ a * M := mul_le_mul_of_nonneg_left ((le_abs_self m0).trans hm0) ha0.le
  have := abs_nonneg m1
  nlinarith

/-- `A` cannot certify while the ellipsoid point `(m₀ + √((β² - Z₁²)/(n₀+1)), 0)`
(`eq:f4-A-adversary`) has first coordinate above `1/2`. -/
lemma not_certA_of {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) {n0 n1 : ℕ} {m0 m1 : ℝ}
    (hZ : ((n1 : ℝ) + 1) * m1 ^ 2 ≤ b ^ 2)
    (hl : 1 / 2 < m0 + √((b ^ 2 - ((n1 : ℝ) + 1) * m1 ^ 2) / ((n0 : ℝ) + 1))) :
    ¬ regA a b n0 n1 m0 m1 ≤ a / 2 := by
  rw [regA_le_iff (by positivity)]
  rintro ⟨h, -, hobj⟩
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  set l0 := m0 + √((b ^ 2 - ((n1 : ℝ) + 1) * m1 ^ 2) / ((n0 : ℝ) + 1)) with hl0
  have hell : ((n0 : ℝ) + 1) * (l0 - m0) ^ 2 + ((n1 : ℝ) + 1) * (0 - m1) ^ 2 ≤ b ^ 2 := by
    have e : l0 - m0 = √((b ^ 2 - ((n1 : ℝ) + 1) * m1 ^ 2) / ((n0 : ℝ) + 1)) := by
      rw [hl0]; ring
    rw [e, Real.sq_sqrt (div_nonneg (by linarith) hp0.le)]
    have : ((n0 : ℝ) + 1) * ((b ^ 2 - ((n1 : ℝ) + 1) * m1 ^ 2) / ((n0 : ℝ) + 1)) =
        b ^ 2 - ((n1 : ℝ) + 1) * m1 ^ 2 := by field_simp
    rw [this]
    nlinarith
  have := lin_le_obj (a := a) hb n0 n1 h hell
  nlinarith

lemma l0_lower {b W V Zsq m0 : ℝ} {n0 : ℕ} (hW0 : 0 ≤ W) (hW : W ≤ b ^ 2 - Zsq) (hV0 : 0 ≤ V)
    (hV : m0 ^ 2 ≤ V / ((n0 : ℝ) + 1)) :
    (√W - √V) / √((n0 : ℝ) + 1) ≤ m0 + √((b ^ 2 - Zsq) / ((n0 : ℝ) + 1)) := by
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have h1 : √W / √((n0 : ℝ) + 1) ≤ √((b ^ 2 - Zsq) / ((n0 : ℝ) + 1)) := by
    rw [← Real.sqrt_div hW0]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hW hp0.le)
  have h2 : |m0| ≤ √V / √((n0 : ℝ) + 1) := by
    rw [← Real.sqrt_div hV0]
    exact Real.abs_le_sqrt hV
  have h3 := neg_abs_le m0
  rw [sub_div]
  linarith

/-- The large-`H` condition for `A` (`f_δ(H) > 1/2`), in terms of `L = log H`. -/
lemma cA_of_large {A L : ℝ} (hA : 1 ≤ A)
    (hL : 2 + 4 * Real.log A + 8 * Real.log 32 ≤ L) :
    √(2 * L + 3) / 2 + √(2 * Real.log A + 4 * Real.log (2 * L + 3)) < 2 * √L := by
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hl32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hL2 : 2 ≤ L := by linarith
  have h1 : √(2 * L + 3) ≤ 2 * √L := by
    have : (2 : ℝ) * √L = √(4 * L) := by
      rw [show (4 : ℝ) * L = 2 ^ 2 * L by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log (2 * L + 3) ≤ (2 * L + 3) / 32 + Real.log 32 - 1 := by
    have hpos : (0 : ℝ) < (2 * L + 3) / 32 := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith
  have hlog0 : 0 ≤ Real.log (2 * L + 3) := Real.log_nonneg (by linarith)
  have h2 : √(2 * Real.log A + 4 * Real.log (2 * L + 3)) < √L :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

/-- The large-`H` condition for `B`. -/
lemma cB_of_large {M H : ℝ} (hM : 0 ≤ M) (hH : 9 * (M + 1 / 2) ^ 4 + 1 ≤ H) :
    (M + 1 / 2) * √(H * Real.log H + 1) < H := by
  have hH1 : 1 ≤ H := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M + 1 / 2) 4]
  have hH0 : 0 < H := by linarith
  set s := √H with hs
  have hs2 : s ^ 2 = H := Real.sq_sqrt hH0.le
  have hs1 : 1 ≤ s := by
    rw [hs]; exact Real.one_le_sqrt.2 hH1
  have hlog : Real.log H ≤ 2 * s := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    rw [hs, Real.log_sqrt hH0.le] at h
    rw [hs]
    linarith
  have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH1
  have hX0 : 0 ≤ H * Real.log H + 1 := by positivity
  have hX : H * Real.log H + 1 ≤ 3 * (H * s) := by nlinarith
  have hsM : 3 * (M + 1 / 2) ^ 2 < s := by
    rw [hs, Real.lt_sqrt (by positivity)]
    nlinarith
  have hsq : ((M + 1 / 2) * √(H * Real.log H + 1)) ^ 2 < H ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hX0]
    have hM2 : 0 ≤ (M + 1 / 2) ^ 2 := by positivity
    have h5 : (M + 1 / 2) ^ 2 * (H * Real.log H + 1) ≤ (M + 1 / 2) ^ 2 * (3 * (H * s)) :=
      mul_le_mul_of_nonneg_left hX hM2
    have h6 : 3 * (M + 1 / 2) ^ 2 * (H * s) < s * (H * s) :=
      mul_lt_mul_of_pos_right hsM (by positivity)
    nlinarith
  exact lt_of_abs_lt (abs_lt_of_sq_lt_sq hsq hH0.le)

/-- `H_δ`: the threshold on `H = min R q` for the singleton lower bound; depends on `δ` only. -/
def Hthr (δ : ℝ) : ℕ :=
  ⌈max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
    (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1)⌉₊ + 3

lemma one_lt_logA {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 1 < Real.log (Aδ δ) := by
  have hA := Aδ_gt h0 h1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- On the good event, the singleton policy at `θ = 0` certifies neither root at any time
`t ≤ ⌊H log H⌋`, provided `H = min R q ≥ H_δ`. -/
lemma sing_not_cert {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {R q : ℕ} (hR : 2 ≤ R) (hq : 2 ≤ q)
    (hH : Hthr δ ≤ min R q) {ω : Ω} (hω : ω ∈ Egood δ) {t : ℕ}
    (ht : t ≤ ⌊((min R q : ℕ) : ℝ) * Real.log ((min R q : ℕ) : ℝ)⌋₊) :
    ¬ (certA (1 / (R : ℝ)) δ q hsing 0 0 t ω ∨ certB (1 / (R : ℝ)) δ q hsing 0 0 t ω) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  set a : ℝ := 1 / (R : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have hA := Aδ_gt h0 h1
  have hlA := one_lt_logA h0 h1
  set H : ℝ := ((min R q : ℕ) : ℝ) with hHdef
  have hHR : H ≤ R := by rw [hHdef]; exact_mod_cast min_le_left R q
  -- consequences of `H ≥ H_δ`
  have hHthr : (Hthr δ : ℝ) ≤ H := by rw [hHdef]; exact_mod_cast hH
  have hceil : max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1) + 3 ≤ H := by
    refine le_trans ?_ hHthr
    unfold Hthr
    push_cast
    linarith [Nat.le_ceil (max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1))]
  have hH3 : 3 ≤ H := by
    have : 0 ≤ max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1) :=
      le_max_of_le_left (Real.exp_pos _).le
    linarith
  have hH0 : 0 < H := by linarith
  set L := Real.log H with hL
  have hL0 : 2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hH0]
    linarith [le_max_left (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1)]
  have hl32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hLpos : 0 < L := by linarith
  have hcA := cA_of_large (by linarith : (1 : ℝ) ≤ Aδ δ) hL0
  have hH9 : 9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1 ≤ H :=
    le_trans (le_max_right (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32)) _)
      (by linarith)
  have hcB := cB_of_large (M := √(2 * Real.log (Aδ δ) + 4)) (H := H) (Real.sqrt_nonneg _) hH9
  -- the state at time `t`
  have hsum := cnt_sum (a := a) (δ := δ) (q := q) (hr := hsing) (θ1 := 0) (ω := ω) t
  have hcounts := f4_single_counts (a := a) (δ := δ) (q := q) (θ1 := 0) (ω := ω) hR hq ha t
  have hzero := fun h => f4_single_counts_zero (a := a) (δ := δ) (q := q) (θ1 := 0) (ω := ω)
    (t := t) hR ha h
  set c := cnt a δ q hsing 0 ω t with hc
  have hs0 := hω 0 c.1
  have hs1 := hω 1 c.2
  have htr : (t : ℝ) ≤ H * L := (Nat.cast_le.2 ht).trans (Nat.floor_le (by positivity))
  have hb1 := beta_ge_one δ t
  have hb4 := four_Lg_le_beta_sq h0 h1 t
  have hLt := Lg_pos h0 h1 t
  have hZ1 := good_m h0 h1 hs1
  have hZ1t : ((c.2 : ℝ) + 1) * (pmean 0 c.2 (S 1 c.2 ω)) ^ 2 ≤ 2 * Lg δ t :=
    hZ1.trans (by linarith [Lg_mono h0 h1 (show c.2 ≤ t by omega)])
  rintro (hcA' | hcB')
  · -- root A
    revert hcA'
    unfold certA
    rw [← hc]
    apply not_certA_of ha0 (by linarith) (by linarith)
    have hW : 2 * Lg δ t ≤
        β δ t ^ 2 - ((c.2 : ℝ) + 1) * (pmean 0 c.2 (S 1 c.2 ω)) ^ 2 := by linarith
    by_cases htH : t < min R q
    · have hn0 : c.1 = 0 := hzero htH
      have hm0 : pmean 0 c.1 (S 0 c.1 ω) = 0 := by rw [hn0]; simp [pmean, S]
      rw [hm0, hn0]
      simp only [Nat.cast_zero, zero_add, div_one]
      rw [Real.lt_sqrt (by norm_num)]
      have : Real.log (Aδ δ) ≤ Lg δ t := by
        rw [Lg_eq h0 h1]
        have : 0 ≤ Real.log ((t : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
        linarith
      linarith
    · have htH' : H ≤ (t : ℝ) := by rw [hHdef]; exact_mod_cast not_lt.1 htH
      have hp0 : (0 : ℝ) < (c.1 : ℝ) + 1 := by positivity
      have hV : (pmean 0 c.1 (S 0 c.1 ω)) ^ 2 ≤ 2 * Lg δ c.1 / ((c.1 : ℝ) + 1) := by
        rw [le_div_iff₀ hp0]
        have := good_m h0 h1 hs0
        linarith
      have hlow := l0_lower (b := β δ t) (n0 := c.1) (by positivity) hW
        (by have := Lg_pos h0 h1 c.1; positivity) hV
      refine lt_of_lt_of_le ?_ hlow
      -- n₀ + 1 ≤ U = 2 L + 3
      have hn0U : (c.1 : ℝ) + 1 ≤ 2 * L + 3 := by
        have h4 := hcounts.2.2.2
        have : 2 * (t : ℝ) / H ≤ 2 * L := by
          rw [div_le_iff₀ hH0]; nlinarith
        linarith
      have hsqU : √((c.1 : ℝ) + 1) ≤ √(2 * L + 3) := Real.sqrt_le_sqrt hn0U
      have hsW : 2 * √L ≤ √(2 * Lg δ t) := by
        have h5 : (2 : ℝ) * √L = √(4 * L) := by
          rw [show (4 : ℝ) * L = 2 ^ 2 * L by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [h5]
        apply Real.sqrt_le_sqrt
        rw [Lg_eq h0 h1]
        have : L ≤ Real.log ((t : ℝ) + 1) := Real.log_le_log hH0 (by linarith)
        linarith
      have hsV : √(2 * Lg δ c.1) ≤ √(2 * Real.log (Aδ δ) + 4 * Real.log (2 * L + 3)) := by
        apply Real.sqrt_le_sqrt
        rw [Lg_eq h0 h1]
        have : Real.log ((c.1 : ℝ) + 1) ≤ Real.log (2 * L + 3) := Real.log_le_log hp0 hn0U
        linarith
      rw [lt_div_iff₀ (Real.sqrt_pos.2 hp0)]
      linarith
  · -- root B
    revert hcB'
    unfold certB
    rw [← hc]
    apply not_certB_of ha0 hb1 (show c.2 ≤ t by omega) (good_m_abs h0 h1 hs0)
    set M := √(2 * Real.log (Aδ δ) + 4) with hM
    have hsq : √((t : ℝ) + 1) ≤ √(H * Real.log H + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsqpos : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have key : (M + 1 / 2) * √((t : ℝ) + 1) < R :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq (by linarith)) (lt_of_lt_of_le hcB hHR)
    rw [lt_div_iff₀ hsqpos]
    calc a * (M + 1 / 2) * √((t : ℝ) + 1) = (M + 1 / 2) * √((t : ℝ) + 1) / R := by
          rw [ha]; ring
      _ < 1 := (div_lt_one hRr).2 key

lemma measure_Egood_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ (Egood δ) := by
  have h := prob_compl_eq_one_sub (μ := μ) (measurableSet_Egood δ).compl
  rw [compl_compl] at h
  rw [h, ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (measure_Egood_compl h0 h1) 1

/-- **Singleton lower bound** of `thm:unbounded-mixture-separation`: whenever
`H = min R q ≥ H_δ`, `P₀(τ_sing > ⌊H log H⌋) ≥ 1 - δ` and
`E₀ τ_sing ≥ ((1-δ)/4) H log(eH)`. -/
theorem f4_sing_lower {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {R q : ℕ} (hR : 2 ≤ R) (hq : 2 ≤ q)
    (hH : Hthr δ ≤ min R q) :
    ENNReal.ofReal (1 - δ) ≤
        μ {ω | ((⌊((min R q : ℕ) : ℝ) * Real.log ((min R q : ℕ) : ℝ)⌋₊ : ℕ) : ℕ∞) <
          τ (1 / (R : ℝ)) δ q hsing 0 0 ω} ∧
      ENNReal.ofReal ((1 - δ) / 4 *
          ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ≤
        ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ := by
  set N : ℕ := ⌊((min R q : ℕ) : ℝ) * Real.log ((min R q : ℕ) : ℝ)⌋₊ with hN
  have hsub : Egood δ ⊆ {ω | ((N : ℕ) : ℕ∞) < τ (1 / (R : ℝ)) δ q hsing 0 0 ω} :=
    fun ω hω => lt_tau_of_forall fun s hs => sing_not_cert h0 h1 hR hq hH hω hs
  have hP := (measure_Egood_ge h0 h1).trans (measure_mono hsub)
  refine ⟨hP, ?_⟩
  -- the mean
  have hpt : ∀ ω, (Egood δ).indicator (fun _ => (N : ℝ≥0∞)) ω ≤
      (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) := by
    intro ω
    refine Set.indicator_apply_le' (fun hω => ?_) (fun _ => zero_le)
    have hlt : ((N : ℕ) : ℕ∞) < τ (1 / (R : ℝ)) δ q hsing 0 0 ω := hsub hω
    have := hlt.le
    rw [← ENat.toENNReal_le, ENat.toENNReal_coe] at this
    exact this
  have hint : (N : ℝ≥0∞) * μ (Egood δ) ≤
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ := by
    rw [← lintegral_indicator_const (measurableSet_Egood δ)]
    exact lintegral_mono hpt
  refine le_trans ?_ hint
  -- numeric part
  set H : ℝ := ((min R q : ℕ) : ℝ) with hHdef
  have hHthr : (Hthr δ : ℝ) ≤ H := by rw [hHdef]; exact_mod_cast hH
  have hlA := one_lt_logA h0 h1
  have hl32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hceil : max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1) + 3 ≤ H := by
    refine le_trans ?_ hHthr
    unfold Hthr
    push_cast
    linarith [Nat.le_ceil (max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1))]
  have hH3 : 3 ≤ H := by
    have : 0 ≤ max (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
      (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1) :=
      le_max_of_le_left (Real.exp_pos _).le
    linarith
  have hH0 : 0 < H := by linarith
  have hL2 : 2 ≤ Real.log H := by
    have : 2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32 ≤ Real.log H := by
      rw [Real.le_log_iff_exp_le hH0]
      linarith [le_max_left (Real.exp (2 + 4 * Real.log (Aδ δ) + 8 * Real.log 32))
        (9 * (√(2 * Real.log (Aδ δ) + 4) + 1 / 2) ^ 4 + 1)]
    linarith
  have hNr : H * Real.log H - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (H * Real.log H)
    rw [← hN] at this
    linarith
  calc ENNReal.ofReal ((1 - δ) / 4 * (H * Real.log (Real.exp 1 * H)))
      ≤ ENNReal.ofReal ((N : ℝ) * (1 - δ)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [log_eH hH0]
        have h1δ : 0 < 1 - δ := by linarith
        have : H * (1 + Real.log H) / 4 ≤ (N : ℝ) := by nlinarith
        nlinarith
    _ = (N : ℝ≥0∞) * ENNReal.ofReal (1 - δ) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ (N : ℝ≥0∞) * μ (Egood δ) := by
        gcongr
        exact measure_Egood_ge h0 h1

/-! ### `thm:unbounded-mixture-separation` -/

lemma Csing_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < Csing δ := by
  unfold Csing
  have := logA_pos h0 h1
  have : 0 ≤ Real.log 2048 := Real.log_nonneg (by norm_num)
  positivity

/-- **Theorem `thm:unbounded-mixture-separation`** (bounded-feature mixture versus singleton
acquisition under identical stopping; the appendix result behind `prop:main-mixture-separation`).
Fix `0 < δ < 1`.

1. Both policies (`hmix a` and `hsing`, `a = 1/R`) are uniformly `δ`-correct on the unit ball,
   for all `R, q ≥ 2`.
2. Both have finite mean stopping time, bounded uniformly over the ball, for fixed `R, q`.
3. At `θ = 0` there are constants `C_δ < ∞`, `C'_δ > 0`, `c_δ > 0` and an integer `H_δ`,
   depending only on `δ`, such that for all `R, q ≥ 2` and `H = min R q`:
   `E₀ τ_mix ≤ C_δ`, `E₀ τ_sing ≤ C'_δ H log(eH)`, and if `H ≥ H_δ` then
   `P₀(τ_sing > ⌊H log H⌋) ≥ 1 - δ` and `E₀ τ_sing ≥ c_δ H log(eH)`. -/
theorem unbounded_mixture_separation {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (∀ R q : ℕ, 2 ≤ R → 2 ≤ q → ∀ θ0 θ1 : ℝ, θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
      ∀ hr ∈ ({hmix (1 / (R : ℝ)), hsing} : Set (ℝ → ℕ → ℕ → ℝ → ℝ)),
        μ {ω | ∃ t, (certA (1 / (R : ℝ)) δ q hr θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < max 0 (1 / (R : ℝ) * θ0 - |θ1|)) ∨
            (certB (1 / (R : ℝ)) δ q hr θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < max 0 (|θ1| - 1 / (R : ℝ) * θ0))} ≤ ENNReal.ofReal δ) ∧
    (∀ R q : ℕ, 2 ≤ R → 2 ≤ q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ0 θ1 : ℝ, θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ q (hmix (1 / (R : ℝ))) θ0 θ1 ω : ℝ≥0∞) ∂μ ≤ C ∧
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing θ0 θ1 ω : ℝ≥0∞) ∂μ ≤ C) ∧
    ∃ (Cδ : ℝ≥0∞) (C' c : ℝ) (Hδ : ℕ), Cδ < ⊤ ∧ 0 < C' ∧ 0 < c ∧
      ∀ R q : ℕ, 2 ≤ R → 2 ≤ q →
        ∫⁻ ω, (τ (1 / (R : ℝ)) δ q (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ≤ Cδ ∧
        ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal (C' * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ∧
        (Hδ ≤ min R q →
          ENNReal.ofReal (1 - δ) ≤
            μ {ω | ((⌊((min R q : ℕ) : ℝ) * Real.log ((min R q : ℕ) : ℝ)⌋₊ : ℕ) : ℕ∞) <
              τ (1 / (R : ℝ)) δ q hsing 0 0 ω} ∧
          ENNReal.ofReal (c * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ≤
            ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ) := by
  refine ⟨fun R q hR _ θ0 θ1 hθ hr _ => f4_valid_correct h0 h1 hR q hr hθ, ?_, ?_⟩
  · intro R q hR hq
    obtain ⟨C, hC, h⟩ := f4_valid_finite_mean h0 h1 hR hq
    exact ⟨C, hC, fun θ0 θ1 hθ => ⟨h _ θ0 θ1 hθ, h _ θ0 θ1 hθ⟩⟩
  · refine ⟨Cmix δ, Csing δ, (1 - δ) / 4, Hthr δ, Cmix_lt_top δ, Csing_pos h0 h1,
      by linarith, fun R q hR hq => ⟨f4_mixture_mean h0 h1 hR q, f4_sing_upper h0 h1 hR hq,
        fun hH => f4_sing_lower h0 h1 hR hq hH⟩⟩

/-! ### The corollary after `thm:unbounded-mixture-separation`
("A safeguard obstruction and its exact asymptotic boundary") -/

/-- Neither root certifies at time zero (at `θ = 0`), so `τ ≥ 1` deterministically, for every
contrast rule. -/
lemma one_le_tau {δ a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ)
    (ω : Ω) : (1 : ℝ≥0∞) ≤ (τ a δ q hr 0 0 ω : ℝ≥0∞) := by
  have hb := beta_ge_one δ 0
  have h00 : ∀ i : Fin 2, pmean 0 0 (S i 0 ω) = 0 := fun i => by simp [pmean, S]
  have hlt : ((0 : ℕ) : ℕ∞) < τ a δ q hr 0 0 ω := by
    apply lt_tau_of_forall
    intro s hs
    obtain rfl : s = 0 := Nat.le_zero.1 hs
    rintro (hA | hB)
    · revert hA
      unfold certA
      show ¬ regA a (β δ 0) 0 0 (pmean 0 0 (S 0 0 ω)) (pmean 0 0 (S 1 0 ω)) ≤ a / 2
      rw [h00 0, h00 1]
      apply not_certA_of ha0 (by linarith)
      · have := sq_nonneg (β δ 0)
        simpa using this
      · have e : (β δ 0 ^ 2 - (((0 : ℕ) : ℝ) + 1) * (0 : ℝ) ^ 2) / (((0 : ℕ) : ℝ) + 1) =
            β δ 0 ^ 2 := by simp
        rw [e, Real.sqrt_sq (by linarith)]
        linarith
    · revert hB
      unfold certB
      show ¬ regB a (β δ 0) 0 0 (pmean 0 0 (S 0 0 ω)) (pmean 0 0 (S 1 0 ω)) ≤ a / 2
      rw [h00 0, h00 1]
      apply not_certB_of ha0 hb (le_refl 0) (M := 0) (by simp)
      have e : (1 : ℝ) / √(((0 : ℕ) : ℝ) + 1) = 1 := by simp
      rw [e]
      linarith
  have h1 : (1 : ℕ∞) ≤ τ a δ q hr 0 0 ω := by
    have := Order.add_one_le_of_lt hlt
    simpa using this
  have := ENat.toENNReal_le.2 h1
  simpa using this

lemma one_le_lint_tau {δ a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (q : ℕ)
    (hr : ℝ → ℕ → ℕ → ℝ → ℝ) : (1 : ℝ≥0∞) ≤ ∫⁻ ω, (τ a δ q hr 0 0 ω : ℝ≥0∞) ∂μ := by
  calc (1 : ℝ≥0∞) = ∫⁻ _ω : Ω, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ _ := lintegral_mono fun ω => one_le_tau ha0 ha1 q hr ω

lemma inv_nat_le_one {R : ℕ} (hR : 2 ≤ R) : (0 : ℝ) < 1 / (R : ℝ) ∧ 1 / (R : ℝ) ≤ 1 := by
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

/-- **Corollary (safeguard obstruction), first assertion**: for fixed `q ≥ 2` both expected
sample counts at `θ = 0` are bounded uniformly in `R ≥ 2`, the mixture count is at least `1`,
and hence the ratio singleton/mixture is bounded: this family has no unbounded ratio. -/
theorem f4_cor_fixed_q {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R : ℕ, 2 ≤ R →
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ q (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ≤ C ∧
      1 ≤ ∫⁻ ω, (τ (1 / (R : ℝ)) δ q (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ∧
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ ≤ C ∧
      (∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ) /
        (∫⁻ ω, (τ (1 / (R : ℝ)) δ q (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ) ≤ C := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨max (Cmix δ) (ENNReal.ofReal (Csing δ * ((q : ℝ) * Real.log (Real.exp 1 * q)))),
    max_lt (Cmix_lt_top δ) ENNReal.ofReal_lt_top, fun R hR => ?_⟩
  obtain ⟨ha0, ha1⟩ := inv_nat_le_one hR
  have hmixle := f4_mixture_mean h0 h1 hR q
  have hone := one_le_lint_tau (δ := δ) ha0 ha1 q (hmix (1 / (R : ℝ)))
  have hsg : ∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (Csing δ * ((q : ℝ) * Real.log (Real.exp 1 * q))) := by
    refine (f4_sing_upper h0 h1 hR hq).trans (ENNReal.ofReal_le_ofReal ?_)
    have hH2 : (2 : ℝ) ≤ ((min R q : ℕ) : ℝ) := by exact_mod_cast le_min hR hq
    have hHq : ((min R q : ℕ) : ℝ) ≤ q := by exact_mod_cast min_le_right R q
    rw [log_eH (by linarith), log_eH (by linarith)]
    have hlog : Real.log ((min R q : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by linarith) hHq
    have hlog0 : 0 ≤ Real.log ((min R q : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have hC := Csing_pos h0 h1
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith
  refine ⟨hmixle.trans (le_max_left _ _), hone, hsg.trans (le_max_right _ _), ?_⟩
  calc _ ≤ (∫⁻ ω, (τ (1 / (R : ℝ)) δ q hsing 0 0 ω : ℝ≥0∞) ∂μ) / 1 :=
        ENNReal.div_le_div_left hone _
    _ = _ := div_one _
    _ ≤ _ := hsg.trans (le_max_right _ _)

/-- **Corollary (safeguard obstruction), second assertion**: if `R → ∞` and `q = q_R → ∞`,
the ratio of singleton to mixture expected sample counts at `θ = 0` diverges. -/
theorem f4_cor_ratio_diverges {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (qf : ℕ → ℕ)
    (hqf : Filter.Tendsto qf Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun R : ℕ =>
      (∫⁻ ω, (τ (1 / (R : ℝ)) δ (qf R) hsing 0 0 ω : ℝ≥0∞) ∂μ) /
        (∫⁻ ω, (τ (1 / (R : ℝ)) δ (qf R) (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ))
      Filter.atTop (nhds ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro n
  have hδ : 0 < (1 - δ) / 4 := by linarith
  have hK : (n : ℝ≥0∞) * Cmix δ ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (Cmix_lt_top δ).ne
  set N0 : ℕ := max (Hthr δ) (⌈((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4)⌉₊ + 1) + 2 with hN0
  have hev := (Filter.eventually_ge_atTop N0).and (hqf.eventually (Filter.eventually_ge_atTop N0))
  refine hev.mono fun R hRq => ?_
  obtain ⟨hRN, hqN⟩ := hRq
  have hR : 2 ≤ R := by omega
  have hq : 2 ≤ qf R := by omega
  have hH : N0 ≤ min R (qf R) := le_min hRN hqN
  have hHthr : Hthr δ ≤ min R (qf R) := by
    have : Hthr δ ≤ N0 := by rw [hN0]; omega
    omega
  have hlow := (f4_sing_lower h0 h1 hR hq hHthr).2
  have hup := f4_mixture_mean h0 h1 hR (qf R)
  have hC0 : Cmix δ ≠ 0 := by
    unfold Cmix
    simp
  -- n < E_sing / C_mix ≤ E_sing / E_mix
  refine lt_of_lt_of_le ?_ (ENNReal.div_le_div_left hup _)
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl (Cmix_lt_top δ).ne)]
  refine lt_of_lt_of_le ?_ hlow
  rw [ENNReal.lt_ofReal_iff_toReal_lt hK]
  set H : ℝ := ((min R (qf R) : ℕ) : ℝ) with hHdef
  have hHN : (N0 : ℝ) ≤ H := by rw [hHdef]; exact_mod_cast hH
  have hceil : ((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4) + 3 ≤ (N0 : ℝ) := by
    have h1' := Nat.le_ceil (((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4))
    have h2' : ⌈((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4)⌉₊ + 3 ≤ N0 := by
      rw [hN0]; omega
    have h3' : ((⌈((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4)⌉₊ : ℕ) : ℝ) + 3 ≤ (N0 : ℝ) := by
      exact_mod_cast h2'
    linarith
  have hH3 : 3 ≤ H := by
    have : 0 ≤ ((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4) := by positivity
    linarith
  have hlog : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  rw [log_eH (by linarith)]
  have h5 : ((n : ℝ≥0∞) * Cmix δ).toReal < (1 - δ) / 4 * H := by
    have : ((n : ℝ≥0∞) * Cmix δ).toReal / ((1 - δ) / 4) < H := by linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  have h6 : (1 - δ) / 4 * H ≤ (1 - δ) / 4 * (H * (1 + Real.log H)) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    nlinarith
  linarith

/-- **Corollary (safeguard obstruction), third assertion**: for `q_R = max {2, ⌈R^α⌉}` with
fixed `α > 0`, the singleton mean at `θ = 0` is `Θ_δ(R^{min{1,α}} log R)` (two-sided bounds for
all large `R`), while the mixture mean is `O_δ(1)`. -/
theorem f4_cor_power {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {α : ℝ} (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
      ENNReal.ofReal (c * ((R : ℝ) ^ (min 1 α) * Real.log R)) ≤
        ∫⁻ ω, (τ (1 / (R : ℝ)) δ (max 2 ⌈(R : ℝ) ^ α⌉₊) hsing 0 0 ω : ℝ≥0∞) ∂μ ∧
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ (max 2 ⌈(R : ℝ) ^ α⌉₊) hsing 0 0 ω : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (C * ((R : ℝ) ^ (min 1 α) * Real.log R)) ∧
      ∫⁻ ω, (τ (1 / (R : ℝ)) δ (max 2 ⌈(R : ℝ) ^ α⌉₊) (hmix (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ≤
        Cmix δ := by
  set m : ℝ := min 1 α with hm
  have hm0 : 0 < m := lt_min one_pos hα
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmα : m ≤ α := min_le_right _ _
  have hδ : 0 < (1 - δ) / 4 := by linarith
  have hCs := Csing_pos h0 h1
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(1 - δ) / 4 * m, Csing δ * (3 * (2 + Real.log 3)), by positivity, by positivity,
    max 3 ⌈((Hthr δ : ℝ)) ^ (1 / m)⌉₊, fun R hR0 => ?_⟩
  have hR3 : 3 ≤ R := le_trans (le_max_left _ _) hR0
  have hR : 2 ≤ R := by omega
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR3
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  set q : ℕ := max 2 ⌈(R : ℝ) ^ α⌉₊ with hq
  have hq2 : 2 ≤ q := le_max_left _ _
  have hlogR : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hRpos]
    linarith [Real.exp_one_lt_three]
  -- R^m ≤ H ≤ 3 R^m
  have hRm1 : 1 ≤ (R : ℝ) ^ m := Real.one_le_rpow hR1 hm0.le
  have hRmR : (R : ℝ) ^ m ≤ R := by
    have := Real.rpow_le_rpow_of_exponent_le hR1 hm1
    rwa [Real.rpow_one] at this
  have hRmα : (R : ℝ) ^ m ≤ (R : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hR1 hmα
  have hqge : (R : ℝ) ^ α ≤ (q : ℝ) := by
    have h1' : (R : ℝ) ^ α ≤ (⌈(R : ℝ) ^ α⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈(R : ℝ) ^ α⌉₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  set H : ℝ := ((min R q : ℕ) : ℝ) with hHdef
  have hHlow : (R : ℝ) ^ m ≤ H := by
    rw [hHdef, Nat.cast_min]
    exact le_min hRmR (hRmα.trans hqge)
  have hHup : H ≤ 3 * (R : ℝ) ^ m := by
    rcases le_total 1 α with h | h
    · have : m = 1 := min_eq_left h
      rw [this, Real.rpow_one, hHdef]
      have : ((min R q : ℕ) : ℝ) ≤ R := by exact_mod_cast min_le_left R q
      linarith
    · have hmeq : m = α := min_eq_right h
      rw [hmeq]
      have hRα1 : 1 ≤ (R : ℝ) ^ α := Real.one_le_rpow hR1 hα.le
      have hqle : (q : ℝ) ≤ (R : ℝ) ^ α + 2 := by
        have h1' : (⌈(R : ℝ) ^ α⌉₊ : ℝ) < (R : ℝ) ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2' : (q : ℝ) = max (2 : ℝ) (⌈(R : ℝ) ^ α⌉₊ : ℝ) := by rw [hq]; push_cast; rfl
        rw [h2']
        exact max_le (by linarith) (by linarith)
      have : H ≤ q := by rw [hHdef]; exact_mod_cast min_le_right R q
      linarith
  have hH1 : 1 ≤ H := hRm1.trans hHlow
  have hH0 : 0 < H := by linarith
  have hlogm : Real.log ((R : ℝ) ^ m) = m * Real.log R := Real.log_rpow hRpos m
  have hlogHlow : m * Real.log R ≤ Real.log H := by
    rw [← hlogm]; exact Real.log_le_log (by positivity) hHlow
  have hlogHup : Real.log H ≤ Real.log 3 + m * Real.log R := by
    have := Real.log_le_log hH0 hHup
    rwa [Real.log_mul (by norm_num) (by positivity), hlogm] at this
  have hRm0 : 0 < (R : ℝ) ^ m := by positivity
  -- H ≥ H_δ
  have hHthr : Hthr δ ≤ min R q := by
    have h1' : ((Hthr δ : ℝ)) ^ (1 / m) ≤ R := by
      have := (Nat.le_ceil (((Hthr δ : ℝ)) ^ (1 / m))).trans
        (by exact_mod_cast le_trans (le_max_right 3 _) hR0 :
          ((⌈((Hthr δ : ℝ)) ^ (1 / m)⌉₊ : ℕ) : ℝ) ≤ R)
      exact this
    have h2' : (Hthr δ : ℝ) ≤ (R : ℝ) ^ m := by
      have h3' := Real.rpow_le_rpow (by positivity) h1' hm0.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div, inv_mul_cancel₀ hm0.ne',
        Real.rpow_one] at h3'
    have : (Hthr δ : ℝ) ≤ H := h2'.trans hHlow
    rw [hHdef] at this
    exact_mod_cast this
  obtain ⟨-, hlow⟩ := f4_sing_lower h0 h1 hR hq2 hHthr
  have hupp := f4_sing_upper h0 h1 hR hq2
  rw [log_eH hH0] at hlow hupp
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) hlow,
    hupp.trans (ENNReal.ofReal_le_ofReal ?_), f4_mixture_mean h0 h1 hR q⟩
  · have h7 : (R : ℝ) ^ m * (m * Real.log R) ≤ H * (1 + Real.log H) := by
      have : 0 ≤ m * Real.log R := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left h7 hδ.le
    nlinarith
  · have h8 : H * (1 + Real.log H) ≤ 3 * (R : ℝ) ^ m * ((2 + Real.log 3) * Real.log R) := by
      have h9 : 1 + Real.log H ≤ (2 + Real.log 3) * Real.log R := by nlinarith
      have h10 : 0 ≤ 1 + Real.log H := by
        have := Real.log_nonneg hH1
        linarith
      calc H * (1 + Real.log H) ≤ 3 * (R : ℝ) ^ m * (1 + Real.log H) :=
            mul_le_mul_of_nonneg_right hHup h10
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
    have := mul_le_mul_of_nonneg_left h8 hCs.le
    nlinarith

/-! ### `prop:f5-production-audit` (b): the mean-margin safeguard discrepancy, and the
elementary identities of part (a) -/

/-- **`prop:f5-production-audit` (b), deterministic content.**  After one `e₀` pull
(`n₀ = 1`, `n₁ = 0`, i.e. `Σ = diag(1/2, 1)`) with `m = (u, 0)`, `u ∈ [4/5, 6/5]`, `β ≥ 2`,
`a = 1/R ≤ 1/2`:
* the dual objective `a u + β √(a²/2 + s²)` is uniquely minimised at `s = 0`;
* the mean contrast `a u` exceeds `ε/2 = a/4` (the production safeguard fires);
* neither root is certified (`𝓡(A) > a/2`, `𝓡(B) > a/2`);
* the optimistic inside value `β` exceeds the outsider upper bound `a (u + β/√2)`;
* for `g_dual = (a, 0)` the proxy score `a²/6` beats the nuisance score `0` (query `e₀`),
  whereas for the safeguarded singleton contrast `(a, ∓1)` the proxy score `a²/6 ≤ 1/24` loses
  to the nuisance score `1/2` (query `± e₁`). -/
theorem f5_audit_b {a b u : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hb : 2 ≤ b)
    (hu0 : 4 / 5 ≤ u) (hu1 : u ≤ 6 / 5) :
    (∀ s : ℝ, s ≠ 0 → obj a b 1 0 u 0 0 < obj a b 1 0 u 0 s) ∧
    a / 4 < a * u ∧
    a / 2 < regA a b 1 0 u 0 ∧ a / 2 < regB a b 1 0 u 0 ∧
    a * (u + b / √2) < b ∧
    (Qc a 1 = a ^ 2 / 6 ∧ Qc 0 0 = 0 ∧ Qc 0 0 < Qc a 1) ∧
    (Qc a 1 ≤ 1 / 24 ∧ Qc 1 0 = 1 / 2 ∧ Qc (-1) 0 = 1 / 2 ∧ Qc a 1 < Qc 1 0) := by
  have hb0 : 0 < b := by linarith
  have hs2 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hobj : ∀ s : ℝ, obj a b 1 0 u 0 s = a * u + b * √(a ^ 2 / 2 + s ^ 2) := by
    intro s
    unfold obj
    norm_num
  have hQa : Qc a 1 = a ^ 2 / 6 := by rw [Qc_eq]; norm_num
  have hQ1 : Qc 1 0 = 1 / 2 := by rw [Qc_eq]; norm_num
  have hQm1 : Qc (-1) 0 = 1 / 2 := by rw [Qc_eq]; norm_num
  have hQ0 : Qc 0 0 = 0 := by rw [Qc_eq]; norm_num
  have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith
  have hsqrt_half : √(a ^ 2 / 2) = a / √2 := by
    rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha0.le]
  have hdiv : b / √2 < b := div_lt_self hb0 hs2
  refine ⟨fun s hs => ?_, by nlinarith, ?_, ?_, ?_, ⟨hQa, hQ0, ?_⟩, ⟨?_, hQ1, hQm1, ?_⟩⟩
  · rw [hobj, hobj]
    have hlt : √(a ^ 2 / 2 + 0 ^ 2) < √(a ^ 2 / 2 + s ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by
        have : 0 < s ^ 2 := by positivity
        linarith)
    have := mul_lt_mul_of_pos_left hlt hb0
    linarith
  · -- 𝓡(A) = D = a (u + β/√2) > a/2
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨h, -, hh⟩ := (regA_le_iff (by positivity)).1 hcon
    rw [hobj] at hh
    have h1 : √(a ^ 2 / 2) ≤ √(a ^ 2 / 2 + h ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
    have h2 : 0 ≤ √(a ^ 2 / 2) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 hb0.le, mul_nonneg hb0.le h2]
  · by_contra hcon
    rw [not_lt] at hcon
    have hh := (regB_le_iff (by positivity)).1 hcon
    norm_num at hh
    have h1 : (1 : ℝ) ≤ √(1 + a ^ 2 / 2) := by
      rw [Real.le_sqrt' (by norm_num)]
      nlinarith [sq_nonneg a]
    nlinarith [mul_le_mul_of_nonneg_left h1 hb0.le]
  · have h1 : a * (b / √2) ≤ 1 / 2 * b := by
      have : a * (b / √2) ≤ a * b := mul_le_mul_of_nonneg_left hdiv.le ha0.le
      nlinarith
    nlinarith
  · rw [hQa, hQ0]; positivity
  · rw [hQa]; nlinarith
  · rw [hQa, hQ1]; nlinarith

/-- **`prop:f5-production-audit` (b), positive probability.**  The event `ξ ∈ [8/5, 12/5]`
(equivalently `m₀ = ξ/2 ∈ [4/5, 6/5]` after one `e₀` pull at `θ = 0`) has positive probability
under `ξ ∼ N(0, 1)`. -/
theorem f5_audit_b_pos : 0 < gaussianReal 0 1 (Set.Icc (8 / 5 : ℝ) (12 / 5)) := by
  rw [pos_iff_ne_zero]
  intro h
  have hac := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero
  have := hac h
  rw [Real.volume_Icc] at this
  norm_num at this

/-- **`prop:f5-production-audit` (a), the elementary identities in `eq:f5-terminal-lower`**:
`2 kl(1/2, δ) = log (1/(4δ(1-δ))) ≥ (1-2δ)²` for `0 < δ < 1/2`. -/
theorem f5_kl_identities {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    2 * bkl (1 / 2) δ = Real.log (1 / (4 * δ * (1 - δ))) ∧
      (1 - 2 * δ) ^ 2 ≤ Real.log (1 / (4 * δ * (1 - δ))) := by
  have h1δ : 0 < 1 - δ := by linarith
  constructor
  · unfold bkl
    have e1 : (1 : ℝ) / 2 / δ = 1 / (2 * δ) := by field_simp
    have e2 : (1 - (1 : ℝ) / 2) / (1 - δ) = 1 / (2 * (1 - δ)) := by field_simp; ring
    have e3 : (1 : ℝ) / (4 * δ * (1 - δ)) = 1 / (2 * δ) * (1 / (2 * (1 - δ))) := by
      field_simp; ring
    rw [e1, e2, e3, Real.log_mul (by positivity) (by positivity)]
    ring
  · have hpos : 0 < 4 * δ * (1 - δ) := by positivity
    rw [one_div, Real.log_inv]
    have := Real.log_le_sub_one_of_pos hpos
    nlinarith

/-- **`prop:f5-production-audit` (a), the terminal-embedding identity**:
`a e₀ = a e₀ + ((1-a)/2) e₁ + ((1-a)/2) (-e₁)` is a convex combination of `e₀, e₁, -e₁`
(coordinatewise), so placing `e₀ ∈ S(A)` puts `a e₀ ∈ conv S(A)`; consequently
`V_A(θ) = max(θ₀, |θ₁|) ≥ a θ₀ = V_B(θ)` on the ball would make `A` universally optimal. -/
theorem f5_embedding {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ a ∧ 0 ≤ (1 - a) / 2 ∧ a + (1 - a) / 2 + (1 - a) / 2 = 1 ∧
      a * 1 + (1 - a) / 2 * 0 + (1 - a) / 2 * 0 = a ∧
      a * 0 + (1 - a) / 2 * 1 + (1 - a) / 2 * (-1) = (0 : ℝ) ∧
      ∀ θ0 θ1 : ℝ, a * θ0 ≤ max θ0 (max θ1 (-θ1)) := by
  refine ⟨ha0, by linarith, by ring, by ring, by ring, fun θ0 θ1 => ?_⟩
  have h1 : θ0 ≤ max θ0 (max θ1 (-θ1)) := le_max_left _ _
  have h2 : (0 : ℝ) ≤ max θ1 (-θ1) := by
    rcases le_total 0 θ1 with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (by linarith)
  have h3 : max θ1 (-θ1) ≤ max θ0 (max θ1 (-θ1)) := le_max_right _ _
  rcases le_total 0 θ0 with h | h
  · nlinarith
  · nlinarith

/-! ### `prop:f5-production-audit` (a): the terminal-only `Ω(R²)` lower bound

Randomised adaptive procedures are modelled by the repository's `RandG.RGSampler` (a seed-indexed
measurable family of sequential samplers with a stopping rule) and `RandG.RGDecision` (the
returned root action; `true` = `A`, `false` = `B`), observing unit-variance Gaussian responses
with the mean vector of the query dictionary. -/

section F5a

open RandG GaussStopped Filter Topology

variable {Sd : Type*} [MeasurableSpace Sd] {X : Type*} [MeasurableSpace X]
  [MeasurableSingletonClass X] [Fintype X]

/-- Two-point change of measure: if answer `act` has probability `≥ 1/2` under the means `m`
and `≤ δ < 1/2` under `m'`, and every query mean moves by at most `a`, then
`kl(1/2, δ) ≤ (a²/2) E_m[τ]`. -/
lemma f5_two_point (ν : Measure Sd) [IsProbabilityMeasure ν] (Rs : RGSampler X Sd)
    (D : RGDecision Bool Sd) (act : Bool) {a δ : ℝ} (hδ : δ < 1 / 2) {m m' : X → ℝ}
    (hdiff : ∀ x, (m x - m' x) ^ 2 ≤ a ^ 2)
    (hp : 1 / 2 ≤ ⨆ n, rprobAns ν Rs D act m (fun _ => 1) n)
    (hp' : (⨆ n, rprobAns ν Rs D act m' (fun _ => 1) n) ≤ δ)
    (htop : rexpTau ν Rs m (fun _ => 1) ≠ ⊤) :
    bkl (1 / 2) δ ≤ a ^ 2 / 2 * (rexpTau ν Rs m (fun _ => 1)).toReal := by
  set B := (rexpTau ν Rs m (fun _ => 1)).toReal with hBdef
  have hB : ∀ n, rexpTime ν Rs m (fun _ => 1) n ≤ B := rexpTime_le_of_ne_top ν Rs m _ htop
  have hv : ∀ x : X, (0 : ℝ) < (fun _ : X => (1 : ℝ)) x := fun _ => one_pos
  have htr := rgauss_stopped_transport ν Rs D act (μ := m) (v := fun _ => 1) (μ' := m')
    (v' := fun _ => 1) hv hv hB
  have bdd : ∀ w : X → ℝ,
      BddAbove (Set.range fun n => rprobAns ν Rs D act w (fun _ => 1) n) := fun w =>
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      simp only [rprobAns_eq_rlaw]
      exact rlaw_le_one ν Rs w _ n (measurableSet_jans Rs D act n)⟩
  have hp1 : (⨆ n, rprobAns ν Rs D act m (fun _ => 1) n) ≤ 1 :=
    ciSup_le fun n => by
      rw [rprobAns_eq_rlaw]
      exact rlaw_le_one ν Rs m _ n (measurableSet_jans Rs D act n)
  have hpos' : 0 < ⨆ n, rprobAns ν Rs D act m' (fun _ => 1) n := by
    obtain ⟨n, hn⟩ : ∃ n, 0 < rprobAns ν Rs D act m (fun _ => 1) n := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have := ciSup_le hcon
      linarith
    rw [rprobAns_eq_rlaw] at hn
    have h2 := rlaw_pos_of_pos ν Rs (μ := m) (v := fun _ => 1) (μ' := m') (v' := fun _ => 1)
      hv hv n (measurableSet_jans Rs D act n) hn
    have h3 : rprobAns ν Rs D act m' (fun _ => 1) n ≤
        ⨆ n, rprobAns ν Rs D act m' (fun _ => 1) n := le_ciSup (bdd m') n
    rw [rprobAns_eq_rlaw] at h3
    exact h2.trans_le h3
  have hk := bkl_half_le hp hp1 hpos' hp' hδ.le
  have hKL : ∀ x, gaussKL (m x) 1 (m' x) 1 ≤ a ^ 2 / 2 := by
    intro x
    have e : gaussKL (m x) 1 (m' x) 1 = (m x - m' x) ^ 2 / 2 := by
      unfold gaussKL
      simp only [div_one, Real.log_one]
      ring
    rw [e]
    have := hdiff x
    linarith
  have bddc : ∀ x, BddAbove (Set.range fun n => rexpCnt ν Rs m (fun _ => 1) n x) := fun x =>
    ⟨B, by
      rintro _ ⟨n, rfl⟩
      exact (rexpCnt_le_rexpTime ν Rs m _ n x).trans (hB n)⟩
  have hcnt0 : ∀ x, 0 ≤ ⨆ n, rexpCnt ν Rs m (fun _ => 1) n x := fun x =>
    le_ciSup_of_le (bddc x) 0 (rexpCnt_nonneg ν Rs m _ 0 x)
  have hsum : ∑ x, (⨆ n, rexpCnt ν Rs m (fun _ => 1) n x) ≤ B := by
    have hlim : ∀ x, Tendsto (fun n => rexpCnt ν Rs m (fun _ => 1) n x) atTop
        (𝓝 (⨆ n, rexpCnt ν Rs m (fun _ => 1) n x)) := fun x =>
      tendsto_atTop_ciSup (rexpCnt_mono ν Rs m _ x) (bddc x)
    have hl := tendsto_finsetSum Finset.univ (fun x _ => hlim x)
    refine le_of_tendsto' hl fun n => ?_
    rw [sum_rexpCnt]
    exact hB n
  calc bkl (1 / 2) δ ≤ _ := hk
    _ ≤ ∑ x, (⨆ n, rexpCnt ν Rs m (fun _ => 1) n x) * gaussKL (m x) 1 (m' x) 1 := htr
    _ ≤ ∑ x, (⨆ n, rexpCnt ν Rs m (fun _ => 1) n x) * (a ^ 2 / 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hKL x) (hcnt0 x)
    _ = a ^ 2 / 2 * ∑ x, (⨆ n, rexpCnt ν Rs m (fun _ => 1) n x) := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ a ^ 2 / 2 * B := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Generic form of `eq:f5-terminal-lower`: a randomised procedure over a finite query
dictionary with means `m` (truth), which stops almost surely under `m`, returns `A` with
probability `≤ δ` under `mA` and `B` with probability `≤ δ` under `mB`, where both alternatives
move every query mean by at most `a = 1/R`, has `E_m[τ] ≥ R² log (1/(4δ(1-δ)))`. -/
theorem f5_lower_generic (ν : Measure Sd) [IsProbabilityMeasure ν] (Rs : RGSampler X Sd)
    (D : RGDecision Bool Sd) {R : ℕ} (hR : 2 ≤ R) {δ : ℝ} (h0 : 0 < δ) (hδ : δ < 1 / 2)
    {m mA mB : X → ℝ}
    (hdA : ∀ x, (m x - mA x) ^ 2 ≤ (1 / (R : ℝ)) ^ 2)
    (hdB : ∀ x, (m x - mB x) ^ 2 ≤ (1 / (R : ℝ)) ^ 2)
    (hstop : 1 ≤ (⨆ n, rprobAns ν Rs D true m (fun _ => 1) n) +
      (⨆ n, rprobAns ν Rs D false m (fun _ => 1) n))
    (hcorA : (⨆ n, rprobAns ν Rs D true mA (fun _ => 1) n) ≤ δ)
    (hcorB : (⨆ n, rprobAns ν Rs D false mB (fun _ => 1) n) ≤ δ) :
    ENNReal.ofReal ((R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ)))) ≤
      rexpTau ν Rs m (fun _ => 1) := by
  by_cases htop : rexpTau ν Rs m (fun _ => 1) = ⊤
  · rw [htop]; exact le_top
  have hRr : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have key : bkl (1 / 2) δ ≤ (1 / (R : ℝ)) ^ 2 / 2 * (rexpTau ν Rs m (fun _ => 1)).toReal := by
    by_cases hA : 1 / 2 ≤ ⨆ n, rprobAns ν Rs D true m (fun _ => 1) n
    · exact f5_two_point ν Rs D true hδ hdA hA hcorA htop
    · have hB : 1 / 2 ≤ ⨆ n, rprobAns ν Rs D false m (fun _ => 1) n := by
        rw [not_le] at hA
        linarith
      exact f5_two_point ν Rs D false hδ hdB hB hcorB htop
  rw [ENNReal.ofReal_le_iff_le_toReal htop, ← (f5_kl_identities h0 hδ).1]
  have h2 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ) ^ 2)
  have e : 2 * (R : ℝ) ^ 2 * ((1 / (R : ℝ)) ^ 2 / 2 * (rexpTau ν Rs m (fun _ => 1)).toReal) =
      (rexpTau ν Rs m (fun _ => 1)).toReal := by
    field_simp
  rw [e] at h2
  linarith

/-- Means of the three terminal queries `e₁, -e₁, a e₀` at `θ = (θ₀, θ₁)`. -/
def tmean (a θ0 θ1 : ℝ) : Fin 3 → ℝ := ![θ1, -θ1, a * θ0]

/-- Means of the four queries `e₁, -e₁, a e₀, e₀` at `θ = (θ₀, θ₁)` (the variant in which
`e₀` is added as a terminal of `B`). -/
def tmean4 (a θ0 θ1 : ℝ) : Fin 4 → ℝ := ![θ1, -θ1, a * θ0, θ0]

/-- **Proposition `prop:f5-production-audit` (a)** (terminal-only quadratic lower bound,
`eq:f5-terminal-lower`).  With the query dictionary restricted to the three terminal features
`{e₁, -e₁, a e₀}`, `a = 1/R`, `R ≥ 2`, `0 < δ < 1/2`: every randomised procedure which at
`θ = 0` stops almost surely (`hstop`), and which is `(ε, δ)`-correct at `θ' = e₀` (where
returning `A` has regret `a > ε`; `hcorA`) and at `θ'' = a e₁` (where returning `B` has regret
`a > ε`; `hcorB`), satisfies
`E₀[τ] ≥ 2 R² kl(1/2, δ) = R² log (1/(4δ(1-δ))) ≥ (1-2δ)² R²`.
The hypotheses are implied by "stops a.s. and uniformly `(ε,δ)`-correct over `Θ`". -/
theorem f5_terminal_lower (ν : Measure Sd) [IsProbabilityMeasure ν] (Rs : RGSampler (Fin 3) Sd)
    (D : RGDecision Bool Sd) {R : ℕ} (hR : 2 ≤ R) {δ : ℝ} (h0 : 0 < δ) (hδ : δ < 1 / 2)
    (hstop : 1 ≤ (⨆ n, rprobAns ν Rs D true (tmean (1 / (R : ℝ)) 0 0) (fun _ => 1) n) +
      (⨆ n, rprobAns ν Rs D false (tmean (1 / (R : ℝ)) 0 0) (fun _ => 1) n))
    (hcorA : (⨆ n, rprobAns ν Rs D true (tmean (1 / (R : ℝ)) 1 0) (fun _ => 1) n) ≤ δ)
    (hcorB : (⨆ n, rprobAns ν Rs D false (tmean (1 / (R : ℝ)) 0 (1 / (R : ℝ)))
      (fun _ => 1) n) ≤ δ) :
    ENNReal.ofReal ((R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ)))) ≤
        rexpTau ν Rs (tmean (1 / (R : ℝ)) 0 0) (fun _ => 1) ∧
      2 * (R : ℝ) ^ 2 * bkl (1 / 2) δ = (R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ))) ∧
      (1 - 2 * δ) ^ 2 * (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ))) := by
  obtain ⟨hk1, hk2⟩ := f5_kl_identities h0 hδ
  refine ⟨f5_lower_generic ν Rs D hR h0 hδ ?_ ?_ hstop hcorA hcorB, ?_, ?_⟩
  · intro x
    fin_cases x <;> simp [tmean]
  · intro x
    fin_cases x <;> simp [tmean]
  · rw [← hk1]; ring
  · nlinarith [sq_nonneg (R : ℝ)]

/-- **Proposition `prop:f5-production-audit` (a), the `e₀ ∈ S(B) ∖ S(A)` variant**: adding
`e₀` as a terminal of `B` retains `eq:f5-terminal-lower`, via the alternatives `θ' = a e₀`
(returning `A` has regret `a`) and `θ'' = a e₁` (returning `B` has regret `a`), each of which
changes every query mean by at most `a`. -/
theorem f5_terminal_lower_e0B (ν : Measure Sd) [IsProbabilityMeasure ν]
    (Rs : RGSampler (Fin 4) Sd) (D : RGDecision Bool Sd) {R : ℕ} (hR : 2 ≤ R) {δ : ℝ}
    (h0 : 0 < δ) (hδ : δ < 1 / 2)
    (hstop : 1 ≤ (⨆ n, rprobAns ν Rs D true (tmean4 (1 / (R : ℝ)) 0 0) (fun _ => 1) n) +
      (⨆ n, rprobAns ν Rs D false (tmean4 (1 / (R : ℝ)) 0 0) (fun _ => 1) n))
    (hcorA : (⨆ n, rprobAns ν Rs D true (tmean4 (1 / (R : ℝ)) (1 / (R : ℝ)) 0)
      (fun _ => 1) n) ≤ δ)
    (hcorB : (⨆ n, rprobAns ν Rs D false (tmean4 (1 / (R : ℝ)) 0 (1 / (R : ℝ)))
      (fun _ => 1) n) ≤ δ) :
    ENNReal.ofReal ((R : ℝ) ^ 2 * Real.log (1 / (4 * δ * (1 - δ)))) ≤
      rexpTau ν Rs (tmean4 (1 / (R : ℝ)) 0 0) (fun _ => 1) := by
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have ha0 : (0 : ℝ) < 1 / (R : ℝ) := by positivity
  have ha1 : 1 / (R : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine f5_lower_generic ν Rs D hR h0 hδ ?_ ?_ hstop hcorA hcorB
  · intro x
    fin_cases x <;> simp [tmean4]
    have h2 : (1 / (R : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ (1 / (R : ℝ)) ^ 2 := by positivity
    have e : ((R : ℝ)⁻¹ * (R : ℝ)⁻¹) ^ 2 = (1 / (R : ℝ)) ^ 2 * (1 / (R : ℝ)) ^ 2 := by
      rw [one_div]; ring
    have e' : ((R : ℝ) ^ 2)⁻¹ = (1 / (R : ℝ)) ^ 2 := by rw [one_div, inv_pow]
    rw [e, e']
    nlinarith
  · intro x
    fin_cases x <;> simp [tmean4]

end F5a

/-! ### The mixture contrast `hmix` (`eq:mixture-clip`) is the minimiser of `eq:f4-D` -/

/-- Supporting-line bound for the objective of `eq:f4-D` at a point `k`:
`obj h - obj k ≥ (k - h) (m₁ - β k / ((n₁+1) √(a²/(n₀+1) + k²/(n₁+1))))`. -/
lemma obj_tangent {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 h k : ℝ) :
    (k - h) * (m1 - b * k / (((n1 : ℝ) + 1) * √(a ^ 2 / ((n0 : ℝ) + 1) + k ^ 2 / ((n1 : ℝ) + 1))))
      ≤ obj a b n0 n1 m0 m1 h - obj a b n0 n1 m0 m1 k := by
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  set p0 : ℝ := (n0 : ℝ) + 1
  set p1 : ℝ := (n1 : ℝ) + 1
  set A := a ^ 2 / p0 + h ^ 2 / p1 with hA
  set B := a ^ 2 / p0 + k ^ 2 / p1 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 < B := by positivity
  have hsB : 0 < √B := Real.sqrt_pos.2 hB0
  have hsB2 : √B * √B = B := Real.mul_self_sqrt hB0.le
  -- Cauchy–Schwarz: a²/p0 + h k / p1 ≤ √A √B
  have hcs : a ^ 2 / p0 + h * k / p1 ≤ √A * √B := by
    rw [← Real.sqrt_mul hA0]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have e : A * B - (a ^ 2 / p0 + h * k / p1) ^ 2 = a ^ 2 / p0 * ((h - k) ^ 2 / p1) := by
      rw [hA, hB]; field_simp; ring
    have : 0 ≤ a ^ 2 / p0 * ((h - k) ^ 2 / p1) := by positivity
    linarith
  have hsA : (a ^ 2 / p0 + h * k / p1) / √B ≤ √A := by
    rw [div_le_iff₀ hsB]; exact hcs
  have e1 : (k - h) * (m1 - b * k / (p1 * √B)) =
      (k - h) * m1 + b * ((a ^ 2 / p0 + h * k / p1) / √B - B / √B) := by
    rw [hB]; field_simp; ring
  have e2 : B / √B = √B := by
    rw [div_eq_iff hsB.ne']; exact hsB2.symm
  unfold obj
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hsA hb
  linarith

/-- If `m₁ > 0` is large (`(m₁ (n₁+1))² (a²/(n₀+1) + 1/(n₁+1)) ≥ β²`), the right endpoint
`h = 1` minimises the objective on `(-∞, 1]`. -/
lemma obj_min_right {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 : ℝ) {m1 : ℝ}
    (hm : 0 ≤ m1)
    (hlarge : b ^ 2 ≤ (m1 * ((n1 : ℝ) + 1)) ^ 2 * (a ^ 2 / ((n0 : ℝ) + 1) + 1 / ((n1 : ℝ) + 1)))
    {h : ℝ} (hh : h ≤ 1) : obj a b n0 n1 m0 m1 1 ≤ obj a b n0 n1 m0 m1 h := by
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have ht := obj_tangent ha0 hb n0 n1 m0 m1 h 1
  rw [one_pow] at ht
  set B := a ^ 2 / ((n0 : ℝ) + 1) + 1 / ((n1 : ℝ) + 1) with hB
  have hB0 : 0 < B := by positivity
  have hsB : 0 < √B := Real.sqrt_pos.2 hB0
  have hσ : 0 ≤ m1 - b * 1 / (((n1 : ℝ) + 1) * √B) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity), mul_one]
    have h2 : b ^ 2 ≤ (m1 * (((n1 : ℝ) + 1) * √B)) ^ 2 := by
      have : (m1 * (((n1 : ℝ) + 1) * √B)) ^ 2 = (m1 * ((n1 : ℝ) + 1)) ^ 2 * B := by
        rw [← mul_assoc, mul_pow, Real.sq_sqrt hB0.le]
      rw [this]; exact hlarge
    exact le_of_abs_le (abs_le_of_sq_le_sq h2 (by positivity))
  nlinarith [mul_nonneg (sub_nonneg.2 hh) hσ]

lemma obj_neg (a b : ℝ) (n0 n1 : ℕ) (m0 m1 h : ℝ) :
    obj a b n0 n1 m0 (-m1) (-h) = obj a b n0 n1 m0 m1 h := by
  unfold obj
  rw [neg_sq]
  ring

/-- Endpoint criterion in terms of `Z = m s₁`, `s₁ = √(n₁+1)`:
`β² ≤ Z² (a² (n₁+1)/(n₀+1) + 1)` is the hypothesis of `obj_min_right`. -/
lemma endpoint_crit {a b : ℝ} (n0 n1 : ℕ) (m : ℝ)
    (hm : b ^ 2 ≤ (m * √((n1 : ℝ) + 1)) ^ 2 * (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1)) :
    b ^ 2 ≤ (m * ((n1 : ℝ) + 1)) ^ 2 * (a ^ 2 / ((n0 : ℝ) + 1) + 1 / ((n1 : ℝ) + 1)) := by
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have e : (m * ((n1 : ℝ) + 1)) ^ 2 * (a ^ 2 / ((n0 : ℝ) + 1) + 1 / ((n1 : ℝ) + 1)) =
      (m * √((n1 : ℝ) + 1)) ^ 2 * (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp1.le]; field_simp
  rw [e]
  exact hm

/-- If the unclipped stationary point `x = a Z/√(β²-Z²) · s₁/s₀` has `x² ≥ 1`, the endpoint
criterion holds. -/
lemma clip_crit {a b Z sD s0 s1 x : ℝ} (hsD : 0 < sD) (hs0 : 0 < s0)
    (hsDsq : sD ^ 2 = b ^ 2 - Z ^ 2) (hx2 : x ^ 2 * (sD ^ 2 * s0 ^ 2) = a ^ 2 * Z ^ 2 * s1 ^ 2)
    (hx1 : 1 ≤ x ^ 2) : b ^ 2 ≤ Z ^ 2 * (a ^ 2 * s1 ^ 2 / s0 ^ 2 + 1) := by
  have hs0sq : 0 < s0 ^ 2 := by positivity
  have h3 : sD ^ 2 * s0 ^ 2 ≤ a ^ 2 * Z ^ 2 * s1 ^ 2 := by
    rw [← hx2]
    exact le_mul_of_one_le_left (by positivity) hx1
  have e2 : Z ^ 2 * (a ^ 2 * s1 ^ 2 / s0 ^ 2 + 1) =
      (a ^ 2 * Z ^ 2 * s1 ^ 2 + Z ^ 2 * s0 ^ 2) / s0 ^ 2 := by
    field_simp
  rw [e2, le_div_iff₀ hs0sq]
  rw [hsDsq] at h3
  linarith

lemma x_sq_id {a Z sD s0 s1 : ℝ} (hsD : sD ≠ 0) (hs0 : s0 ≠ 0) :
    (a * Z / sD * (s1 / s0)) ^ 2 * (sD ^ 2 * s0 ^ 2) = a ^ 2 * Z ^ 2 * s1 ^ 2 := by
  field_simp

/-- At the interior stationary point the slope of the supporting line vanishes. -/
lemma interior_slope {a b m1 sD s0 s1 : ℝ} (ha0 : 0 < a) (hb : 0 < b) (hsD : 0 < sD)
    (hs0 : 0 < s0) (hs1 : 0 < s1) (hsDsq : sD ^ 2 = b ^ 2 - (m1 * s1) ^ 2) :
    √(a ^ 2 / s0 ^ 2 + (a * (m1 * s1) / sD * (s1 / s0)) ^ 2 / s1 ^ 2) = a * b / (sD * s0) ∧
      m1 - b * (a * (m1 * s1) / sD * (s1 / s0)) / (s1 ^ 2 * (a * b / (sD * s0))) = 0 := by
  constructor
  · have e : a ^ 2 / s0 ^ 2 + (a * (m1 * s1) / sD * (s1 / s0)) ^ 2 / s1 ^ 2 =
        (a * b / (sD * s0)) ^ 2 := by
      have h1 : a ^ 2 / s0 ^ 2 + (a * (m1 * s1) / sD * (s1 / s0)) ^ 2 / s1 ^ 2 =
          a ^ 2 * (sD ^ 2 + (m1 * s1) ^ 2) / (sD ^ 2 * s0 ^ 2) := by
        field_simp
      have h2 : sD ^ 2 + (m1 * s1) ^ 2 = b ^ 2 := by linarith
      rw [h1, h2]
      field_simp
    rw [e, Real.sqrt_sq (by positivity)]
  · field_simp
    ring

/-- **`eq:mixture-clip`**: the explicit mixture contrast `hmix` attains the minimum `D_t` of
`eq:f4-D` over `h ∈ [-1, 1]` (for `a > 0`, `β > 0`).  Hence the policy `cnt … (hmix a) …` is
the manuscript's mixture policy ("uses the minimizer `h_t` of `eq:f4-D`"). -/
theorem hmix_isMin {a b : ℝ} (ha0 : 0 < a) (hb : 0 < b) (n0 n1 : ℕ) (m0 m1 : ℝ) {h : ℝ}
    (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
    obj a b n0 n1 m0 m1 (hmix a b n0 n1 m1) ≤ obj a b n0 n1 m0 m1 h := by
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  have hs0p : 0 < √((n0 : ℝ) + 1) := Real.sqrt_pos.2 hp0
  have hs1p : 0 < √((n1 : ℝ) + 1) := Real.sqrt_pos.2 hp1
  have hs0sq : √((n0 : ℝ) + 1) ^ 2 = (n0 : ℝ) + 1 := Real.sq_sqrt hp0.le
  have hs1sq : √((n1 : ℝ) + 1) ^ 2 = (n1 : ℝ) + 1 := Real.sq_sqrt hp1.le
  have hc0 : 0 ≤ a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) := by positivity
  -- the two endpoint cases, given the endpoint criterion
  have right : 0 ≤ m1 → b ^ 2 ≤ (m1 * √((n1 : ℝ) + 1)) ^ 2 *
      (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1) →
      obj a b n0 n1 m0 m1 1 ≤ obj a b n0 n1 m0 m1 h := fun hm hcr =>
    obj_min_right ha0 hb.le n0 n1 m0 hm (endpoint_crit n0 n1 m1 hcr) hh.2
  have left : m1 ≤ 0 → b ^ 2 ≤ (m1 * √((n1 : ℝ) + 1)) ^ 2 *
      (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1) →
      obj a b n0 n1 m0 m1 (-1) ≤ obj a b n0 n1 m0 m1 h := by
    intro hm hcr
    have hcr' : b ^ 2 ≤ (-m1 * √((n1 : ℝ) + 1)) ^ 2 *
        (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1) := by
      have e : (-m1 * √((n1 : ℝ) + 1)) ^ 2 = (m1 * √((n1 : ℝ) + 1)) ^ 2 := by ring
      rw [e]; exact hcr
    have := obj_min_right ha0 hb.le n0 n1 m0 (by linarith : 0 ≤ -m1)
      (endpoint_crit n0 n1 (-m1) hcr') (h := -h) (by linarith [hh.1])
    rw [obj_neg] at this
    have e1 : obj a b n0 n1 m0 (-m1) 1 = obj a b n0 n1 m0 m1 (-1) := by
      have := obj_neg a b n0 n1 m0 m1 (-1)
      rw [neg_neg] at this
      exact this
    rw [e1] at this
    exact this
  have big : b ≤ |m1 * √((n1 : ℝ) + 1)| → b ^ 2 ≤ (m1 * √((n1 : ℝ) + 1)) ^ 2 *
      (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1) := by
    intro hZ
    have hZ2 : b ^ 2 ≤ (m1 * √((n1 : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (m1 * √((n1 : ℝ) + 1))]
      exact pow_le_pow_left₀ hb.le hZ 2
    exact hZ2.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  unfold hmix
  split_ifs with hZ hm
  · -- |Z| < b
    have hD : 0 < b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2 := by
      have := sq_lt_sq' (by linarith [(abs_lt.1 hZ).1]) (abs_lt.1 hZ).2
      linarith
    have hsDp : 0 < √(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) := Real.sqrt_pos.2 hD
    have hsDsq : √(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) ^ 2 =
        b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2 := Real.sq_sqrt hD.le
    have hsq : √(((n1 : ℝ) + 1) / ((n0 : ℝ) + 1)) = √((n1 : ℝ) + 1) / √((n0 : ℝ) + 1) :=
      Real.sqrt_div hp1.le _
    rw [hsq]
    generalize hxdef : a * (m1 * √((n1 : ℝ) + 1)) / √(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) *
      (√((n1 : ℝ) + 1) / √((n0 : ℝ) + 1)) = x
    have hx2 : x ^ 2 * (√(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) ^ 2 * √((n0 : ℝ) + 1) ^ 2) =
        a ^ 2 * (m1 * √((n1 : ℝ) + 1)) ^ 2 * √((n1 : ℝ) + 1) ^ 2 := by
      rw [← hxdef]; exact x_sq_id hsDp.ne' hs0p.ne'
    have hcrit : 1 ≤ x ^ 2 → b ^ 2 ≤ (m1 * √((n1 : ℝ) + 1)) ^ 2 *
        (a ^ 2 * ((n1 : ℝ) + 1) / ((n0 : ℝ) + 1) + 1) := by
      intro hx1
      have := clip_crit hsDp hs0p hsDsq hx2 hx1
      rwa [hs0sq, hs1sq] at this
    have hsign : ∀ y : ℝ, 0 < y → 0 < a * y / √(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) *
        (√((n1 : ℝ) + 1) / √((n0 : ℝ) + 1)) := fun y hy => by positivity
    rcases le_total x (-1) with hx1 | hx1
    · rw [max_eq_left ((min_le_right _ _).trans hx1)]
      have hm1 : m1 ≤ 0 := by
        by_contra hc
        rw [not_le] at hc
        have := hsign _ (mul_pos hc hs1p)
        rw [hxdef] at this
        linarith
      have hxx : 1 ≤ x ^ 2 := by
        have := mul_le_mul (by linarith : (1 : ℝ) ≤ -x) (by linarith : (1 : ℝ) ≤ -x)
          zero_le_one (by linarith)
        rw [sq]; linarith
      exact left hm1 (hcrit hxx)
    · rcases le_total x 1 with hx2' | hx2'
      · rw [min_eq_right hx2', max_eq_right hx1]
        have ht := obj_tangent ha0 hb.le n0 n1 m0 m1 h x
        obtain ⟨hB, hσ⟩ := interior_slope (m1 := m1) ha0 hb hsDp hs0p hs1p hsDsq
        rw [hxdef, hs0sq, hs1sq] at hB
        rw [hxdef, hs1sq] at hσ
        rw [hB, hσ, mul_zero] at ht
        linarith
      · rw [min_eq_left hx2', max_eq_right (by norm_num)]
        have hm1 : 0 ≤ m1 := by
          by_contra hc
          rw [not_le] at hc
          have := hsign _ (mul_pos (neg_pos.2 hc) hs1p)
          have e : a * (-m1 * √((n1 : ℝ) + 1)) / √(b ^ 2 - (m1 * √((n1 : ℝ) + 1)) ^ 2) *
              (√((n1 : ℝ) + 1) / √((n0 : ℝ) + 1)) = -x := by
            rw [← hxdef]; ring
          rw [e] at this
          linarith
        have hxx : 1 ≤ x ^ 2 := by
          have := mul_le_mul hx2' hx2' zero_le_one (by linarith)
          rw [sq]; linarith
        exact right hm1 (hcrit hxx)
  · exact right hm (big (not_lt.1 hZ))
  · exact left (not_le.1 hm).le (big (not_lt.1 hZ))

/-- The value of the objective at `hmix` is `D_t` (`eq:f4-D`). -/
theorem obj_hmix_eq_Dval {a b : ℝ} (ha0 : 0 < a) (hb : 0 < b) (n0 n1 : ℕ) (m0 m1 : ℝ) :
    obj a b n0 n1 m0 m1 (hmix a b n0 n1 m1) = Dval a b n0 n1 m0 m1 := by
  obtain ⟨h, hh, hD, hmin⟩ := exists_obj_eq_Dval a b n0 n1 m0 m1
  exact le_antisymm ((hmix_isMin ha0 hb n0 n1 m0 m1 hh).trans hD.le)
    (hmin _ (hmix_mem a b n0 n1 m1))

end

end JointRootCert.NewF4
