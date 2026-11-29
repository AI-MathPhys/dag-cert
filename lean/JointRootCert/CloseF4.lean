/-
Closing pass for `thm:unbounded-mixture-separation` / `prop:main-mixture-separation`
(manuscript section "Acquisition-complexity separation under identical stopping").

`NewF4.lean` proves the theorem for a model in which the stop rule is *defined* by the
manuscript's formulas `eq:f4-D`, `eq:f4-B`, the policies choose between the two coordinate
experiments, and the stopping time is integrated with the lower Lebesgue integral without a
measurability proof.  This file closes the three gaps:

1. `regA_isGreatest`, `regB_isGreatest`: the formulas are the exact maximal regret of the root
   actions over the confidence ellipsoid `C_t` (strong duality; the maximum is attained).
2. `dst_eq`, `dict_policy_queries`: the policy defined as the tie-broken argmax of the score
   `Q_t(x; g)` over the full dictionary `{e₁, -e₁, a e₀, e₀}` makes the same queries as `NewF4.cnt`.
3. `measurable_tau`: the stopping time is a measurable map `Ω → ℕ∞`.
4. `unbounded_mixture_separation_exact`, `main_mixture_separation_exact`: the theorem restated
   for the dictionary policy, the exact-regret stop rule and a measurable stopping time.
-/
import JointRootCert.NewF4

namespace JointRootCert.CloseF4

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal
open JointRootCert.NewF4

noncomputable section

/-! ### 1. The exact regret over the confidence ellipsoid -/

/-- Value of root action `A` at parameter `l`: the maximum over its terminal features
`S(A) = {e₁, -e₁}`. -/
def VA (l : ℝ × ℝ) : ℝ := max l.2 (-l.2)

/-- Value of root action `B` at parameter `l`: its single terminal feature `a e₀`. -/
def VB (a : ℝ) (l : ℝ × ℝ) : ℝ := a * l.1

/-- Regret of root action `A` at parameter `l`. -/
def regretA (a : ℝ) (l : ℝ × ℝ) : ℝ := max (VA l) (VB a l) - VA l

/-- Regret of root action `B` at parameter `l`. -/
def regretB (a : ℝ) (l : ℝ × ℝ) : ℝ := max (VA l) (VB a l) - VB a l

/-- The confidence ellipsoid `C = {l : ‖l - m‖_V ≤ b}` for a diagonal `V = diag v`. -/
def ell (v m : ℝ × ℝ) (b : ℝ) : Set (ℝ × ℝ) :=
  {l | v.1 * (l.1 - m.1) ^ 2 + v.2 * (l.2 - m.2) ^ 2 ≤ b ^ 2}

/-- Exact regret of root `A` over the ellipsoid: `sup_{l ∈ C} regret(A, l)`. -/
def exRegA (a : ℝ) (v m : ℝ × ℝ) (b : ℝ) : ℝ := sSup (regretA a '' ell v m b)

/-- Exact regret of root `B` over the ellipsoid: `sup_{l ∈ C} regret(B, l)`. -/
def exRegB (a : ℝ) (v m : ℝ × ℝ) (b : ℝ) : ℝ := sSup (regretB a '' ell v m b)

lemma VA_eq (l : ℝ × ℝ) : VA l = |l.2| := (abs_eq_max_neg).symm

lemma regretA_eq (a : ℝ) (l : ℝ × ℝ) : regretA a l = max 0 (a * l.1 - |l.2|) := by
  unfold regretA VB
  rw [VA_eq]
  rcases le_total (a * l.1) |l.2| with h | h
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  · rw [max_eq_right h, max_eq_right (by linarith)]

lemma regretB_eq (a : ℝ) (l : ℝ × ℝ) : regretB a l = max 0 (|l.2| - a * l.1) := by
  unfold regretB VB
  rw [VA_eq]
  rcases le_total (a * l.1) |l.2| with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The second coordinate of the ellipsoid maximiser of `l ↦ a l₀ - k l₁`
(equivalently, minus the slope of the objective of `eq:f4-D` at `k`). -/
def sig (a b : ℝ) (n0 n1 : ℕ) (m1 k : ℝ) : ℝ :=
  m1 - b * k / (((n1 : ℝ) + 1) * √(a ^ 2 / ((n0 : ℝ) + 1) + k ^ 2 / ((n1 : ℝ) + 1)))

lemma continuous_sig {a : ℝ} (ha0 : 0 < a) (b : ℝ) (n0 n1 : ℕ) (m1 : ℝ) :
    Continuous (sig a b n0 n1 m1) := by
  have c1 : Continuous fun k : ℝ => b * k := by fun_prop
  have c2 : Continuous fun k : ℝ =>
      ((n1 : ℝ) + 1) * √(a ^ 2 / ((n0 : ℝ) + 1) + k ^ 2 / ((n1 : ℝ) + 1)) := by fun_prop
  have c3 : ∀ k : ℝ,
      ((n1 : ℝ) + 1) * √(a ^ 2 / ((n0 : ℝ) + 1) + k ^ 2 / ((n1 : ℝ) + 1)) ≠ 0 := by
    intro k
    have h1 : 0 < a ^ 2 / ((n0 : ℝ) + 1) + k ^ 2 / ((n1 : ℝ) + 1) := by positivity
    have h2 := Real.sqrt_pos.2 h1
    positivity
  exact continuous_const.sub (c1.div c2 c3)

/-- Complementary slackness at a minimiser `h` of `eq:f4-D`: `h σ(h) = |σ(h)|`.  (Monotonicity
argument: the supporting-line inequality `obj_tangent` at every other point `k` gives the sign of
`σ(k)` on each side of `h`; pass to the limit `k → h`.) -/
lemma sig_slack {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 : ℝ) {h : ℝ}
    (hh : h ∈ Set.Icc (-1 : ℝ) 1)
    (hmin : ∀ k ∈ Set.Icc (-1 : ℝ) 1, obj a b n0 n1 m0 m1 h ≤ obj a b n0 n1 m0 m1 k) :
    h * sig a b n0 n1 m1 h = |sig a b n0 n1 m1 h| := by
  have hσc := continuous_sig ha0 b n0 n1 m1
  have key : ∀ k ∈ Set.Icc (-1 : ℝ) 1, (k - h) * sig a b n0 n1 m1 k ≤ 0 := by
    intro k hk
    have h1 := obj_tangent ha0 hb n0 n1 m0 m1 h k
    have h2 := hmin k hk
    unfold sig
    linarith
  have hle : h < 1 → sig a b n0 n1 m1 h ≤ 0 := by
    intro h1
    have hcl : IsClosed {k | sig a b n0 n1 m1 k ≤ 0} := isClosed_le hσc continuous_const
    have hsub : Set.Ioc h 1 ⊆ {k | sig a b n0 n1 m1 k ≤ 0} := by
      intro k hk
      show sig a b n0 n1 m1 k ≤ 0
      have h3 := key k ⟨by linarith [hh.1, hk.1], hk.2⟩
      have hpos : 0 < k - h := by linarith [hk.1]
      by_contra hc
      have : 0 < (k - h) * sig a b n0 n1 m1 k := mul_pos hpos (not_le.1 hc)
      linarith
    have h4 := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioc h1.ne] at h4
    exact h4 ⟨le_rfl, h1.le⟩
  have hge : -1 < h → 0 ≤ sig a b n0 n1 m1 h := by
    intro h1
    have hcl : IsClosed {k | 0 ≤ sig a b n0 n1 m1 k} := isClosed_le continuous_const hσc
    have hsub : Set.Ico (-1) h ⊆ {k | 0 ≤ sig a b n0 n1 m1 k} := by
      intro k hk
      show 0 ≤ sig a b n0 n1 m1 k
      have h3 := key k ⟨hk.1, by linarith [hh.2, hk.2]⟩
      have hneg : k - h < 0 := by linarith [hk.2]
      by_contra hc
      have : 0 < (k - h) * sig a b n0 n1 m1 k := mul_pos_of_neg_of_neg hneg (not_le.1 hc)
      linarith
    have h4 := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico h1.ne] at h4
    exact h4 ⟨h1.le, le_rfl⟩
  rcases eq_or_lt_of_le hh.2 with h1 | h1
  · have h5 := hge (by rw [h1]; norm_num)
    rw [abs_of_nonneg h5]
    nth_rewrite 1 [h1]
    rw [one_mul]
  · rcases eq_or_lt_of_le hh.1 with h2 | h2
    · have h5 := hle h1
      rw [abs_of_nonpos h5]
      nth_rewrite 1 [← h2]
      ring
    · have h5 : sig a b n0 n1 m1 h = 0 := le_antisymm (hle h1) (hge h2)
      rw [h5]; simp

/-- **Exact-regret identity for root `A`** (`eq:f4-D`, strong duality).  For `a > 0`, `β ≥ 0`,
the manuscript's formula `𝓡_t(A) = max {0, D_t}` (`NewF4.regA`) is the *maximum* of the regret
of action `A` over the confidence ellipsoid `C_t = {λ : ‖λ - m_t‖_{V_t} ≤ β_t}`,
`V_t = diag(n₀+1, n₁+1)`: it is an upper bound (weak duality, `NewF4.lin_le_obj`) and it is
attained at the saddle point `λ* = m + β Σ g / ‖g‖_Σ`, `g = (a, -h*)`, `h*` a minimiser of
`eq:f4-D`. -/
theorem regA_isGreatest {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 : ℝ) :
    IsGreatest (regretA a '' ell ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b)
      (regA a b n0 n1 m0 m1) := by
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  obtain ⟨h, hh, hD, hmin⟩ := exists_obj_eq_Dval a b n0 n1 m0 m1
  constructor
  · have habs := sig_slack ha0 hb n0 n1 m0 m1 hh (fun k hk => hD ▸ hmin k hk)
    obtain ⟨N, hNdef⟩ : ∃ N, N = √(a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1)) := ⟨_, rfl⟩
    have hB0 : 0 < a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1) := by positivity
    have hNp : 0 < N := by rw [hNdef]; exact Real.sqrt_pos.2 hB0
    have hN2 : N ^ 2 = a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1) := by
      rw [hNdef]; exact Real.sq_sqrt hB0.le
    have hsig : sig a b n0 n1 m1 h = m1 - b * h / (((n1 : ℝ) + 1) * N) := by
      rw [hNdef]; rfl
    refine ⟨(m0 + b * a / (((n0 : ℝ) + 1) * N), sig a b n0 n1 m1 h), ?_, ?_⟩
    · show ((n0 : ℝ) + 1) * (m0 + b * a / (((n0 : ℝ) + 1) * N) - m0) ^ 2 +
        ((n1 : ℝ) + 1) * (sig a b n0 n1 m1 h - m1) ^ 2 ≤ b ^ 2
      rw [hsig]
      have e : ((n0 : ℝ) + 1) * (m0 + b * a / (((n0 : ℝ) + 1) * N) - m0) ^ 2 +
          ((n1 : ℝ) + 1) * (m1 - b * h / (((n1 : ℝ) + 1) * N) - m1) ^ 2 =
          b ^ 2 * (a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1)) / N ^ 2 := by
        field_simp
        ring
      rw [e, ← hN2, mul_div_assoc, div_self (by positivity), mul_one]
    · rw [regretA_eq]
      unfold regA
      congr 1
      show a * (m0 + b * a / (((n0 : ℝ) + 1) * N)) - |sig a b n0 n1 m1 h| = _
      rw [← habs, hsig, ← hD]
      unfold obj
      rw [← hNdef]
      have e : a * (m0 + b * a / (((n0 : ℝ) + 1) * N)) -
          h * (m1 - b * h / (((n1 : ℝ) + 1) * N)) =
          a * m0 - h * m1 + b * (a ^ 2 / ((n0 : ℝ) + 1) + h ^ 2 / ((n1 : ℝ) + 1)) / N := by
        field_simp
        ring
      rw [e, ← hN2]
      field_simp
  · rintro _ ⟨l, hl, rfl⟩
    rw [regretA_eq]
    unfold regA
    refine max_le_max le_rfl ?_
    rw [← hD]
    have h1 := lin_le_obj (a := a) hb n0 n1 (m0 := m0) (m1 := m1) (l0 := l.1) (l1 := l.2) h hl
    have h2 : h * l.2 ≤ |l.2| := by
      calc h * l.2 ≤ |h * l.2| := le_abs_self _
        _ = |h| * |l.2| := abs_mul _ _
        _ ≤ 1 * |l.2| := mul_le_mul_of_nonneg_right (abs_le.2 hh) (abs_nonneg _)
        _ = |l.2| := one_mul _
    linarith

/-- **Exact-regret identity for root `B`** (`eq:f4-B`).  For `β ≥ 0`, the manuscript's formula
`𝓡_t(B)` (`NewF4.regB`) is the maximum of the regret of action `B` over the confidence
ellipsoid; it is attained at `m + β Σ g / ‖g‖_Σ` with `g = (-a, s)`, `s = sign m₁`. -/
theorem regB_isGreatest {a b : ℝ} (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 : ℝ) :
    IsGreatest (regretB a '' ell ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b)
      (regB a b n0 n1 m0 m1) := by
  have hp0 : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n1 : ℝ) + 1 := by positivity
  constructor
  · obtain ⟨N, hNdef⟩ : ∃ N, N = √(1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1)) := ⟨_, rfl⟩
    have hB0 : 0 < 1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1) := by positivity
    have hNp : 0 < N := by rw [hNdef]; exact Real.sqrt_pos.2 hB0
    have hN2 : N ^ 2 = 1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1) := by
      rw [hNdef]; exact Real.sq_sqrt hB0.le
    obtain ⟨s, hs2, hsm⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ c : ℝ, 0 ≤ c → |m1 + s * c| = |m1| + c := by
      rcases le_total 0 m1 with h | h
      · refine ⟨1, by norm_num, fun c hc => ?_⟩
        rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring
      · refine ⟨-1, by norm_num, fun c hc => ?_⟩
        rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; ring
    refine ⟨(m0 - b * a / (((n0 : ℝ) + 1) * N), m1 + s * (b / (((n1 : ℝ) + 1) * N))), ?_, ?_⟩
    · show ((n0 : ℝ) + 1) * (m0 - b * a / (((n0 : ℝ) + 1) * N) - m0) ^ 2 +
        ((n1 : ℝ) + 1) * (m1 + s * (b / (((n1 : ℝ) + 1) * N)) - m1) ^ 2 ≤ b ^ 2
      have e1 : (m1 + s * (b / (((n1 : ℝ) + 1) * N)) - m1) ^ 2 =
          s ^ 2 * (b / (((n1 : ℝ) + 1) * N)) ^ 2 := by ring
      rw [e1, hs2]
      have e : ((n0 : ℝ) + 1) * (m0 - b * a / (((n0 : ℝ) + 1) * N) - m0) ^ 2 +
          ((n1 : ℝ) + 1) * (1 * (b / (((n1 : ℝ) + 1) * N)) ^ 2) =
          b ^ 2 * (1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1)) / N ^ 2 := by
        field_simp
        ring
      rw [e, ← hN2, mul_div_assoc, div_self (by positivity), mul_one]
    · rw [regretB_eq]
      unfold regB
      congr 1
      show |m1 + s * (b / (((n1 : ℝ) + 1) * N))| - a * (m0 - b * a / (((n0 : ℝ) + 1) * N)) = _
      rw [hsm _ (by positivity), ← hNdef]
      have e : |m1| + b / (((n1 : ℝ) + 1) * N) - a * (m0 - b * a / (((n0 : ℝ) + 1) * N)) =
          |m1| - a * m0 + b * (1 / ((n1 : ℝ) + 1) + a ^ 2 / ((n0 : ℝ) + 1)) / N := by
        field_simp
        ring
      rw [e, ← hN2]
      field_simp
  · rintro _ ⟨l, hl, rfl⟩
    rw [regretB_eq]
    unfold regB
    exact max_le_max le_rfl (absdiff_le_regB hb n0 n1 hl)

/-- `sup_{λ ∈ C_t} regret(A, λ) = 𝓡_t(A)` (`eq:f4-D`). -/
theorem exRegA_eq {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 : ℝ) :
    exRegA a ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b = regA a b n0 n1 m0 m1 :=
  (regA_isGreatest ha0 hb n0 n1 m0 m1).csSup_eq

/-- `sup_{λ ∈ C_t} regret(B, λ) = 𝓡_t(B)` (`eq:f4-B`). -/
theorem exRegB_eq {a b : ℝ} (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 : ℝ) :
    exRegB a ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b = regB a b n0 n1 m0 m1 :=
  (regB_isGreatest hb n0 n1 m0 m1).csSup_eq

/-- The exact stop test in words: `sup_{C_t} regret(A, ·) ≤ ε` iff *every* point of the
confidence ellipsoid gives action `A` regret at most `ε`. -/
theorem exRegA_le_iff {a b : ℝ} (ha0 : 0 < a) (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 ε : ℝ) :
    exRegA a ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b ≤ ε ↔
      ∀ l ∈ ell ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b, regretA a l ≤ ε := by
  have hG := regA_isGreatest ha0 hb n0 n1 m0 m1
  rw [exRegA_eq ha0 hb]
  constructor
  · intro h l hl
    exact (hG.2 ⟨l, hl, rfl⟩).trans h
  · intro h
    obtain ⟨l, hl, e⟩ := hG.1
    rw [← e]; exact h l hl

/-- Same for root `B`. -/
theorem exRegB_le_iff {a b : ℝ} (hb : 0 ≤ b) (n0 n1 : ℕ) (m0 m1 ε : ℝ) :
    exRegB a ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b ≤ ε ↔
      ∀ l ∈ ell ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (m0, m1) b, regretB a l ≤ ε := by
  have hG := regB_isGreatest (a := a) hb n0 n1 m0 m1
  rw [exRegB_eq hb]
  constructor
  · intro h l hl
    exact (hG.2 ⟨l, hl, rfl⟩).trans h
  · intro h
    obtain ⟨l, hl, e⟩ := hG.1
    rw [← e]; exact h l hl

/-! ### 2. The four-element dictionary policy -/

/-- The query dictionary `{e₁, -e₁, a e₀, e₀}`: the three terminal measurements and the
measurement proxy `e₀`. -/
inductive Dict
  | e1 | ne1 | ae0 | e0
  deriving DecidableEq

/-- The feature vector of a dictionary element. -/
def feat (a : ℝ) : Dict → ℝ × ℝ
  | .e1 => (0, 1)
  | .ne1 => (0, -1)
  | .ae0 => (a, 0)
  | .e0 => (1, 0)

/-- The variance-reduction score `Q(x; g) = (gᵀ Σ x)² / (1 + xᵀ Σ x)` for `Σ = diag(1/v)`. -/
def Qd (v g x : ℝ × ℝ) : ℝ :=
  (g.1 * (x.1 / v.1) + g.2 * (x.2 / v.2)) ^ 2 / (1 + (x.1 ^ 2 / v.1 + x.2 ^ 2 / v.2))

/-- Tie-breaking priority (smaller wins): coordinate `0` before coordinate `1` ("ties between
coordinates prefer `e₀`"), and `e₁` before `-e₁`. -/
def prio : Dict → ℕ
  | .e0 => 0
  | .ae0 => 1
  | .e1 => 2
  | .ne1 => 3

/-- The argmax of a score over the dictionary, ties broken by `prio`. -/
def dsel (s : Dict → ℝ) : Dict :=
  if s .ae0 ≤ s .e0 ∧ s .e1 ≤ s .e0 ∧ s .ne1 ≤ s .e0 then .e0
  else if s .e1 ≤ s .ae0 ∧ s .ne1 ≤ s .ae0 then .ae0
  else if s .ne1 ≤ s .e1 then .e1 else .ne1

/-- `dsel s` is a maximiser of `s` over the dictionary, and among the maximisers it is the one
preferred by the tie rules. -/
theorem dsel_spec (s : Dict → ℝ) :
    (∀ d, s d ≤ s (dsel s)) ∧ ∀ d, s d = s (dsel s) → prio (dsel s) ≤ prio d := by
  unfold dsel
  split_ifs with h1 h2 h3
  · obtain ⟨k1, k2, k3⟩ := h1
    refine ⟨fun d => ?_, fun d _ => Nat.zero_le _⟩
    cases d <;> linarith
  · obtain ⟨k1, k2⟩ := h2
    have k3 : s .e0 < s .ae0 := by
      by_contra hc
      rw [not_lt] at hc
      exact h1 ⟨hc, k1.trans hc, k2.trans hc⟩
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · cases d <;> linarith
    · cases d <;> first | decide | (exfalso; linarith)
  · have k1 : s .ae0 < s .e1 := by
      by_contra hc
      rw [not_lt] at hc
      exact h2 ⟨hc, h3.trans hc⟩
    have k2 : s .e0 < s .e1 := by
      by_contra hc
      rw [not_lt] at hc
      exact h1 ⟨k1.le.trans hc, hc, h3.trans hc⟩
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · cases d <;> linarith
    · cases d <;> first | decide | (exfalso; linarith)
  · rw [not_le] at h3
    have k1 : s .ae0 < s .ne1 := by
      by_contra hc
      rw [not_lt] at hc
      exact h2 ⟨h3.le.trans hc, hc⟩
    have k2 : s .e0 < s .ne1 := by
      by_contra hc
      rw [not_lt] at hc
      exact h1 ⟨k1.le.trans hc, h3.le.trans hc, hc⟩
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · cases d <;> linarith
    · cases d <;> first | decide | (exfalso; linarith)

lemma Qd_e0 (a h : ℝ) (n0 n1 : ℕ) :
    Qd ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (a, -h) (feat a .e0) = Qc a n0 := by
  simp only [Qd, feat, Qc]
  ring

lemma Qd_ae0 (a h : ℝ) (n0 n1 : ℕ) :
    Qd ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (a, -h) (feat a .ae0) = Qsc a a n0 := by
  simp only [Qd, feat, Qsc]
  ring

lemma Qd_e1 (a h : ℝ) (n0 n1 : ℕ) :
    Qd ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (a, -h) (feat a .e1) = Qc h n1 := by
  simp only [Qd, feat, Qc]
  ring

lemma Qd_ne1 (a h : ℝ) (n0 n1 : ℕ) :
    Qd ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (a, -h) (feat a .ne1) = Qc h n1 := by
  simp only [Qd, feat, Qc]
  ring

/-- At a coordinate-count state the dictionary argmax for the contrast `g = (a, -h)` is the
coordinate comparison of `NewF4.pick`: `e₀` if `Q(e₁) ≤ Q(e₀)`, else `e₁`; never `a e₀`
(strictly dominated by the proxy, `NewF4.proxy_dominates`) and never `-e₁` (tie with `e₁`). -/
lemma dsel_coord {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h : ℝ) (n0 n1 : ℕ) :
    dsel (fun d => Qd ((n0 : ℝ) + 1, (n1 : ℝ) + 1) (a, -h) (feat a d)) =
      if Qc h n1 ≤ Qc a n0 then Dict.e0 else Dict.e1 := by
  obtain ⟨hdom, heq, -⟩ := proxy_dominates ha0 ha1 ha0.ne' n0
  rw [heq] at hdom
  unfold dsel
  simp only [Qd_e0, Qd_ae0, Qd_e1, Qd_ne1]
  by_cases hc : Qc h n1 ≤ Qc a n0
  · rw [ite_eq_left hc, ite_eq_left ⟨hdom.le, hc, hc⟩]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc h'.2.1),
      ite_eq_right (fun h' => hc (h'.1.trans hdom.le)), ite_eq_left le_rfl]

/-- State of the dictionary policy: `k` = numbers of queries along each axis (positions on the
two noise tapes), `v` = diagonal of `V_t = I + ∑ x xᵀ` (all dictionary features are axis-aligned,
so `V_t` is diagonal), `r` = `∑ x y`. -/
structure DState where
  k : ℕ × ℕ
  v : ℝ × ℝ
  r : ℝ × ℝ

/-- Initial state: `V_0 = I`, no data. -/
def dinit : DState := ⟨(0, 0), (1, 1), (0, 0)⟩

/-- Whether a dictionary element lies on the axis of coordinate `1`. -/
def onAxis1 : Dict → Bool
  | .e1 => true
  | .ne1 => true
  | _ => false

/-- One query of dictionary element `d`: observe `y = xᵀθ + ξ` with `ξ` the next unused entry of
the noise tape of the axis of `x`, and update `V ← V + x xᵀ`, `r ← r + x y`. -/
def dupd (a θ0 θ1 : ℝ) (ω : Ω) (s : DState) (d : Dict) : DState :=
  if onAxis1 d then
    ⟨(s.k.1, s.k.2 + 1), (s.v.1, s.v.2 + (feat a d).2 ^ 2),
      (s.r.1, s.r.2 + (feat a d).2 * ((feat a d).2 * θ1 + ω (1, s.k.2)))⟩
  else
    ⟨(s.k.1 + 1, s.k.2), (s.v.1 + (feat a d).1 ^ 2, s.v.2),
      (s.r.1 + (feat a d).1 * ((feat a d).1 * θ0 + ω (0, s.k.1)), s.r.2)⟩

/-- The ridge mean `m_t = V_t⁻¹ r_t`. -/
def dmean (s : DState) : ℝ × ℝ := (s.r.1 / s.v.1, s.r.2 / s.v.2)

/-- The greedy acquisition step over the *full dictionary*: for the contrast `g = (a, -h)`,
`h = hrR β_t V₀₀ V₁₁ m₁` the policy's contrast rule, choose the tie-broken argmax of `Q_t(x; g)`
over `{e₁, -e₁, a e₀, e₀}`. -/
def dgreedy (a δ : ℝ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℕ) (s : DState) : Dict :=
  dsel (fun d => Qd s.v (a, -(hrR (β δ t) s.v.1 s.v.2 (dmean s).2)) (feat a d))

/-- The query made at step `t + 1`: forced exploration when `q ∣ t + 1` (`e₀` at odd multiples of
`q`, `e₁` at even multiples), otherwise the greedy dictionary argmax. -/
def dquery (a δ : ℝ) (q : ℕ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℕ) (s : DState) : Dict :=
  if q ∣ t + 1 then (if ((t + 1) / q) % 2 = 1 then .e0 else .e1) else dgreedy a δ hrR t s

/-- The state trajectory of the (indefinitely continued) dictionary policy. -/
def dst (a δ : ℝ) (q : ℕ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) : ℕ → DState
  | 0 => dinit
  | t + 1 => dupd a θ0 θ1 ω (dst a δ q hrR θ0 θ1 ω t)
      (dquery a δ q hrR t (dst a δ q hrR θ0 θ1 ω t))

/-- A contrast rule on general diagonal designs, read at a coordinate-count state
`V = diag(n₀+1, n₁+1)` (the form used by `NewF4.cnt`). -/
def toN (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ → ℕ → ℕ → ℝ → ℝ :=
  fun b n0 n1 m => hrR b ((n0 : ℝ) + 1) ((n1 : ℝ) + 1) m

/-- Singleton contrast rule: `h = sign m₁` (`1` at `m₁ = 0`). -/
def hsingR (_b _v0 _v1 m1 : ℝ) : ℝ := if 0 ≤ m1 then 1 else -1

/-- Mixture contrast rule (`eq:mixture-clip`), for a diagonal design `V = diag(v₀, v₁)`. -/
def hmixR (a b v0 v1 m1 : ℝ) : ℝ :=
  if |m1 * √v1| < b then
    max (-1) (min 1 (a * (m1 * √v1) / √(b ^ 2 - (m1 * √v1) ^ 2) * √(v1 / v0)))
  else if 0 ≤ m1 then 1 else -1

lemma toN_hsingR : toN hsingR = hsing := rfl

lemma toN_hmixR (a : ℝ) : toN (hmixR a) = hmix a := rfl

/-- On coordinate-count states `hmixR` is the minimiser of `eq:f4-D` (`NewF4.hmix_isMin`). -/
lemma hmixR_isMin {a b : ℝ} (ha0 : 0 < a) (hb : 0 < b) (n0 n1 : ℕ) (m0 m1 : ℝ) {h : ℝ}
    (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
    obj a b n0 n1 m0 m1 (hmixR a b ((n0 : ℝ) + 1) ((n1 : ℝ) + 1) m1) ≤ obj a b n0 n1 m0 m1 h :=
  hmix_isMin ha0 hb n0 n1 m0 m1 hh

/-- The dictionary state reached after `c.1` queries of `e₀` and `c.2` queries of `e₁`. -/
def dstOf (θ0 θ1 : ℝ) (ω : Ω) (c : ℕ × ℕ) : DState :=
  ⟨c, ((c.1 : ℝ) + 1, (c.2 : ℝ) + 1), ((c.1 : ℝ) * θ0 + S 0 c.1 ω, (c.2 : ℝ) * θ1 + S 1 c.2 ω)⟩

lemma dupd_e0 (a θ0 θ1 : ℝ) (ω : Ω) (c : ℕ × ℕ) :
    dupd a θ0 θ1 ω (dstOf θ0 θ1 ω c) .e0 = dstOf θ0 θ1 ω (c.1 + 1, c.2) := by
  simp only [dupd, onAxis1, feat, dstOf, Bool.false_eq_true, ite_false, DState.mk.injEq,
    Prod.mk.injEq, true_and, and_true]
  refine ⟨by push_cast; ring, ?_⟩
  unfold S
  rw [Finset.sum_range_succ]
  push_cast
  ring

lemma dupd_e1 (a θ0 θ1 : ℝ) (ω : Ω) (c : ℕ × ℕ) :
    dupd a θ0 θ1 ω (dstOf θ0 θ1 ω c) .e1 = dstOf θ0 θ1 ω (c.1, c.2 + 1) := by
  simp only [dupd, onAxis1, feat, dstOf, ite_true, DState.mk.injEq,
    Prod.mk.injEq, true_and]
  refine ⟨by push_cast; ring, ?_⟩
  unfold S
  rw [Finset.sum_range_succ]
  push_cast
  ring

lemma dgreedy_dstOf {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ)
    (θ0 θ1 : ℝ) (ω : Ω) (t : ℕ) (c : ℕ × ℕ) :
    dgreedy a δ hrR t (dstOf θ0 θ1 ω c) =
      if pick a δ (toN hrR) θ1 t c ω then Dict.e0 else Dict.e1 := by
  have h := dsel_coord ha0 ha1 (toN hrR (β δ t) c.1 c.2 (pmean θ1 c.2 (S 1 c.2 ω))) c.1 c.2
  refine h.trans ?_
  unfold pick
  by_cases hc : Qc (toN hrR (β δ t) c.1 c.2 (pmean θ1 c.2 (S 1 c.2 ω))) c.2 ≤ Qc a c.1
  · simp [hc]
  · simp [hc]

lemma dquery_dstOf {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) (t : ℕ) (c : ℕ × ℕ) :
    dquery a δ q hrR t (dstOf θ0 θ1 ω c) =
      if q ∣ t + 1 then (if ((t + 1) / q) % 2 = 1 then Dict.e0 else Dict.e1)
      else if pick a δ (toN hrR) θ1 t c ω then Dict.e0 else Dict.e1 := by
  unfold dquery
  rw [dgreedy_dstOf ha0 ha1]

/-- **The dictionary policy is the coordinate policy of `NewF4`** (manuscript: "Consequently the
policies really do use the coordinate experiment just specified").  For `0 < a < 1`, any contrast
rule, any `θ` and any noise path, the state of the policy that maximises `Q_t(x; g)` over the
full dictionary `{e₁, -e₁, a e₀, e₀}` (with the tie rules, and the forced-exploration schedule) is
at every time the coordinate-count state of `NewF4.cnt`: `V_t = diag(n₀+1, n₁+1)` and
`r_t = (n_i θ_i + S_{i,n_i})_i`, so `m_t` is `NewF4.pmean`. -/
theorem dst_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) (t : ℕ) :
    dst a δ q hrR θ0 θ1 ω t = dstOf θ0 θ1 ω (cnt a δ q (toN hrR) θ1 ω t) := by
  induction t with
  | zero => simp [dst, dinit, dstOf, cnt, S]
  | succ t ih =>
    rw [cnt_succ]
    show dupd a θ0 θ1 ω (dst a δ q hrR θ0 θ1 ω t)
      (dquery a δ q hrR t (dst a δ q hrR θ0 θ1 ω t)) = _
    rw [ih, dquery_dstOf ha0 ha1]
    unfold step
    split_ifs <;> first | exact dupd_e0 _ _ _ _ _ | exact dupd_e1 _ _ _ _ _

/-- The queries of the dictionary policy: at every step it queries `e₀` or `e₁` (never `a e₀`,
never `-e₁`), and it queries `e₀` exactly when `NewF4.cnt` increments the first count. -/
theorem dict_policy_queries {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) (t : ℕ) :
    (dquery a δ q hrR t (dst a δ q hrR θ0 θ1 ω t) = Dict.e0 ∧
        cnt a δ q (toN hrR) θ1 ω (t + 1) =
          ((cnt a δ q (toN hrR) θ1 ω t).1 + 1, (cnt a δ q (toN hrR) θ1 ω t).2)) ∨
      (dquery a δ q hrR t (dst a δ q hrR θ0 θ1 ω t) = Dict.e1 ∧
        cnt a δ q (toN hrR) θ1 ω (t + 1) =
          ((cnt a δ q (toN hrR) θ1 ω t).1, (cnt a δ q (toN hrR) θ1 ω t).2 + 1)) := by
  rw [dst_eq ha0 ha1, dquery_dstOf ha0 ha1, cnt_succ]
  unfold step
  split_ifs <;> simp

/-! ### The exact stop rule of the dictionary policy -/

/-- Root `A` is certified at time `t`: its exact regret over the confidence ellipsoid
`C_t = {λ : ‖λ - m_t‖_{V_t} ≤ β_t}` is at most `ε = a/2`. -/
def dcertA (a δ : ℝ) (q : ℕ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) : Prop :=
  exRegA a (dst a δ q hrR θ0 θ1 ω t).v (dmean (dst a δ q hrR θ0 θ1 ω t)) (β δ t) ≤ a / 2

/-- Root `B` is certified at time `t`. -/
def dcertB (a δ : ℝ) (q : ℕ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) : Prop :=
  exRegB a (dst a δ q hrR θ0 θ1 ω t).v (dmean (dst a δ q hrR θ0 θ1 ω t)) (β δ t) ≤ a / 2

open Classical in
/-- First time a predicate holds (`⊤` if never). -/
def firstTime (P : ℕ → Prop) : ℕ∞ := if h : ∃ t, P t then (Nat.find h : ℕ∞) else ⊤

/-- The stopping time of the dictionary policy under the exact root-certification stop rule. -/
def τd (a δ : ℝ) (q : ℕ) (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) : ℕ∞ :=
  firstTime (fun t => dcertA a δ q hrR θ0 θ1 t ω ∨ dcertB a δ q hrR θ0 θ1 t ω)

lemma firstTime_le_iff (P : ℕ → Prop) (n : ℕ) : firstTime P ≤ n ↔ ∃ s ≤ n, P s := by
  classical
  unfold firstTime
  split_ifs with hex
  · rw [Nat.cast_le]
    constructor
    · intro h
      exact ⟨Nat.find hex, h, Nat.find_spec hex⟩
    · rintro ⟨s, hs, hP⟩
      exact (Nat.find_min' hex hP).trans hs
  · constructor
    · intro h
      exact absurd h (by simp)
    · rintro ⟨s, -, hP⟩
      exact absurd ⟨s, hP⟩ hex

lemma enat_le_of (x y : ℕ∞) (h : ∀ n : ℕ, y ≤ n → x ≤ n) : x ≤ y := by
  induction y using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact h n le_rfl

lemma tau_le_iff (a δ : ℝ) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) (n : ℕ) :
    τ a δ q hr θ0 θ1 ω ≤ n ↔
      ∃ s ≤ n, certA a δ q hr θ0 θ1 s ω ∨ certB a δ q hr θ0 θ1 s ω := by
  constructor
  · intro h
    by_contra hne
    have h2 := lt_tau_of_forall (a := a) (δ := δ) (q := q) (hr := hr) (θ0 := θ0) (θ1 := θ1)
      (ω := ω) (t := n) (fun s hs hc => hne ⟨s, hs, hc⟩)
    exact absurd h (not_le.2 h2)
  · rintro ⟨s, hs, hc⟩
    exact (tau_le_of_cert hc).trans (by exact_mod_cast hs)

lemma tau_eq_firstTime (a δ : ℝ) (q : ℕ) (hr : ℝ → ℕ → ℕ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) :
    τ a δ q hr θ0 θ1 ω =
      firstTime (fun t => certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω) :=
  le_antisymm
    (enat_le_of _ _ fun n hn => (tau_le_iff a δ q hr θ0 θ1 ω n).2 ((firstTime_le_iff _ n).1 hn))
    (enat_le_of _ _ fun n hn => (firstTime_le_iff _ n).2 ((tau_le_iff a δ q hr θ0 θ1 ω n).1 hn))

/-- The exact-regret certificate of the dictionary policy is the formula certificate
`NewF4.certA` of the coordinate policy. -/
theorem dcertA_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) :
    dcertA a δ q hrR θ0 θ1 t ω ↔ certA a δ q (toN hrR) θ0 θ1 t ω := by
  unfold dcertA certA
  rw [dst_eq ha0 ha1]
  rw [show exRegA a (dstOf θ0 θ1 ω (cnt a δ q (toN hrR) θ1 ω t)).v
      (dmean (dstOf θ0 θ1 ω (cnt a δ q (toN hrR) θ1 ω t))) (β δ t) = _ from
    exRegA_eq ha0 (beta_pos δ t).le (cnt a δ q (toN hrR) θ1 ω t).1 (cnt a δ q (toN hrR) θ1 ω t).2
      (pmean θ0 (cnt a δ q (toN hrR) θ1 ω t).1 (S 0 (cnt a δ q (toN hrR) θ1 ω t).1 ω))
      (pmean θ1 (cnt a δ q (toN hrR) θ1 ω t).2 (S 1 (cnt a δ q (toN hrR) θ1 ω t).2 ω))]

/-- Same for root `B`. -/
theorem dcertB_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) :
    dcertB a δ q hrR θ0 θ1 t ω ↔ certB a δ q (toN hrR) θ0 θ1 t ω := by
  unfold dcertB certB
  rw [dst_eq ha0 ha1]
  rw [show exRegB a (dstOf θ0 θ1 ω (cnt a δ q (toN hrR) θ1 ω t)).v
      (dmean (dstOf θ0 θ1 ω (cnt a δ q (toN hrR) θ1 ω t))) (β δ t) = _ from
    exRegB_eq (beta_pos δ t).le (cnt a δ q (toN hrR) θ1 ω t).1 (cnt a δ q (toN hrR) θ1 ω t).2
      (pmean θ0 (cnt a δ q (toN hrR) θ1 ω t).1 (S 0 (cnt a δ q (toN hrR) θ1 ω t).1 ω))
      (pmean θ1 (cnt a δ q (toN hrR) θ1 ω t).2 (S 1 (cnt a δ q (toN hrR) θ1 ω t).2 ω))]

/-- The exact certificate, in words: root `A` is certified iff every parameter of the confidence
ellipsoid gives it regret at most `ε`. -/
theorem dcertA_iff_forall {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) :
    dcertA a δ q hrR θ0 θ1 t ω ↔
      ∀ l ∈ ell (dst a δ q hrR θ0 θ1 ω t).v (dmean (dst a δ q hrR θ0 θ1 ω t)) (β δ t),
        regretA a l ≤ a / 2 := by
  unfold dcertA
  rw [dst_eq ha0 ha1]
  exact exRegA_le_iff ha0 (beta_pos δ t).le _ _ _ _ _

/-- Same for root `B`. -/
theorem dcertB_iff_forall {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (t : ℕ) (ω : Ω) :
    dcertB a δ q hrR θ0 θ1 t ω ↔
      ∀ l ∈ ell (dst a δ q hrR θ0 θ1 ω t).v (dmean (dst a δ q hrR θ0 θ1 ω t)) (β δ t),
        regretB a l ≤ a / 2 := by
  unfold dcertB
  rw [dst_eq ha0 ha1]
  exact exRegB_le_iff (beta_pos δ t).le _ _ _ _ _

/-- The stopping time of the dictionary policy with the exact stop rule equals the stopping time
`NewF4.τ` of the coordinate policy with the formula stop rule, on every noise path. -/
theorem τd_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (θ0 θ1 : ℝ) (ω : Ω) :
    τd a δ q hrR θ0 θ1 ω = τ a δ q (toN hrR) θ0 θ1 ω := by
  rw [tau_eq_firstTime]
  unfold τd
  congr 1
  funext t
  exact propext (or_congr (dcertA_iff ha0 ha1 δ q hrR θ0 θ1 t ω)
    (dcertB_iff ha0 ha1 δ q hrR θ0 θ1 t ω))

/-! ### 3. Measurability of the stopping time -/

/-- A first-entry time of a sequence of measurable events is measurable (as a map to `ℕ∞`). -/
lemma measurable_firstTime {X : Type*} [MeasurableSpace X] (P : ℕ → X → Prop)
    (hP : ∀ t, MeasurableSet {x | P t x}) : Measurable (fun x => firstTime (fun t => P t x)) := by
  have key : ∀ n : ℕ, MeasurableSet {x | firstTime (fun t => P t x) ≤ n} := by
    intro n
    have e : {x | firstTime (fun t => P t x) ≤ n} = ⋃ s ∈ Finset.range (n + 1), {x | P s x} := by
      ext x
      simp only [Set.mem_ofPred_eq, firstTime_le_iff, Set.mem_iUnion, Finset.mem_range,
        Nat.lt_succ_iff, exists_prop]
    rw [e]
    exact Finset.measurableSet_biUnion _ fun s _ => hP s
  refine measurable_to_countable' fun y => ?_
  have e : (fun x => firstTime (fun t => P t x)) ⁻¹' {y} =
      ⋂ n : ℕ, {x | firstTime (fun t => P t x) ≤ n ↔ y ≤ n} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h n
      rw [h]
    · intro h
      exact le_antisymm (enat_le_of _ _ fun n hn => (h n).2 hn)
        (enat_le_of _ _ fun n hn => (h n).1 hn)
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hy : y ≤ n
  · simp only [hy, iff_true]
    exact key n
  · simp only [hy, iff_false]
    exact (key n).compl

lemma measurable_hsing (b : ℝ) (n0 n1 : ℕ) : Measurable (hsing b n0 n1) := by
  unfold hsing
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

lemma measurable_hmix (a b : ℝ) (n0 n1 : ℕ) : Measurable (hmix a b n0 n1) := by
  unfold hmix
  refine Measurable.ite ?_ ?_ (Measurable.ite ?_ measurable_const measurable_const)
  · exact measurableSet_lt (by fun_prop) measurable_const
  · fun_prop
  · exact measurableSet_le measurable_const measurable_id

lemma measurableSet_comp_countable {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α} (hf : Measurable f) {P : α → Ω → Prop}
    (hP : ∀ c, MeasurableSet {ω | P c ω}) : MeasurableSet {ω | P (f ω) ω} := by
  have e : {ω | P (f ω) ω} = ⋃ c, (f ⁻¹' {c} ∩ {ω | P c ω}) := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun c => (hf (measurableSet_singleton c)).inter (hP c)

section Meas
variable {a δ : ℝ} {q : ℕ} {hr : ℝ → ℕ → ℕ → ℝ → ℝ} {θ0 θ1 : ℝ}

lemma measurableSet_pick (hhr : ∀ b n0 n1, Measurable (hr b n0 n1)) (t : ℕ) (c : ℕ × ℕ) :
    MeasurableSet {ω : Ω | pick a δ hr θ1 t c ω = true} := by
  unfold pick
  simp only [decide_eq_true_eq]
  have hQ : Measurable fun g : ℝ => Qc g c.2 := by unfold Qc; fun_prop
  have hpm : Measurable fun s : ℝ => pmean θ1 c.2 s := by unfold pmean; fun_prop
  exact measurableSet_le (hQ.comp ((hhr _ _ _).comp (hpm.comp (measurable_S 1 c.2))))
    measurable_const

/-- The counts of the policy are measurable functions of the noise tapes. -/
lemma measurable_cnt (hhr : ∀ b n0 n1, Measurable (hr b n0 n1)) (t : ℕ) :
    Measurable (fun ω : Ω => cnt a δ q hr θ1 ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    refine measurable_to_countable' fun c' => ?_
    refine measurableSet_comp_countable ih
      (P := fun c ω => step q (pick a δ hr θ1 t c ω) t c = c') fun c => ?_
    have hp := measurableSet_pick (a := a) (δ := δ) (θ1 := θ1) hhr t c
    have e : {ω : Ω | step q (pick a δ hr θ1 t c ω) t c = c'} =
        ({ω : Ω | pick a δ hr θ1 t c ω = true} ∩ {_ω : Ω | step q true t c = c'}) ∪
        ({ω : Ω | pick a δ hr θ1 t c ω = true}ᶜ ∩ {_ω : Ω | step q false t c = c'}) := by
      ext ω
      by_cases hpk : pick a δ hr θ1 t c ω = true
      · simp [hpk]
      · have hpk' : pick a δ hr θ1 t c ω = false := by simpa using hpk
        simp [hpk']
    rw [e]
    exact (hp.inter (MeasurableSet.const _)).union (hp.compl.inter (MeasurableSet.const _))

lemma measurableSet_certA (ha0 : 0 < a) (hhr : ∀ b n0 n1, Measurable (hr b n0 n1)) (t : ℕ) :
    MeasurableSet {ω : Ω | certA a δ q hr θ0 θ1 t ω} := by
  unfold certA
  refine measurableSet_comp_countable (measurable_cnt (a := a) (δ := δ) (q := q) (θ1 := θ1) hhr t)
    (P := fun c ω => regA a (β δ t) c.1 c.2 (pmean θ0 c.1 (S 0 c.1 ω))
      (pmean θ1 c.2 (S 1 c.2 ω)) ≤ a / 2) fun c => ?_
  have e : ∀ m0 m1 : ℝ, regA a (β δ t) c.1 c.2 m0 m1 =
      max 0 (obj a (β δ t) c.1 c.2 m0 m1 (hmix a (β δ t) c.1 c.2 m1)) := fun m0 m1 => by
    unfold regA
    rw [obj_hmix_eq_Dval ha0 (beta_pos δ t)]
  simp only [e]
  have hM0 : Measurable fun ω : Ω => pmean θ0 c.1 (S 0 c.1 ω) := by
    have : Measurable fun s : ℝ => pmean θ0 c.1 s := by unfold pmean; fun_prop
    exact this.comp (measurable_S 0 c.1)
  have hM1 : Measurable fun ω : Ω => pmean θ1 c.2 (S 1 c.2 ω) := by
    have : Measurable fun s : ℝ => pmean θ1 c.2 s := by unfold pmean; fun_prop
    exact this.comp (measurable_S 1 c.2)
  have hc : Continuous fun p : ℝ × ℝ × ℝ => obj a (β δ t) c.1 c.2 p.1 p.2.1 p.2.2 := by
    unfold obj
    fun_prop
  have hobj := hc.measurable.comp
    (hM0.prodMk (hM1.prodMk ((measurable_hmix a (β δ t) c.1 c.2).comp hM1)))
  exact measurableSet_le (measurable_const.max hobj) measurable_const

lemma measurableSet_certB (hhr : ∀ b n0 n1, Measurable (hr b n0 n1)) (t : ℕ) :
    MeasurableSet {ω : Ω | certB a δ q hr θ0 θ1 t ω} := by
  unfold certB
  refine measurableSet_comp_countable (measurable_cnt (a := a) (δ := δ) (q := q) (θ1 := θ1) hhr t)
    (P := fun c ω => regB a (β δ t) c.1 c.2 (pmean θ0 c.1 (S 0 c.1 ω))
      (pmean θ1 c.2 (S 1 c.2 ω)) ≤ a / 2) fun c => ?_
  have hM0 : Measurable fun ω : Ω => pmean θ0 c.1 (S 0 c.1 ω) := by
    have : Measurable fun s : ℝ => pmean θ0 c.1 s := by unfold pmean; fun_prop
    exact this.comp (measurable_S 0 c.1)
  have hM1 : Measurable fun ω : Ω => pmean θ1 c.2 (S 1 c.2 ω) := by
    have : Measurable fun s : ℝ => pmean θ1 c.2 s := by unfold pmean; fun_prop
    exact this.comp (measurable_S 1 c.2)
  have hmeas : Measurable fun ω : Ω => regB a (β δ t) c.1 c.2 (pmean θ0 c.1 (S 0 c.1 ω))
      (pmean θ1 c.2 (S 1 c.2 ω)) := by
    unfold regB
    exact measurable_const.max (((continuous_abs.measurable.comp hM1).sub
      (hM0.const_mul a)).add measurable_const)
  exact measurableSet_le hmeas measurable_const

/-- **Measurability of the stopping time.**  For `a > 0` and a contrast rule that is measurable
in the mean, the stopping time `NewF4.τ` is a measurable map `Ω → ℕ∞` on the product space of
the noise tapes; hence `∫⁻ τ dμ` in the `NewF4` theorems is the expectation `E τ`. -/
theorem measurable_tau (ha0 : 0 < a) (hhr : ∀ b n0 n1, Measurable (hr b n0 n1)) :
    Measurable (τ a δ q hr θ0 θ1) := by
  have e : τ a δ q hr θ0 θ1 =
      fun ω => firstTime (fun t => certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω) :=
    funext fun ω => tau_eq_firstTime a δ q hr θ0 θ1 ω
  rw [e]
  exact measurable_firstTime (fun t ω => certA a δ q hr θ0 θ1 t ω ∨ certB a δ q hr θ0 θ1 t ω)
    fun t => (measurableSet_certA ha0 hhr t).union (measurableSet_certB hhr t)

end Meas

/-- The two policies of the manuscript have measurable stopping times. -/
theorem measurable_tau_mix {a : ℝ} (ha0 : 0 < a) (δ : ℝ) (q : ℕ) (θ0 θ1 : ℝ) :
    Measurable (τ a δ q (hmix a) θ0 θ1) :=
  measurable_tau ha0 fun b n0 n1 => measurable_hmix a b n0 n1

theorem measurable_tau_sing {a : ℝ} (ha0 : 0 < a) (δ : ℝ) (q : ℕ) (θ0 θ1 : ℝ) :
    Measurable (τ a δ q hsing θ0 θ1) :=
  measurable_tau ha0 fun b n0 n1 => measurable_hsing b n0 n1

/-- The dictionary policy with the exact stop rule has a measurable stopping time (for a contrast
rule measurable in the mean on coordinate-count states). -/
theorem measurable_τd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (δ : ℝ) (q : ℕ)
    (hrR : ℝ → ℝ → ℝ → ℝ → ℝ) (hhr : ∀ b n0 n1, Measurable (toN hrR b n0 n1)) (θ0 θ1 : ℝ) :
    Measurable (τd a δ q hrR θ0 θ1) := by
  have e : τd a δ q hrR θ0 θ1 = τ a δ q (toN hrR) θ0 θ1 :=
    funext fun ω => τd_eq ha0 ha1 δ q hrR θ0 θ1 ω
  rw [e]
  exact measurable_tau ha0 hhr

/-! ### 4. The separation theorem for the dictionary policy and the exact stop rule -/

lemma inv_nat_lt_one {R : ℕ} (hR : 2 ≤ R) : (0 : ℝ) < 1 / (R : ℝ) ∧ 1 / (R : ℝ) < 1 := by
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- **Theorem `thm:unbounded-mixture-separation`, as the manuscript describes the experiment.**
Fix `0 < δ < 1`.  The two policies are the *dictionary* policies `dst` (tie-broken argmax of
`Q_t(x; g)` over `{e₁, -e₁, a e₀, e₀}`, common forced-exploration schedule) with the mixture
contrast `hmixR a` and the singleton contrast `hsingR`, `a = 1/R`; both stop by the *exact* rule
`dcertA ∨ dcertB` (the regret of a root action over the confidence ellipsoid `C_t` is at most
`ε = a/2`, see `dcertA_iff_forall`), with stopping time `τd`.  Then:

0. the stopping times are measurable maps `Ω → ℕ∞`, so `∫⁻ τd dμ` is the expectation `E τ`;
1. both policies are uniformly `δ`-correct on the unit ball (the probability that some root
   action is ever certified while its true regret exceeds `ε` is at most `δ`);
2. both have finite mean stopping time, bounded uniformly over the ball;
3. at `θ = 0` there are `C_δ < ∞`, `C'_δ > 0`, `c_δ > 0`, `H_δ` depending only on `δ` with, for
   all `R, q ≥ 2`, `H = min R q`: `E₀ τ_mix ≤ C_δ`, `E₀ τ_sing ≤ C'_δ H log(eH)`, and if
   `H ≥ H_δ`, `P₀(τ_sing > ⌊H log H⌋) ≥ 1 - δ` and `E₀ τ_sing ≥ c_δ H log(eH)`.

Derived from `NewF4.unbounded_mixture_separation` through `τd_eq` (which combines `dst_eq`, the
dictionary policy is the coordinate policy, with `exRegA_eq`/`exRegB_eq`, the formulas
`eq:f4-D`/`eq:f4-B` are the exact regrets) and `measurable_tau`.  This closes the three clauses
the first pass left open: exact stop rule, four-element dictionary, measurable stopping time. -/
theorem unbounded_mixture_separation_exact {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (∀ R q : ℕ, 2 ≤ R → ∀ θ0 θ1 : ℝ,
      Measurable (τd (1 / (R : ℝ)) δ q (hmixR (1 / (R : ℝ))) θ0 θ1) ∧
      Measurable (τd (1 / (R : ℝ)) δ q hsingR θ0 θ1)) ∧
    (∀ R q : ℕ, 2 ≤ R → 2 ≤ q → ∀ θ0 θ1 : ℝ, θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
      ∀ hrR ∈ ({hmixR (1 / (R : ℝ)), hsingR} : Set (ℝ → ℝ → ℝ → ℝ → ℝ)),
        μ {ω | ∃ t, (dcertA (1 / (R : ℝ)) δ q hrR θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < regretA (1 / (R : ℝ)) (θ0, θ1)) ∨
            (dcertB (1 / (R : ℝ)) δ q hrR θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < regretB (1 / (R : ℝ)) (θ0, θ1))} ≤ ENNReal.ofReal δ) ∧
    (∀ R q : ℕ, 2 ≤ R → 2 ≤ q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ0 θ1 : ℝ, θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
      ∫⁻ ω, (τd (1 / (R : ℝ)) δ q (hmixR (1 / (R : ℝ))) θ0 θ1 ω : ℝ≥0∞) ∂μ ≤ C ∧
      ∫⁻ ω, (τd (1 / (R : ℝ)) δ q hsingR θ0 θ1 ω : ℝ≥0∞) ∂μ ≤ C) ∧
    ∃ (Cδ : ℝ≥0∞) (C' c : ℝ) (Hδ : ℕ), Cδ < ⊤ ∧ 0 < C' ∧ 0 < c ∧
      ∀ R q : ℕ, 2 ≤ R → 2 ≤ q →
        ∫⁻ ω, (τd (1 / (R : ℝ)) δ q (hmixR (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ≤ Cδ ∧
        ∫⁻ ω, (τd (1 / (R : ℝ)) δ q hsingR 0 0 ω : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal (C' * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ∧
        (Hδ ≤ min R q →
          ENNReal.ofReal (1 - δ) ≤
            μ {ω | ((⌊((min R q : ℕ) : ℝ) * Real.log ((min R q : ℕ) : ℝ)⌋₊ : ℕ) : ℕ∞) <
              τd (1 / (R : ℝ)) δ q hsingR 0 0 ω} ∧
          ENNReal.ofReal (c * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ≤
            ∫⁻ ω, (τd (1 / (R : ℝ)) δ q hsingR 0 0 ω : ℝ≥0∞) ∂μ) := by
  obtain ⟨A1, A2, Cδ, C', c, Hδ, hC, hC', hc, A3⟩ := unbounded_mixture_separation h0 h1
  refine ⟨?_, ?_, ?_, Cδ, C', c, Hδ, hC, hC', hc, ?_⟩
  · intro R q hR θ0 θ1
    obtain ⟨ha0, ha1⟩ := inv_nat_lt_one hR
    exact ⟨measurable_τd ha0 ha1 δ q (hmixR (1 / (R : ℝ)))
        (fun b n0 n1 => measurable_hmix (1 / (R : ℝ)) b n0 n1) θ0 θ1,
      measurable_τd ha0 ha1 δ q hsingR (fun b n0 n1 => measurable_hsing b n0 n1) θ0 θ1⟩
  · intro R q hR hq θ0 θ1 hθ hrR hmem
    obtain ⟨ha0, ha1⟩ := inv_nat_lt_one hR
    have hmem' : toN hrR ∈ ({hmix (1 / (R : ℝ)), hsing} : Set (ℝ → ℕ → ℕ → ℝ → ℝ)) := by
      rcases Set.mem_insert_iff.1 hmem with h | h
      · rw [h]; exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.1 h]; exact Set.mem_insert_of_mem _ rfl
    have key : ∀ ω : Ω,
        (∃ t, (dcertA (1 / (R : ℝ)) δ q hrR θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < regretA (1 / (R : ℝ)) (θ0, θ1)) ∨
            (dcertB (1 / (R : ℝ)) δ q hrR θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < regretB (1 / (R : ℝ)) (θ0, θ1))) ↔
        (∃ t, (certA (1 / (R : ℝ)) δ q (toN hrR) θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < max 0 (1 / (R : ℝ) * θ0 - |θ1|)) ∨
            (certB (1 / (R : ℝ)) δ q (toN hrR) θ0 θ1 t ω ∧
              1 / (R : ℝ) / 2 < max 0 (|θ1| - 1 / (R : ℝ) * θ0))) := fun ω =>
      exists_congr fun t => or_congr
        (and_congr (dcertA_iff ha0 ha1 δ q hrR θ0 θ1 t ω) (by rw [regretA_eq]))
        (and_congr (dcertB_iff ha0 ha1 δ q hrR θ0 θ1 t ω) (by rw [regretB_eq]))
    exact (measure_mono fun ω hω => (key ω).1 hω).trans
      (A1 R q hR hq θ0 θ1 hθ (toN hrR) hmem')
  · intro R q hR hq
    obtain ⟨ha0, ha1⟩ := inv_nat_lt_one hR
    obtain ⟨C, hCt, hCb⟩ := A2 R q hR hq
    refine ⟨C, hCt, fun θ0 θ1 hθ => ?_⟩
    simpa only [τd_eq ha0 ha1, toN_hmixR, toN_hsingR] using hCb θ0 θ1 hθ
  · intro R q hR hq
    obtain ⟨ha0, ha1⟩ := inv_nat_lt_one hR
    simpa only [τd_eq ha0 ha1, toN_hmixR, toN_hsingR] using A3 R q hR hq

/-- **Proposition `prop:main-mixture-separation`** (main text), for the same exact objects as
`unbounded_mixture_separation_exact`: the two-dimensional bounded-feature unit-noise Gaussian
family with the measurement proxy, tolerance `ε_R = 1/(2R)`, common alternating forced
exploration of period `q`; the dictionary mixture and singleton policies with the common exact
ellipsoidal stop are uniformly `δ`-correct on the unit ball, and at `θ = 0`, with `H = min R q`,
`E₀ τ_mix = O_δ(1)` (for all `R, q ≥ 2`) and `E₀ τ_sing = Θ_δ(H log(eH))` (two-sided for
`H ≥ H_δ`; the upper bound for all `R, q ≥ 2`); both expectations are integrals of measurable
functions.  Direct consequence of `unbounded_mixture_separation_exact`. -/
theorem main_mixture_separation_exact {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ (Cδ : ℝ≥0∞) (C' c : ℝ) (Hδ : ℕ), Cδ < ⊤ ∧ 0 < C' ∧ 0 < c ∧
      ∀ R q : ℕ, 2 ≤ R → 2 ≤ q →
        (∀ θ0 θ1 : ℝ, θ0 ^ 2 + θ1 ^ 2 ≤ 1 →
          ∀ hrR ∈ ({hmixR (1 / (R : ℝ)), hsingR} : Set (ℝ → ℝ → ℝ → ℝ → ℝ)),
            Measurable (τd (1 / (R : ℝ)) δ q hrR θ0 θ1) ∧
            μ {ω | ∃ t, (dcertA (1 / (R : ℝ)) δ q hrR θ0 θ1 t ω ∧
                  1 / (R : ℝ) / 2 < regretA (1 / (R : ℝ)) (θ0, θ1)) ∨
                (dcertB (1 / (R : ℝ)) δ q hrR θ0 θ1 t ω ∧
                  1 / (R : ℝ) / 2 < regretB (1 / (R : ℝ)) (θ0, θ1))} ≤ ENNReal.ofReal δ) ∧
        ∫⁻ ω, (τd (1 / (R : ℝ)) δ q (hmixR (1 / (R : ℝ))) 0 0 ω : ℝ≥0∞) ∂μ ≤ Cδ ∧
        ∫⁻ ω, (τd (1 / (R : ℝ)) δ q hsingR 0 0 ω : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal (C' * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ∧
        (Hδ ≤ min R q →
          ENNReal.ofReal (c * ((min R q : ℕ) * Real.log (Real.exp 1 * (min R q : ℕ)))) ≤
            ∫⁻ ω, (τd (1 / (R : ℝ)) δ q hsingR 0 0 ω : ℝ≥0∞) ∂μ) := by
  obtain ⟨B0, B1, -, Cδ, C', c, Hδ, hC, hC', hc, B3⟩ := unbounded_mixture_separation_exact h0 h1
  refine ⟨Cδ, C', c, Hδ, hC, hC', hc, fun R q hR hq => ⟨?_, (B3 R q hR hq).1, (B3 R q hR hq).2.1,
    fun hH => ((B3 R q hR hq).2.2 hH).2⟩⟩
  intro θ0 θ1 hθ hrR hmem
  refine ⟨?_, B1 R q hR hq θ0 θ1 hθ hrR hmem⟩
  rcases Set.mem_insert_iff.1 hmem with h | h
  · rw [h]; exact (B0 R q hR θ0 θ1).1
  · rw [Set.mem_singleton_iff.1 h]; exact (B0 R q hR θ0 θ1).2

end

end JointRootCert.CloseF4
