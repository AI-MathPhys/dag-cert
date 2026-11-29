/-
Persistent-record policy (`thm:c12-*`) and the restarted epoch policy (`thm:c13-*`) of the
section "Statistical Validity and Model Misspecification".

Model.  The coordinate precision routine `Estimate(i, r, η)` is abstract: a run of the policy is
driven by a table `ℓ u : Fin K → ℕ → ℝ`, where `[ℓ i m, u i m]` is the interval returned by the
call for terminal `i` at (inner) round `m` (arbitrary when that call is not reached).  The policy
itself (endpoint records, least-index maximiser, pool scan plus fallback, archiving) is the
deterministic recursion `stAt`/`dec` below.  The probabilistic results take the manuscript's
conditional guarantees for `Estimate` (coverage `lem:c11-single-safety`, cost
`thm:c11-single-cost`) as hypotheses in their averaged form.
-/
import Mathlib

namespace JointRootCert.NewC12

open Finset MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

/-! ## The deterministic policy -/

/-- The precision schedule `r_m = 2^{-m}/16` of `eq:c12-schedule` / `eq:c13-budgets`. -/
def rad (m : ℕ) : ℝ := (1 / 2) ^ m / 16

lemma rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

lemma rad_succ (m : ℕ) : rad (m + 1) = rad m / 2 := by unfold rad; rw [pow_succ]; ring

lemma rad_zero : rad 0 = 1 / 16 := by simp [rad]

lemma rad_anti {m n : ℕ} (h : m ≤ n) : rad n ≤ rad m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [rad_succ]; linarith [rad_pos ‹ℕ›]

lemma rad_le_sixteenth (m : ℕ) : rad m ≤ 1 / 16 := by
  have := rad_anti (Nat.zero_le m); rwa [rad_zero] at this

/-- The known support family: nonempty proper retained sets `S a ⊂ [K]`, a fallback map `f` with
`i ∈ S (f i)` (so the supports cover), and the declared fully-checked pool `𝒜₀`. -/
structure Family (K : ℕ) (α : Type*) where
  S : α → Finset (Fin K)
  nonempty : ∀ a, (S a).Nonempty
  proper : ∀ a, (S a)ᶜ.Nonempty
  f : Fin K → α
  hf : ∀ i, i ∈ S (f i)
  pool : Finset α

/-- Policy state: persistent endpoint records and the active set. -/
structure St (K : ℕ) where
  L : Fin K → ℝ
  U : Fin K → ℝ
  A : Finset (Fin K)

variable {K : ℕ} [NeZero K] {α : Type*}

/-- Initial records `L = 0`, `U = 1`, everything active. -/
def init : St K := ⟨fun _ => 0, fun _ => 1, univ⟩

/-- Step 1 of a round: every active terminal is measured and its records are updated by
`eq:c12-records`. -/
def meas (ℓ u : Fin K → ℝ) (s : St K) : St K :=
  ⟨fun i => if i ∈ s.A then max (s.L i) (ℓ i) else s.L i,
   fun i => if i ∈ s.A then min (s.U i) (u i) else s.U i, s.A⟩

/-- `b = max_i L_i`. -/
def bval (s : St K) : ℝ := univ.sup' univ_nonempty s.L

lemma le_bval (s : St K) (i : Fin K) : s.L i ≤ bval s := le_sup' s.L (mem_univ i)

lemma argmax_nonempty (s : St K) : (univ.filter (fun i => s.L i = bval s)).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty s.L
  exact ⟨i, by simp [bval, hi]⟩

/-- The least index attaining `b`. -/
def wit (s : St K) : Fin K := (univ.filter (fun i => s.L i = bval s)).min' (argmax_nonempty s)

lemma L_wit (s : St K) : s.L (wit s) = bval s := by
  have := min'_mem _ (argmax_nonempty s)
  simpa [wit] using this

/-- The action test `eq:c12-action-test` / `eq:c13-test`:
`max_{z ∉ S_a} U_z ≤ ε + max_{y ∈ S_a} L_y` (see `passes_iff_sup`). -/
def Passes (F : Family K α) (ε : ℝ) (s : St K) (a : α) : Prop :=
  ∀ z, z ∉ F.S a → ∃ y ∈ F.S a, s.U z ≤ ε + s.L y

/-- `Passes` is literally the displayed inequality between the two maxima. -/
lemma passes_iff_sup (F : Family K α) (ε : ℝ) (s : St K) (a : α) :
    Passes F ε s a ↔
      (F.S a)ᶜ.sup' (F.proper a) s.U ≤ ε + (F.S a).sup' (F.nonempty a) s.L := by
  constructor
  · intro h
    refine sup'_le _ _ fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := h z (by simpa using hz)
    linarith [le_sup' s.L hy]
  · intro h z hz
    obtain ⟨y, hy, hyeq⟩ := exists_mem_eq_sup' (F.nonempty a) s.L
    refine ⟨y, hy, ?_⟩
    have := le_sup' s.U (show z ∈ (F.S a)ᶜ by simpa using hz)
    linarith

/-- Step 2: some scanned action (the whole pool and the fallback `f(w)`) passes. -/
def Returns (F : Family K α) (ε : ℝ) (s : St K) : Prop :=
  (∃ a ∈ F.pool, Passes F ε s a) ∨ Passes F ε s (F.f (wit s))

/-- Step 3: archive every active terminal with `U_i ≤ b + ε/2` (`eq:c12-archive`). -/
def archive (ε : ℝ) (s : St K) : St K :=
  ⟨s.L, s.U, s.A.filter (fun i => ¬ s.U i ≤ bval s + ε / 2)⟩

/-- State at the start of round `m` (if no return has occurred before). -/
def stAt (ε : ℝ) (ℓ u : Fin K → ℕ → ℝ) : ℕ → St K
  | 0 => init
  | m + 1 => archive ε (meas (fun i => ℓ i m) (fun i => u i m) (stAt ε ℓ u m))

/-- Decision state of round `m`: the records after the round's calls. -/
def dec (ε : ℝ) (ℓ u : Fin K → ℕ → ℝ) (m : ℕ) : St K :=
  meas (fun i => ℓ i m) (fun i => u i m) (stAt ε ℓ u m)

/-- No return in rounds `< m`, i.e. round `m` is reached. -/
def NoRet (F : Family K α) (ε : ℝ) (ℓ u : Fin K → ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ m' < m, ¬ Returns F ε (dec ε ℓ u m')

/-- Call `(i, m)` is entered: round `m` is reached and `i` is still active. -/
def Queried (F : Family K α) (ε : ℝ) (ℓ u : Fin K → ℕ → ℝ) (i : Fin K) (m : ℕ) : Prop :=
  NoRet F ε ℓ u m ∧ i ∈ (stAt ε ℓ u m).A

/-- The interval of call `(i, m)` covers the mean. -/
def Covers (θ : Fin K → ℝ) (ℓ u : Fin K → ℕ → ℝ) (i : Fin K) (m : ℕ) : Prop :=
  ℓ i m ≤ θ i ∧ θ i ≤ u i m

/-- The coverage event `𝒢` for horizon `h`: every entered call of rounds `≤ h` covers. -/
def Good (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (ℓ u : Fin K → ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ i m, m ≤ h → Queried F ε ℓ u i m → Covers θ ℓ u i m

/-- An action is `ε`-correct: `max_{z ∉ S_a} θ_z ≤ ε + max_{y ∈ S_a} θ_y`. -/
def Correct (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (a : α) : Prop :=
  ∀ z, z ∉ F.S a → ∃ y ∈ F.S a, θ z ≤ ε + θ y

section det

variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (ℓ u : Fin K → ℕ → ℝ)

@[simp] lemma dec_A (m : ℕ) : (dec ε ℓ u m).A = (stAt ε ℓ u m).A := rfl

lemma stAt_succ_L (m : ℕ) : (stAt ε ℓ u (m + 1)).L = (dec ε ℓ u m).L := rfl
lemma stAt_succ_U (m : ℕ) : (stAt ε ℓ u (m + 1)).U = (dec ε ℓ u m).U := rfl

lemma stAt_succ_A (m : ℕ) : (stAt ε ℓ u (m + 1)).A =
    (stAt ε ℓ u m).A.filter (fun i => ¬ (dec ε ℓ u m).U i ≤ bval (dec ε ℓ u m) + ε / 2) := rfl

lemma stAt_A_anti {m n : ℕ} (h : m ≤ n) : (stAt ε ℓ u n).A ⊆ (stAt ε ℓ u m).A := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx
    rw [stAt_succ_A] at hx
    exact ih (mem_filter.1 hx).1

lemma NoRet.mono {m n : ℕ} (h : m ≤ n) (hn : NoRet F ε ℓ u n) : NoRet F ε ℓ u m :=
  fun m' hm' => hn m' (lt_of_lt_of_le hm' h)

lemma dec_L_ge (m : ℕ) (i : Fin K) : (stAt ε ℓ u m).L i ≤ (dec ε ℓ u m).L i := by
  simp only [dec, meas]; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma dec_U_le (m : ℕ) (i : Fin K) : (dec ε ℓ u m).U i ≤ (stAt ε ℓ u m).U i := by
  simp only [dec, meas]; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma bval_mono_of_le {s t : St K} (h : ∀ i, s.L i ≤ t.L i) : bval s ≤ bval t :=
  sup'_le _ _ fun i _ => (h i).trans (le_bval t i)

/-- `b` is nondecreasing across a round. -/
lemma bval_dec_succ (m : ℕ) : bval (dec ε ℓ u m) ≤ bval (dec ε ℓ u (m + 1)) :=
  bval_mono_of_le fun i => by
    have := dec_L_ge ε ℓ u (m + 1) i
    rwa [stAt_succ_L] at this

/-- Archived terminals keep `U_i ≤ b + ε/2` at every later decision. -/
lemma archived_bound (m : ℕ) (i : Fin K) (hi : i ∉ (stAt ε ℓ u m).A) :
    (dec ε ℓ u m).U i ≤ bval (dec ε ℓ u m) + ε / 2 := by
  induction m with
  | zero => exact absurd (by simp [stAt, init]) hi
  | succ m ih =>
    have hU : (dec ε ℓ u (m + 1)).U i ≤ (dec ε ℓ u m).U i := by
      have := dec_U_le ε ℓ u (m + 1) i
      rwa [stAt_succ_U] at this
    have hb := bval_dec_succ ε ℓ u m
    by_cases him : i ∈ (stAt ε ℓ u m).A
    · rw [stAt_succ_A, mem_filter, not_and, not_not] at hi
      linarith [hi him]
    · linarith [ih him]

/-- Active terminals have `U_i ≤ u_i` and `ℓ_i ≤ L_i` right after their call. -/
lemma active_bounds (m : ℕ) (i : Fin K) (hi : i ∈ (stAt ε ℓ u m).A) :
    (dec ε ℓ u m).U i ≤ u i m ∧ ℓ i m ≤ (dec ε ℓ u m).L i := by
  simp only [dec, meas, if_pos hi]
  exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- On the coverage event the persistent records cover at every reached decision round
(`thm:c12-safe`, the max/min-of-valid-endpoints step). -/
lemma records_cover (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (m : ℕ) (hnr : NoRet F ε ℓ u m)
    (hcov : ∀ i m', m' ≤ m → Queried F ε ℓ u i m' → Covers θ ℓ u i m') (i : Fin K) :
    (dec ε ℓ u m).L i ≤ θ i ∧ θ i ≤ (dec ε ℓ u m).U i := by
  induction m with
  | zero =>
    have hc := hcov i 0 le_rfl ⟨hnr, by simp [stAt, init]⟩
    simp only [dec, meas, stAt, init, mem_univ, if_true]
    exact ⟨max_le (hθ i).1 hc.1, le_min (hθ i).2 hc.2⟩
  | succ m ih =>
    have ih' := ih (hnr.mono F ε ℓ u (Nat.le_succ m))
      (fun i m' hm' => hcov i m' (hm'.trans (Nat.le_succ m)))
    by_cases hi : i ∈ (stAt ε ℓ u (m + 1)).A
    · have hc := hcov i (m + 1) le_rfl ⟨hnr, hi⟩
      simp only [dec, meas, if_pos hi]
      rw [stAt_succ_L, stAt_succ_U]
      exact ⟨max_le ih'.1 hc.1, le_min ih'.2 hc.2⟩
    · simp only [dec, meas, if_neg hi]
      rw [stAt_succ_L, stAt_succ_U]
      exact ih'

/-- The deterministic implication of `thm:c12-safe`: with covering records, every action passing
the test (any action of the family, whatever the selection rule) is `ε`-correct. -/
lemma passes_correct {s : St K} (hs : ∀ i, s.L i ≤ θ i ∧ θ i ≤ s.U i) {a : α}
    (hp : Passes F ε s a) : Correct F ε θ a := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := hp z hz
  exact ⟨y, hy, by linarith [(hs z).2, (hs y).1]⟩

/-- **`thm:c12-safe`, deterministic part.**  On the coverage event, at every reached decision
round all endpoint records cover and every passing action is `ε`-correct. -/
theorem safe_on_good (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {h : ℕ} (hG : Good F ε θ ℓ u h)
    {m : ℕ} (hm : m ≤ h) (hnr : NoRet F ε ℓ u m) :
    (∀ i, (dec ε ℓ u m).L i ≤ θ i ∧ θ i ≤ (dec ε ℓ u m).U i) ∧
      ∀ a, Passes F ε (dec ε ℓ u m) a → Correct F ε θ a := by
  have hrec := records_cover F ε θ ℓ u hθ m hnr (fun i m' hm' => hG i m' (hm'.trans hm))
  exact ⟨hrec, fun a hp => passes_correct F ε θ hrec hp⟩

/-- Width of the returned intervals: `u - ℓ ≤ 2 r_m`. -/
def Width (ℓ u : Fin K → ℕ → ℝ) : Prop := ∀ i m, u i m - ℓ i m ≤ 2 * rad m

variable {ℓ u}

/-- The pathwise fallback argument of `thm:c12-finite`: once `2 r_m ≤ ε` the fallback `f(w)`
passes, irrespective of coverage or crossed records. -/
lemma fallback_passes (hε : 0 ≤ ε) (hw : Width ℓ u) {m : ℕ} (hr : 2 * rad m ≤ ε) :
    Passes F ε (dec ε ℓ u m) (F.f (wit (dec ε ℓ u m))) := by
  intro z _
  refine ⟨wit (dec ε ℓ u m), F.hf _, ?_⟩
  rw [L_wit]
  by_cases hz : z ∈ (stAt ε ℓ u m).A
  · have := active_bounds ε ℓ u m z hz
    have := le_bval (dec ε ℓ u m) z
    have := hw z m
    linarith
  · have := archived_bound ε ℓ u m z hz
    linarith

end det

/-! ## Thresholds -/

/-- `min {m ≥ 0 : r_m ≤ g/8}` (0 if the set is empty, i.e. `g ≤ 0`). -/
def kIdx (g : ℝ) : ℕ := by
  classical exact if h : ∃ m, rad m ≤ g / 8 then Nat.find h else 0

lemma exists_rad_le {x : ℝ} (hx : 0 < x) : ∃ m, rad m ≤ x := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, ?_⟩
  unfold rad
  have : (0 : ℝ) < (1 / 2) ^ m := by positivity
  linarith

lemma rad_kIdx_le {g : ℝ} (hg : 0 < g) : rad (kIdx g) ≤ g / 8 := by
  classical
  have h : ∃ m, rad m ≤ g / 8 := exists_rad_le (by linarith)
  simp only [kIdx, dif_pos h]
  exact Nat.find_spec h

lemma kIdx_le {g : ℝ} {m : ℕ} (hm : rad m ≤ g / 8) : kIdx g ≤ m := by
  classical
  have h : ∃ m, rad m ≤ g / 8 := ⟨m, hm⟩
  simp only [kIdx, dif_pos h]
  exact Nat.find_min' h hm

lemma kIdx_anti {g g' : ℝ} (hg : 0 < g) (h : g ≤ g') : kIdx g' ≤ kIdx g :=
  kIdx_le (by linarith [rad_kIdx_le hg])

/-- Minimality: `r_{k} ≥ g/16` (including `k = 0`, where it uses `g ≤ 1`). -/
lemma rad_kIdx_ge {g : ℝ} (hg1 : g ≤ 1) : g / 16 ≤ rad (kIdx g) := by
  classical
  by_cases h : ∃ m, rad m ≤ g / 8
  · rcases Nat.eq_zero_or_pos (kIdx g) with h0 | hpos
    · rw [h0, rad_zero]; linarith
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hlt : ¬ rad j ≤ g / 8 := by
        intro hc
        have := kIdx_le hc
        omega
      rw [hj, Nat.succ_eq_add_one, rad_succ]
      linarith
  · simp only [kIdx, dif_neg h, rad_zero]; linarith

/-! ## Gaps -/

section gaps

variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ)

/-- `θ_* = max_i θ_i`. -/
def thetaStar : ℝ := univ.sup' univ_nonempty θ

/-- `Δ_i = θ_* - θ_i`. -/
def gapD (i : Fin K) : ℝ := thetaStar θ - θ i

/-- `max_{z ∉ S_a} θ_z`. -/
def outMax (a : α) : ℝ := (F.S a)ᶜ.sup' (F.proper a) θ

/-- `Γ₀ = max_{a ∈ 𝒜₀} (θ_* - max_{z ∉ S_a} θ_z)`, with `max ∅ = 0` (`eq:c12-gap`). -/
def Gam0 : ℝ := by
  classical exact
    if h : F.pool.Nonempty then F.pool.sup' h (fun a => thetaStar θ - outMax F θ a) else 0

/-- `G = max{ε, Γ₀}` (`eq:c13-gaps`). -/
def Gsep : ℝ := max ε (Gam0 F θ)

/-- `g_i = max{ε, Δ_i, Γ₀} = max{G, Δ_i}` (`eq:c12-gap`, `eq:c13-gaps`). -/
def gI (i : Fin K) : ℝ := max (Gsep F ε θ) (gapD θ i)

lemma le_thetaStar (i : Fin K) : θ i ≤ thetaStar θ := le_sup' θ (mem_univ i)

lemma exists_max : ∃ i, θ i = thetaStar θ := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty θ
  exact ⟨i, hi.symm⟩

lemma gapD_nonneg (i : Fin K) : 0 ≤ gapD θ i := by
  unfold gapD; linarith [le_thetaStar θ i]

lemma outMax_le (a : α) : outMax F θ a ≤ thetaStar θ :=
  sup'_le _ _ fun z _ => le_thetaStar θ z

lemma Gam0_nonneg : 0 ≤ Gam0 F θ := by
  classical
  unfold Gam0
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (by linarith [outMax_le F θ a]) (le_sup' (fun a => thetaStar θ - outMax F θ a) ha)
  · exact le_rfl

/-- If `Γ₀ > 0` it is attained by a pool action. -/
lemma exists_Gam0 (h : 0 < Gam0 F θ) : ∃ a ∈ F.pool, thetaStar θ - outMax F θ a = Gam0 F θ := by
  classical
  by_cases hp : F.pool.Nonempty
  · obtain ⟨a, ha, he⟩ := exists_mem_eq_sup' hp (fun a => thetaStar θ - outMax F θ a)
    refine ⟨a, ha, ?_⟩
    simp only [Gam0, dif_pos hp]
    exact he.symm
  · simp [Gam0, dif_neg hp] at h

lemma Gam0_le_one (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) : Gam0 F θ ≤ 1 := by
  classical
  unfold Gam0
  split_ifs with h
  · refine sup'_le _ _ fun a _ => ?_
    obtain ⟨z, hz⟩ := F.proper a
    have h1 : θ z ≤ outMax F θ a := le_sup' θ hz
    obtain ⟨i, hi⟩ := exists_max θ
    linarith [(hθ z).1, (hθ i).2]
  · norm_num

lemma gapD_le_one (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (i : Fin K) : gapD θ i ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_max θ
  unfold gapD; linarith [(hθ i).1, (hθ j).2]

lemma Gsep_le_gI (i : Fin K) : Gsep F ε θ ≤ gI F ε θ i := le_max_left _ _

lemma gI_le_one (hε : ε ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (i : Fin K) : gI F ε θ i ≤ 1 :=
  max_le (max_le hε (Gam0_le_one F θ hθ)) (gapD_le_one θ hθ i)

end gaps

/-! ## Progress on the coverage event -/

section progress

variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) {ℓ u : Fin K → ℕ → ℝ}

/-- On coverage, `b ≥ θ_* - max{2 r_m, ε/2}` at a reached round: a global maximiser is either
active (fresh lower endpoint) or archived (valid upper bound at archiving, monotone `b`). -/
lemma bval_ge (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hw : Width ℓ u) (m : ℕ) (hnr : NoRet F ε ℓ u m)
    (hcov : ∀ i m', m' ≤ m → Queried F ε ℓ u i m' → Covers θ ℓ u i m') :
    thetaStar θ - max (2 * rad m) (ε / 2) ≤ bval (dec ε ℓ u m) := by
  obtain ⟨j, hj⟩ := exists_max θ
  have hrec := records_cover F ε θ ℓ u hθ m hnr hcov
  by_cases hjA : j ∈ (stAt ε ℓ u m).A
  · have hc := hcov j m le_rfl ⟨hnr, hjA⟩
    have h1 := active_bounds ε ℓ u m j hjA
    have h2 := le_bval (dec ε ℓ u m) j
    have h3 := hw j m
    have := le_max_left (2 * rad m) (ε / 2)
    linarith [hc.2]
  · have h1 := archived_bound ε ℓ u m j hjA
    have := le_max_right (2 * rad m) (ε / 2)
    linarith [(hrec j).2]

/-- On coverage an active terminal has `U_i ≤ θ_i + 2 r_m`. -/
lemma active_U_le (hw : Width ℓ u) (m : ℕ) (hnr : NoRet F ε ℓ u m)
    (hcov : ∀ i m', m' ≤ m → Queried F ε ℓ u i m' → Covers θ ℓ u i m') (i : Fin K)
    (hi : i ∈ (stAt ε ℓ u m).A) : (dec ε ℓ u m).U i ≤ θ i + 2 * rad m := by
  have hc := hcov i m le_rfl ⟨hnr, hi⟩
  have h1 := active_bounds ε ℓ u m i hi
  have h3 := hw i m
  linarith [hc.1]

/-- Global stopping: at a reached round `m` with `r_m ≤ G/8` the policy returns
(fallback if `G = ε`, the pool action attaining `Γ₀` on coverage if `G = Γ₀ > ε`). -/
lemma returns_at (hε : 0 ≤ ε) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hw : Width ℓ u) (m : ℕ)
    (hnr : NoRet F ε ℓ u m)
    (hcov : ∀ i m', m' ≤ m → Queried F ε ℓ u i m' → Covers θ ℓ u i m')
    (hr : rad m ≤ Gsep F ε θ / 8) : Returns F ε (dec ε ℓ u m) := by
  have hrp := rad_pos m
  by_cases hΓ : Gam0 F θ ≤ ε
  · right
    have : Gsep F ε θ = ε := max_eq_left hΓ
    exact fallback_passes F ε hε hw (by rw [this] at hr; linarith)
  · push Not at hΓ
    left
    have hG : Gsep F ε θ = Gam0 F θ := max_eq_right hΓ.le
    rw [hG] at hr
    obtain ⟨a, ha, hae⟩ := exists_Gam0 F θ (lt_of_le_of_lt hε hΓ)
    refine ⟨a, ha, ?_⟩
    have hb := bval_ge F ε θ hθ hw m hnr hcov
    have hrec := records_cover F ε θ ℓ u hθ m hnr hcov
    have hmax : max (2 * rad m) (ε / 2) ≤ Gam0 F θ / 2 := max_le (by linarith) (by linarith)
    -- the least-index maximiser of the lower records lies in `S a`
    have hwS : wit (dec ε ℓ u m) ∈ F.S a := by
      by_contra hn
      have h1 : θ (wit (dec ε ℓ u m)) ≤ outMax F θ a := le_sup' θ (by simpa using hn)
      have h2 := (hrec (wit (dec ε ℓ u m))).1
      rw [L_wit] at h2
      linarith
    intro z hz
    refine ⟨_, hwS, ?_⟩
    rw [L_wit]
    by_cases hzA : z ∈ (stAt ε ℓ u m).A
    · have h1 := active_U_le F ε θ hw m hnr hcov z hzA
      have h2 : θ z ≤ outMax F θ a := le_sup' θ (by simpa using hz)
      linarith
    · have := archived_bound ε ℓ u m z hzA
      linarith

/-- Terminal stopping: a terminal active at a reached round `m` with `r_m ≤ Δ_i/8` is archived
at the end of that round (on coverage). -/
lemma archived_at (hε : 0 ≤ ε) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hw : Width ℓ u) (m : ℕ)
    (hnr : NoRet F ε ℓ u m)
    (hcov : ∀ i m', m' ≤ m → Queried F ε ℓ u i m' → Covers θ ℓ u i m') (i : Fin K)
    (hr : rad m ≤ gapD θ i / 8) : i ∉ (stAt ε ℓ u (m + 1)).A := by
  intro hi
  rw [stAt_succ_A, mem_filter] at hi
  apply hi.2
  have hb := bval_ge F ε θ hθ hw m hnr hcov
  have h1 := active_U_le F ε θ hw m hnr hcov i hi.1
  have hrp := rad_pos m
  unfold gapD at hr
  rcases le_total (2 * rad m) (ε / 2) with h | h
  · rw [max_eq_right h] at hb; linarith
  · rw [max_eq_left h] at hb; linarith

/-- **`lem:c12-stop-gaps` / `lem:c13-progress` (first clause), pathwise.**  If every entered call
of rounds `≤ m` covers and `r_m ≤ g_i/8`, then terminal `i` is not queried in any round `> m`.
Valid for every `ε ≥ 0`. -/
theorem not_queried_after (hε : 0 ≤ ε) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hw : Width ℓ u) (m : ℕ)
    (hcov : ∀ i m', m' ≤ m → Queried F ε ℓ u i m' → Covers θ ℓ u i m') (i : Fin K)
    (hr : rad m ≤ gI F ε θ i / 8) {m' : ℕ} (hm' : m < m') : ¬ Queried F ε ℓ u i m' := by
  rintro ⟨hnr', hiA⟩
  have hnr : NoRet F ε ℓ u m := hnr'.mono F ε ℓ u hm'.le
  rcases le_total (gapD θ i) (Gsep F ε θ) with h | h
  · rw [gI, max_eq_left h] at hr
    exact hnr' m hm' (returns_at F ε θ hε hθ hw m hnr hcov hr)
  · rw [gI, max_eq_right h] at hr
    exact archived_at F ε θ hε hθ hw m hnr hcov i hr (stAt_A_anti ε ℓ u hm' hiA)

end progress

/-! ## The coordinate-routine scales `D_{i,m}` and cost bounds `B_{i,m}(η)` -/

/-- `D_{i,m} = min{1/(2 r_m²), 128 (s_i/r_m² + 1/r_m)}` (`eq:c12-D`, `eq:c13-B`). -/
def Dsc (s : ℝ) (m : ℕ) : ℝ := min (1 / (2 * rad m ^ 2)) (128 * (s / rad m ^ 2 + 1 / rad m))

/-- The Hoeffding scale `1/(2 r_m²)`. -/
def DH (m : ℕ) : ℝ := 1 / (2 * rad m ^ 2)

lemma Dsc_le_DH (s : ℝ) (m : ℕ) : Dsc s m ≤ DH m := min_le_left _ _

lemma DH_mono {m n : ℕ} (h : m ≤ n) : DH m ≤ DH n := by
  unfold DH
  have h1 := rad_pos n
  have h2 := rad_anti h
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma Dsc_ge {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : 128 ≤ Dsc s m := by
  have hr := rad_pos m
  have hr' := rad_le_sixteenth m
  refine le_min ?_ ?_
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · have h1 : 16 ≤ 1 / rad m := by rw [le_div_iff₀ hr]; linarith
    have h2 : 0 ≤ s / rad m ^ 2 := div_nonneg hs (by positivity)
    linarith

lemma Dsc_pos {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : 0 < Dsc s m := by linarith [Dsc_ge hs m]

/-- Halving the precision multiplies the scale by a factor between two and four. -/
lemma Dsc_succ {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    2 * Dsc s m ≤ Dsc s (m + 1) ∧ Dsc s (m + 1) ≤ 4 * Dsc s m := by
  have hr := rad_pos m
  have e1 : 1 / (2 * rad (m + 1) ^ 2) = 4 * (1 / (2 * rad m ^ 2)) := by
    rw [rad_succ]; field_simp; ring
  have e2 : 128 * (s / rad (m + 1) ^ 2 + 1 / rad (m + 1))
      = 128 * (4 * (s / rad m ^ 2) + 2 * (1 / rad m)) := by
    rw [rad_succ]; field_simp; ring
  have ha : 0 < 1 / (2 * rad m ^ 2) := by positivity
  have hx : 0 ≤ s / rad m ^ 2 := div_nonneg hs (by positivity)
  have hy : 0 < 1 / rad m := by positivity
  unfold Dsc
  rw [e1, e2]
  generalize 1 / (2 * rad m ^ 2) = a at *
  generalize s / rad m ^ 2 = x at *
  generalize 1 / rad m = y at *
  constructor
  · refine le_min ?_ ?_
    · linarith [min_le_left a (128 * (x + y))]
    · linarith [min_le_right a (128 * (x + y))]
  · rcases le_total a (128 * (x + y)) with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)

lemma Dsc_mono {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (h : m ≤ n) : Dsc s m ≤ Dsc s n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => linarith [(Dsc_succ hs k).1, Dsc_pos hs k]

lemma Dsc_le_pow {s : ℝ} (hs : 0 ≤ s) (m d : ℕ) : Dsc s (m + d) ≤ 4 ^ d * Dsc s m := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := (Dsc_succ hs (m + d)).2
    rw [pow_succ, ← add_assoc]
    linarith

/-- `∑_{m ≤ q} D_{i,m} ≤ 2 D_{i,q}`. -/
lemma sum_Dsc_le {s : ℝ} (hs : 0 ≤ s) (q : ℕ) : ∑ j ∈ range (q + 1), Dsc s j ≤ 2 * Dsc s q := by
  induction q with
  | zero => simp only [zero_add, sum_range_one]; linarith [Dsc_pos hs 0]
  | succ q ih => rw [sum_range_succ]; linarith [(Dsc_succ hs q).1]

/-- The logarithmic bracket of `eq:c13-B`. -/
def brk (η s : ℝ) (m : ℕ) : ℝ :=
  Real.log (8 / η) + 1 + 2 * Real.log 3 + 3 * Real.log (32 * Dsc s m) + 6

/-- `B_{i,m}(η) = 128 D [log(8/η) + 1 + 2 log 3 + 3 log(32 D) + 6] + 16 D` (`eq:c13-B`), the
conditional expected cost bound of one call of the coordinate precision routine. -/
def Bc (η s : ℝ) (m : ℕ) : ℝ := 128 * Dsc s m * brk η s m + 16 * Dsc s m

lemma log_eta_nonneg {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : 0 ≤ Real.log (8 / η) :=
  Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)

lemma log32D_nonneg {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : 0 ≤ Real.log (32 * Dsc s m) :=
  Real.log_nonneg (by linarith [Dsc_ge hs m])

lemma brk_ge {η s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    Real.log (8 / η) + 1 ≤ brk η s m := by
  unfold brk
  linarith [log32D_nonneg hs m, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]

lemma brk_pos {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (m : ℕ) : 0 < brk η s m := by
  linarith [brk_ge (η := η) hs m, log_eta_nonneg hη hη1]

lemma brk_mono {η s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (h : m ≤ n) : brk η s m ≤ brk η s n := by
  unfold brk
  have := Real.log_le_log (by linarith [Dsc_pos hs m] : (0 : ℝ) < 32 * Dsc s m)
    (by linarith [Dsc_mono hs h] : 32 * Dsc s m ≤ 32 * Dsc s n)
  linarith

lemma Bc_nonneg {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (m : ℕ) : 0 ≤ Bc η s m := by
  unfold Bc
  have h1 := Dsc_pos hs m
  have h2 := brk_pos hη hη1 hs m
  have := mul_pos h1 h2
  nlinarith

lemma Bc_succ {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (m : ℕ) :
    2 * Bc η s m ≤ Bc η s (m + 1) := by
  unfold Bc
  have h1 := (Dsc_succ hs m).1
  have h2 := Dsc_pos hs m
  have h3 := brk_pos hη hη1 hs m
  have h4 := brk_mono (η := η) hs (Nat.le_succ m)
  have : 2 * Dsc s m * brk η s m ≤ Dsc s (m + 1) * brk η s (m + 1) :=
    mul_le_mul h1 h4 h3.le (by linarith)
  linarith

/-- `∑_{m < q} B_{i,m}(η) ≤ B_{i,q}(η)`. -/
lemma sum_Bc_lt {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (q : ℕ) :
    ∑ j ∈ range q, Bc η s j ≤ Bc η s q := by
  induction q with
  | zero => simpa using Bc_nonneg hη hη1 hs 0
  | succ q ih => rw [sum_range_succ]; linarith [Bc_succ hη hη1 hs q]

/-- `∑_{m ≤ q} B_{i,m}(η) ≤ 2 B_{i,q}(η)`. -/
lemma sum_Bc_le {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (q : ℕ) :
    ∑ j ∈ range (q + 1), Bc η s j ≤ 2 * Bc η s q := by
  rw [sum_range_succ]; linarith [sum_Bc_lt hη hη1 hs q]

/-- `B` is affine in `log(1/η)` with slope `128 D`. -/
lemma Bc_affine (η η' s : ℝ) (m : ℕ) :
    Bc η' s m = Bc η s m + 128 * Dsc s m * (Real.log (8 / η') - Real.log (8 / η)) := by
  unfold Bc brk; ring

lemma log_eta_anti {η η' : ℝ} (hη : 0 < η) (h : η ≤ η') :
    Real.log (8 / η') ≤ Real.log (8 / η) := by
  have hη' : 0 < η' := lt_of_lt_of_le hη h
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) hη h

lemma Bc_anti_eta {η η' s : ℝ} (hη : 0 < η) (h : η ≤ η') (hs : 0 ≤ s) (m : ℕ) :
    Bc η' s m ≤ Bc η s m := by
  rw [Bc_affine η η' s m]
  have := mul_nonneg (by linarith [Dsc_pos hs m] : (0 : ℝ) ≤ 128 * Dsc s m)
    (sub_nonneg.2 (log_eta_anti hη h))
  nlinarith [log_eta_anti hη h, Dsc_pos hs m]

/-- A sum weighted by `1` up to `q` and by `ζ` afterwards. -/
lemma sum_ite_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) {ζ : ℝ} (hζ : 0 ≤ ζ) {q h : ℕ} (hq : q ≤ h) :
    ∑ m ∈ range (h + 1), c m * (if m ≤ q then 1 else ζ)
      ≤ ∑ m ∈ range (q + 1), c m + ζ * ∑ m ∈ range (h + 1), c m := by
  have h1 : ∀ m ∈ range (h + 1), c m * (if m ≤ q then 1 else ζ)
      ≤ (if m ≤ q then c m else 0) + ζ * c m := by
    intro m _
    split_ifs
    · nlinarith [hc m]
    · linarith
  have h2 : ∑ m ∈ range (h + 1), (if m ≤ q then c m else 0) = ∑ m ∈ range (q + 1), c m := by
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter, mem_range]
    omega
  calc _ ≤ ∑ m ∈ range (h + 1), ((if m ≤ q then c m else 0) + ζ * c m) := sum_le_sum h1
    _ = _ := by rw [sum_add_distrib, h2, mul_sum]

/-! ## Probabilistic layer: one epoch -/

section prob

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (ℓ u : Ω → Fin K → ℕ → ℝ)

/-- The event that call `(i, m)` is entered. -/
def QSet (i : Fin K) (m : ℕ) : Set Ω := {ω | Queried F ε (ℓ ω) (u ω) i m}

/-- The event that the interval of call `(i, m)` fails to cover. -/
def BadSet (i : Fin K) (m : ℕ) : Set Ω := {ω | ¬ Covers θ (ℓ ω) (u ω) i m}

/-- The coverage event `𝒢` (horizon `h`). -/
def GoodSet (h : ℕ) : Set Ω := {ω | Good F ε θ (ℓ ω) (u ω) h}

lemma compl_good_subset (E : Set Ω) (h : ℕ) :
    E ∩ (GoodSet F ε θ ℓ u h)ᶜ ⊆
      ⋃ i ∈ (univ : Finset (Fin K)), ⋃ m ∈ range (h + 1),
        E ∩ QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m := by
  rintro ω ⟨hE, hG⟩
  simp only [GoodSet, Good, Set.mem_compl_iff, Set.mem_setOf_eq] at hG
  push Not at hG
  obtain ⟨i, m, hm, hq, hb⟩ := hG
  simp only [Set.mem_iUnion]
  exact ⟨i, mem_univ i, m, mem_range.2 (Nat.lt_succ_of_le hm), ⟨hE, hq⟩, hb⟩

lemma ofReal_card_mul (h : ℕ) {η : ℝ} (_hη : 0 ≤ η) :
    ENNReal.ofReal (K * (h + 1) * η) = (K : ℝ≥0∞) * ((h : ℝ≥0∞) + 1) * ENNReal.ofReal η := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- **Union bound of `thm:c12-safe` / `thm:c13-safe`.**  If every one of the at most `K (h+1)`
calls fails to cover (while entered) with probability at most `η` relative to the conditioning
event `E`, then `𝒢` fails with probability at most `K (h+1) η` relative to `E`. -/
theorem good_prob (E : Set Ω) (h : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hcov : ∀ i m, m ≤ h →
      μ (E ∩ QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) ≤ ENNReal.ofReal η * μ E) :
    μ (E ∩ (GoodSet F ε θ ℓ u h)ᶜ) ≤ ENNReal.ofReal (K * (h + 1) * η) * μ E := by
  calc μ (E ∩ (GoodSet F ε θ ℓ u h)ᶜ)
      ≤ μ (⋃ i ∈ (univ : Finset (Fin K)), ⋃ m ∈ range (h + 1),
          E ∩ QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) :=
        measure_mono (compl_good_subset F ε θ ℓ u E h)
    _ ≤ ∑ i : Fin K, ∑ m ∈ range (h + 1), μ (E ∩ QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) :=
        (measure_biUnion_finset_le _ _).trans
          (sum_le_sum fun i _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i : Fin K, ∑ _m ∈ range (h + 1), ENNReal.ofReal η * μ E :=
        sum_le_sum fun i _ => sum_le_sum fun m hm =>
          hcov i m (Nat.lt_succ_iff.1 (mem_range.1 hm))
    _ = ENNReal.ofReal (K * (h + 1) * η) * μ E := by
        rw [ofReal_card_mul h hη]
        simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **`lem:c12-stop-gaps` / `lem:c13-progress`, first clause, as an event inclusion.**
On `𝒢`, terminal `i` is not queried in a round `m > q` whenever `r_q ≤ g_i/8` (in particular
`q = k_i`); i.e. such an entry event lies in `𝒢ᶜ`. -/
theorem late_query_subset (hε : 0 ≤ ε) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω, Width (ℓ ω) (u ω)) (h : ℕ) (i : Fin K) {q m : ℕ}
    (hr : rad q ≤ gI F ε θ i / 8) (hqm : q < m) (hm : m ≤ h) :
    QSet F ε ℓ u i m ⊆ (GoodSet F ε θ ℓ u h)ᶜ := by
  intro ω hω hG
  exact not_queried_after F ε θ hε hθ (hw ω) q
    (fun j m' hm' => hG j m' (hm'.trans (hqm.le.trans hm))) i hr hqm hω

/-- Tower-property bookkeeping for one epoch (horizon `h`), relative to a conditioning event `E`
(an entry history).  `c i m` is the conditional expected cost bound of a reached call, `q i` a
round with `r_{q i} ≤ g_i/8`.  Calls up to round `q i` are charged with probability one, later
calls with the probability `ζ` of `𝒢ᶜ`.  No independence between call cost and coverage. -/
theorem epoch_cost_generic (hε : 0 ≤ ε) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω, Width (ℓ ω) (u ω)) (E : Set Ω) (h : ℕ)
    (N : Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ i m, Measurable (N i m))
    {η ζ : ℝ} (hη : 0 ≤ η) (hζ : K * (h + 1) * η ≤ ζ)
    (c : Fin K → ℕ → ℝ) (hc : ∀ i m, 0 ≤ c i m) (q : Fin K → ℕ)
    (hq : ∀ i, q i < h → rad (q i) ≤ gI F ε θ i / 8)
    (hcov : ∀ i m, m ≤ h →
      μ (E ∩ QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) ≤ ENNReal.ofReal η * μ E)
    (hcost : ∀ i m, m ≤ h →
      ∫⁻ ω in E, N i m ω ∂μ ≤ ENNReal.ofReal (c i m) * μ (E ∩ QSet F ε ℓ u i m)) :
    ∫⁻ ω in E, ∑ i, ∑ m ∈ range (h + 1), N i m ω ∂μ ≤
      ENNReal.ofReal (∑ i, ∑ m ∈ range (h + 1), c i m * (if m ≤ q i then 1 else ζ)) * μ E := by
  have hζ0 : 0 ≤ ζ := le_trans (by positivity) hζ
  have hbad := good_prob μ F ε θ ℓ u E h hη hcov
  have hterm : ∀ i, ∀ m ∈ range (h + 1), ∫⁻ ω in E, N i m ω ∂μ ≤
      ENNReal.ofReal (c i m * (if m ≤ q i then 1 else ζ)) * μ E := by
    intro i m hm
    have hmh : m ≤ h := Nat.lt_succ_iff.1 (mem_range.1 hm)
    refine (hcost i m hmh).trans ?_
    by_cases hmq : m ≤ q i
    · rw [if_pos hmq, mul_one]
      exact mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
    · rw [if_neg hmq]
      push Not at hmq
      have hsub : E ∩ QSet F ε ℓ u i m ⊆ E ∩ (GoodSet F ε θ ℓ u h)ᶜ :=
        Set.inter_subset_inter_right _
          (late_query_subset F ε θ ℓ u hε hθ hw h i (hq i (lt_of_lt_of_le hmq hmh)) hmq hmh)
      calc ENNReal.ofReal (c i m) * μ (E ∩ QSet F ε ℓ u i m)
          ≤ ENNReal.ofReal (c i m) * (ENNReal.ofReal ζ * μ E) :=
            mul_le_mul' le_rfl ((measure_mono hsub).trans (hbad.trans
              (mul_le_mul' (ENNReal.ofReal_le_ofReal hζ) le_rfl)))
        _ = ENNReal.ofReal (c i m * ζ) * μ E := by
            rw [ENNReal.ofReal_mul (hc i m), mul_assoc]
  have hnn : ∀ i m, 0 ≤ c i m * (if m ≤ q i then 1 else ζ) := by
    intro i m; split_ifs
    · simpa using hc i m
    · exact mul_nonneg (hc i m) hζ0
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun m _ => hN i m))]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun m _ => hnn i m), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [lintegral_finsetSum _ (fun m _ => hN i m)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => hnn i m), sum_mul]
  exact sum_le_sum fun m hm => hterm i m hm

end prob

/-! ## The persistent-record policy (`thm:c12-safe`, `thm:c12-finite`, `lem:c12-stop-gaps`,
`thm:c12-cost`) -/

section c12

/-- `M = min{m ≥ 0 : r_m ≤ ε/8}` (`eq:c12-schedule`). -/
abbrev Mc (ε : ℝ) : ℕ := kIdx ε

/-- `ζ = δ ε²/64`. -/
def zetaC (δ ε : ℝ) : ℝ := δ * ε ^ 2 / 64

/-- `η = ζ/(K (M+1))`. -/
def etaC (K : ℕ) (δ ε : ℝ) : ℝ := zetaC δ ε / (K * (Mc ε + 1))

lemma zetaC_pos {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : 0 < zetaC δ ε := by
  unfold zetaC; positivity

lemma zetaC_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) : zetaC δ ε ≤ δ := by
  unfold zetaC
  have : ε ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma card_mul_etaC (K : ℕ) [NeZero K] (δ ε : ℝ) :
    (K : ℝ) * ((Mc ε : ℝ) + 1) * etaC K δ ε = zetaC δ ε := by
  have h1 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have h2 : ((Mc ε : ℝ) + 1) ≠ 0 := by positivity
  unfold etaC; field_simp

lemma cast_K_ge_one (K : ℕ) [NeZero K] : (1 : ℝ) ≤ K :=
  Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne K))

lemma etaC_pos (K : ℕ) [NeZero K] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : 0 < etaC K δ ε := by
  have := cast_K_ge_one K
  unfold etaC
  exact div_pos (zetaC_pos hδ hε) (by positivity)

lemma etaC_le_one (K : ℕ) [NeZero K] {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : etaC K δ ε ≤ 1 := by
  have h1 := cast_K_ge_one K
  have h2 : (0 : ℝ) ≤ Mc ε := Nat.cast_nonneg _
  unfold etaC
  rw [div_le_one (by positivity)]
  nlinarith [zetaC_le hδ hε hε1]

/-- `ε/16 ≤ r_M ≤ ε/8`. -/
lemma rad_Mc {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ε / 16 ≤ rad (Mc ε) ∧ rad (Mc ε) ≤ ε / 8 :=
  ⟨rad_kIdx_ge hε1, rad_kIdx_le hε⟩

/-- `M ≥ 1` when `ε ≤ 1/4`. -/
lemma one_le_Mc {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : 1 ≤ Mc ε := by
  by_contra h
  have h0 : Mc ε = 0 := by omega
  have := rad_kIdx_le hε
  rw [show kIdx ε = 0 from h0, rad_zero] at this
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (ℓ u : Ω → Fin K → ℕ → ℝ)

/-- **`thm:c12-safe` (Simultaneous reuse and safety).**  `μ` is the law of the new observations
conditional on a fixed initial history.  Hypothesis `hcov` is `lem:c11-single-safety` averaged
over the entry history of each of the `K (M+1)` possible calls: an entered call fails to cover
with probability at most `η`.  Then (1) the coverage event `𝒢` has probability at least `1 - ζ`;
(2) on `𝒢`, at every reached decision round all endpoint records cover and *every* action
passing the test is `ε`-correct (whatever data-dependent rule selects it, and when);
(3) the probability that an incorrect action can pass at any reached round is at most
`ζ ≤ δ`, i.e. the policy is `δ`-safe. -/
theorem c12_safe [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hcov : ∀ i m, m ≤ Mc ε →
      μ (QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) ≤ ENNReal.ofReal (etaC K δ ε)) :
    μ (GoodSet F ε θ ℓ u (Mc ε))ᶜ ≤ ENNReal.ofReal (zetaC δ ε) ∧
    (∀ ω ∈ GoodSet F ε θ ℓ u (Mc ε), ∀ m, m ≤ Mc ε → NoRet F ε (ℓ ω) (u ω) m →
      (∀ i, (dec ε (ℓ ω) (u ω) m).L i ≤ θ i ∧ θ i ≤ (dec ε (ℓ ω) (u ω) m).U i) ∧
      ∀ a, Passes F ε (dec ε (ℓ ω) (u ω) m) a → Correct F ε θ a) ∧
    μ {ω | ∃ m, m ≤ Mc ε ∧ NoRet F ε (ℓ ω) (u ω) m ∧
        ∃ a, Passes F ε (dec ε (ℓ ω) (u ω) m) a ∧ ¬ Correct F ε θ a} ≤ ENNReal.ofReal δ ∧
    zetaC δ ε ≤ δ := by
  have h1 : μ (GoodSet F ε θ ℓ u (Mc ε))ᶜ ≤ ENNReal.ofReal (zetaC δ ε) := by
    have := good_prob μ F ε θ ℓ u Set.univ (Mc ε) (etaC_pos K hδ hε).le
      (by intro i m hm; simpa using hcov i m hm)
    rw [card_mul_etaC] at this
    simpa using this
  have h2 : ∀ ω ∈ GoodSet F ε θ ℓ u (Mc ε), ∀ m, m ≤ Mc ε → NoRet F ε (ℓ ω) (u ω) m →
      (∀ i, (dec ε (ℓ ω) (u ω) m).L i ≤ θ i ∧ θ i ≤ (dec ε (ℓ ω) (u ω) m).U i) ∧
      ∀ a, Passes F ε (dec ε (ℓ ω) (u ω) m) a → Correct F ε θ a :=
    fun ω hω m hm hnr => safe_on_good F ε θ (ℓ ω) (u ω) hθ hω hm hnr
  refine ⟨h1, h2, ?_, zetaC_le hδ hε hε1⟩
  refine (measure_mono ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal (zetaC_le hδ hε hε1)))
  rintro ω ⟨m, hm, hnr, a, hp, hc⟩ hG
  exact hc ((h2 ω hG m hm hnr).2 a hp)

/-- **`thm:c12-finite` (Completion on every observation path).**  On every path (no coverage
needed, crossed records allowed) the policy returns by the end of round `M`: the fallback passes
at round `M` at the latest.  The only input is that returned intervals have width `≤ 2 r_m`.
(Termination of each `Estimate` call is a property of the coordinate routine, which is abstract
here; the scan is over the finite set `pool ∪ {f w}`.) -/
theorem c12_finite {ε : ℝ} (hε : 0 < ε) {ℓ₀ u₀ : Fin K → ℕ → ℝ} (hw : Width ℓ₀ u₀) :
    ∃ m, m ≤ Mc ε ∧ Returns F ε (dec ε ℓ₀ u₀ m) :=
  ⟨Mc ε, le_rfl, Or.inr (fallback_passes F ε hε.le hw
    (by linarith [rad_kIdx_le hε, rad_pos (Mc ε)]))⟩

/-- Consequently no round beyond `M` is ever reached. -/
theorem c12_not_reached {ε : ℝ} (hε : 0 < ε) {ℓ₀ u₀ : Fin K → ℕ → ℝ} (hw : Width ℓ₀ u₀)
    {m : ℕ} (hm : Mc ε < m) : ¬ NoRet F ε ℓ₀ u₀ m := by
  obtain ⟨m', hm', hr⟩ := c12_finite F hε hw
  exact fun h => h m' (lt_of_le_of_lt hm' hm) hr

lemma gI_pos {ε : ℝ} (hG : 0 < Gsep F ε θ) (i : Fin K) : 0 < gI F ε θ i :=
  lt_of_lt_of_le hG (Gsep_le_gI F ε θ i)

lemma eps_le_gI (i : Fin K) : ε ≤ gI F ε θ i := (le_max_left _ _).trans (Gsep_le_gI F ε θ i)

/-- `ε ≤ g_i ≤ 1` and `0 ≤ k_i ≤ M` (the remark after `eq:c12-gap`). -/
lemma kIdx_gI_le_Mc {ε : ℝ} (hε : 0 < ε) (i : Fin K) : kIdx (gI F ε θ i) ≤ Mc ε :=
  kIdx_anti hε (eps_le_gI F ε θ i)

/-- **`lem:c12-stop-gaps` (No late queries on the coverage event).**  On `𝒢`, terminal `i` is
never queried in a round `m > k_i`, where `k_i = min{m : r_m ≤ g_i/8}` and
`g_i = max{ε, Δ_i, Γ₀}`. -/
theorem c12_stop_gaps {ε : ℝ} (hε : 0 < ε) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {ℓ₀ u₀ : Fin K → ℕ → ℝ} (hw : Width ℓ₀ u₀) (hG : Good F ε θ ℓ₀ u₀ (Mc ε)) (i : Fin K)
    {m : ℕ} (hm : kIdx (gI F ε θ i) < m) : ¬ Queried F ε ℓ₀ u₀ i m :=
  not_queried_after F ε θ hε.le hθ hw (kIdx (gI F ε θ i))
    (fun j m' hm' => hG j m' (hm'.trans (kIdx_gI_le_Mc F θ hε i))) i
    (rad_kIdx_le (lt_of_lt_of_le hε (eps_le_gI F ε θ i))) hm

/-- `Q_*` of `eq:c12-constants`. -/
def Qstar (K : ℕ) (δ ε : ℝ) : ℝ :=
  Real.log (8 / etaC K δ ε) + 1 + 2 * Real.log 3 + 3 * Real.log (32 * DH (Mc ε)) + 6

/-- `C_* = 128 Q_* + 16`. -/
def Cstar (K : ℕ) (δ ε : ℝ) : ℝ := 128 * Qstar K δ ε + 16

lemma rad_add (m d : ℕ) : rad (m + d) * 2 ^ d = rad m := by
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, rad_succ, pow_succ]; linarith

lemma DH_ge (m : ℕ) : 128 ≤ DH m := by
  have hr := rad_pos m
  have hr' := rad_le_sixteenth m
  unfold DH
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- The cost bound of the coordinate routine is at most `C_* D_{i,m}` for `m ≤ M`
("the conditional expected cost of a reached call is at most `C_* D_{i,m}`"). -/
lemma Bc_le_Cstar (K : ℕ) {δ ε s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : m ≤ Mc ε) :
    Bc (etaC K δ ε) s m ≤ Cstar K δ ε * Dsc s m := by
  have hD := Dsc_pos hs m
  have h1 : Real.log (32 * Dsc s m) ≤ Real.log (32 * DH (Mc ε)) :=
    Real.log_le_log (by linarith) (by linarith [Dsc_le_DH s m, DH_mono hm])
  have h2 : brk (etaC K δ ε) s m ≤ Qstar K δ ε := by unfold brk Qstar; linarith
  have := mul_le_mul_of_nonneg_left h2 hD.le
  unfold Bc Cstar
  nlinarith

lemma Qstar_pos (K : ℕ) [NeZero K] {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : 0 < Qstar K δ ε := by
  unfold Qstar
  have := log_eta_nonneg (etaC_pos K hδ hε) (etaC_le_one K hδ hδ1 hε hε1)
  have := Real.log_nonneg (by linarith [DH_ge (Mc ε)] : (1 : ℝ) ≤ 32 * DH (Mc ε))
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  linarith

/-- `ζ D_{i,M} ≤ (δ/64) D_{i,k}` for `k ≤ M`: the bad-history cost is absorbed. -/
lemma zeta_D_le {δ ε s : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) {k : ℕ}
    (hk : k ≤ Mc ε) : zetaC δ ε * Dsc s (Mc ε) ≤ δ / 64 * Dsc s k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have h1 := Dsc_le_pow hs k d
  rw [← hd] at h1
  have h2 := rad_add k d
  rw [← hd] at h2
  have h3 := (rad_Mc hε hε1).1
  have h4 := rad_le_sixteenth k
  have hx : (0 : ℝ) < 2 ^ d := by positivity
  have h4d : (4 : ℝ) ^ d = (2 ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hxe : (2 : ℝ) ^ d * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h3 hx.le
    nlinarith
  have hsq : ε ^ 2 * (4 : ℝ) ^ d ≤ 1 := by
    rw [h4d]
    have := mul_le_mul hxe hxe (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hDk := (Dsc_pos hs k).le
  have hz : 0 ≤ zetaC δ ε := by unfold zetaC; positivity
  calc zetaC δ ε * Dsc s (Mc ε) ≤ zetaC δ ε * (4 ^ d * Dsc s k) :=
        mul_le_mul_of_nonneg_left h1 hz
    _ = δ / 64 * (ε ^ 2 * 4 ^ d) * Dsc s k := by unfold zetaC; ring
    _ ≤ δ / 64 * 1 * Dsc s k := by
        apply mul_le_mul_of_nonneg_right _ hDk
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = δ / 64 * Dsc s k := by ring

/-- **`thm:c12-cost` (Explicit gap-sensitive expected cost), both lines of `eq:c12-cost`.**
`μ` is the law of the new observations given a fixed initial history of charged cost `Ninit`;
`N i m` is the number of observations of call `(i, m)`; `τ = Ninit + ∑ N i m`.  Hypotheses:
`hcov` (averaged `lem:c11-single-safety`) and `hcost` (averaged `thm:c11-single-cost`: the
expected cost of call `(i,m)` is at most its entry probability times `B_{i,m}(η)`; in
particular the cost is zero when the call is not entered).  The bound is unconditional (not
conditional on `𝒢`); no independence between call length and coverage is assumed. -/
theorem c12_cost [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ ω, Width (ℓ ω) (u ω))
    (N : Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ i m, Measurable (N i m)) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hcov : ∀ i m, m ≤ Mc ε →
      μ (QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) ≤ ENNReal.ofReal (etaC K δ ε))
    (hcost : ∀ i m, m ≤ Mc ε →
      ∫⁻ ω, N i m ω ∂μ ≤ ENNReal.ofReal (Bc (etaC K δ ε) (s i) m) * μ (QSet F ε ℓ u i m)) :
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑ i, ∑ m ∈ range (Mc ε + 1), N i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε))) ∧
    Ninit + 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε)) ≤
      Ninit + 2 * Cstar K δ ε * (1 + δ / 64) * ∑ i, Dsc (s i) (kIdx (gI F ε θ i)) := by
  have hC : 0 < Cstar K δ ε := by
    unfold Cstar; linarith [Qstar_pos K hδ hδ1 hε hε1]
  have hζ0 := (zetaC_pos hδ hε).le
  have hk := fun i => kIdx_gI_le_Mc F θ hε i
  constructor
  · have gen := epoch_cost_generic μ F ε θ ℓ u hε.le hθ hw Set.univ (Mc ε) N hN
      (etaC_pos K hδ hε).le (le_of_eq (card_mul_etaC K δ ε))
      (fun i m => Cstar K δ ε * Dsc (s i) m)
      (fun i m => mul_nonneg hC.le (Dsc_pos (hs i) m).le)
      (fun i => kIdx (gI F ε θ i))
      (fun i _ => rad_kIdx_le (lt_of_lt_of_le hε (eps_le_gI F ε θ i)))
      (by intro i m hm; simpa using hcov i m hm)
      (by
        intro i m hm
        rw [Measure.restrict_univ, Set.univ_inter]
        exact (hcost i m hm).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (Bc_le_Cstar K (hs i) hm)) le_rfl))
    rw [Measure.restrict_univ, measure_univ, mul_one] at gen
    have hi : ∀ i, ∑ m ∈ range (Mc ε + 1), Cstar K δ ε * Dsc (s i) m *
          (if m ≤ kIdx (gI F ε θ i) then 1 else zetaC δ ε)
        ≤ 2 * Cstar K δ ε * (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε)) := by
      intro i
      have h0 := sum_ite_le (fun m => Cstar K δ ε * Dsc (s i) m)
        (fun m => mul_nonneg hC.le (Dsc_pos (hs i) m).le) hζ0 (hk i)
      simp only [← mul_sum] at h0
      have h1 := mul_le_mul_of_nonneg_left (sum_Dsc_le (hs i) (kIdx (gI F ε θ i))) hC.le
      have h2 := mul_le_mul_of_nonneg_left (sum_Dsc_le (hs i) (Mc ε)) (mul_nonneg hζ0 hC.le)
      linarith
    have hR : ∑ i, ∑ m ∈ range (Mc ε + 1), Cstar K δ ε * Dsc (s i) m *
          (if m ≤ kIdx (gI F ε θ i) then 1 else zetaC δ ε)
        ≤ 2 * Cstar K δ ε *
          ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε)) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => hi i
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hpos : 0 ≤ 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε)) :=
      mul_nonneg (by linarith) (sum_nonneg fun i _ =>
        add_nonneg (Dsc_pos (hs i) _).le (mul_nonneg hζ0 (Dsc_pos (hs i) _).le))
    rw [ENNReal.ofReal_add hNi hpos]
    exact add_le_add le_rfl (gen.trans (ENNReal.ofReal_le_ofReal hR))
  · have hsum : ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε))
        ≤ (1 + δ / 64) * ∑ i, Dsc (s i) (kIdx (gI F ε θ i)) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      linarith [zeta_D_le hδ.le hε hε1 (hs i) (hk i)]
    have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * Cstar K δ ε)
    linarith

end c12

/-! ## The restarted epoch policy (`thm:c13-safe`, `lem:c13-progress`, `thm:c13-complete`,
`lem:c13-epoch-cost`, `thm:c13-total`, `cor:c13-exact`) -/

section c13

open Filter Topology

/-- `ζ_h = δ/16^{h+1}` (`eq:c13-budgets`). -/
def zetaE (δ : ℝ) (h : ℕ) : ℝ := δ / 16 ^ (h + 1)

/-- `η_h = ζ_h/(K (h+1))`. -/
def etaE (K : ℕ) (δ : ℝ) (h : ℕ) : ℝ := zetaE δ h / (K * (h + 1))

/-- `ρ = δ/16`. -/
def rhoE (δ : ℝ) : ℝ := δ / 16

/-- `C_δ = 2 (1 + 5δ/32)` (`eq:c13-Cdelta`). -/
def Cdel (δ : ℝ) : ℝ := 2 * (1 + 5 * δ / 32)

/-- `c₀ = 4 log 2 + 1`. -/
def c0 : ℝ := 4 * Real.log 2 + 1

lemma zetaE_pos {δ : ℝ} (hδ : 0 < δ) (h : ℕ) : 0 < zetaE δ h := by unfold zetaE; positivity

lemma sixteen_le_pow (h : ℕ) : (16 : ℝ) ≤ 16 ^ (h + 1) := by
  calc (16 : ℝ) = 16 ^ 1 := by norm_num
    _ ≤ 16 ^ (h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma zetaE_le_rho {δ : ℝ} (hδ : 0 ≤ δ) (h : ℕ) : zetaE δ h ≤ rhoE δ :=
  div_le_div_of_nonneg_left hδ (by norm_num) (sixteen_le_pow h)

lemma zetaE_anti {δ : ℝ} (hδ : 0 ≤ δ) {h h' : ℕ} (hh : h ≤ h') : zetaE δ h' ≤ zetaE δ h :=
  div_le_div_of_nonneg_left hδ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

lemma card_mul_etaE (K : ℕ) [NeZero K] (δ : ℝ) (h : ℕ) :
    (K : ℝ) * ((h : ℝ) + 1) * etaE K δ h = zetaE δ h := by
  have h1 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have h2 : ((h : ℝ) + 1) ≠ 0 := by positivity
  unfold etaE; field_simp

lemma etaE_pos (K : ℕ) [NeZero K] {δ : ℝ} (hδ : 0 < δ) (h : ℕ) : 0 < etaE K δ h := by
  have := cast_K_ge_one K
  unfold etaE
  exact div_pos (zetaE_pos hδ h) (by positivity)

lemma etaE_le_one (K : ℕ) [NeZero K] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ℕ) :
    etaE K δ h ≤ 1 := by
  have h1 := cast_K_ge_one K
  have h2 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h3 := zetaE_le_rho hδ.le h
  unfold rhoE at h3
  unfold etaE
  rw [div_le_one (by positivity)]
  nlinarith

lemma etaE_anti (K : ℕ) [NeZero K] {δ : ℝ} (hδ : 0 < δ) {h h' : ℕ} (hh : h ≤ h') :
    etaE K δ h' ≤ etaE K δ h := by
  have h1 := cast_K_ge_one K
  have h2 : (h : ℝ) ≤ h' := Nat.cast_le.2 hh
  have h3 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  unfold etaE
  exact div_le_div₀ (zetaE_pos hδ h).le (zetaE_anti hδ.le hh) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- `∑_{h ≥ 0} ζ_h = δ/15`. -/
lemma hasSum_zetaE (δ : ℝ) : HasSum (zetaE δ) (δ / 15) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num)).mul_left (δ / 16)
  have e : (fun h : ℕ => δ / 16 * (1 / 16 : ℝ) ^ h) = zetaE δ := by
    funext h; unfold zetaE; rw [one_div_pow, pow_succ]; ring
  have e2 : δ / 16 * (1 - 1 / 16 : ℝ)⁻¹ = δ / 15 := by ring
  rw [e, e2] at h
  exact h

/-- Epoch with horizon `h` returns: some scanned action passes at an inner round `m ≤ h`. -/
def EpochRet (F : Family K α) (ε : ℝ) (ℓ₀ u₀ : Fin K → ℕ → ℝ) (h : ℕ) : Prop :=
  ∃ m, m ≤ h ∧ Returns F ε (dec ε ℓ₀ u₀ m)

/-- Epoch `h` is entered: no earlier epoch returned.  Each epoch starts from fresh records
(`ℓ₁ h`, `u₁ h` are the interval tables of the calls of epoch `h`). -/
def Entered (F : Family K α) (ε : ℝ) (ℓ₁ u₁ : ℕ → Fin K → ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ h' < h, ¬ EpochRet F ε (ℓ₁ h') (u₁ h') h'

lemma kIdx_gI_le_H (F : Family K α) {ε : ℝ} (θ : Fin K → ℝ) (hG0 : 0 < Gsep F ε θ) (i : Fin K) :
    kIdx (gI F ε θ i) ≤ kIdx (Gsep F ε θ) := kIdx_anti hG0 (Gsep_le_gI F ε θ i)

/-- **`lem:c13-progress` (Progress inside one good epoch).**  On `𝒢_h` (coverage of every
entered call of the epoch), no terminal `i` is queried at an inner round `m` with
`k_i < m ≤ h`; and if `h ≥ H` the epoch returns an action by inner round `H`.  Valid for every
`ε ≥ 0` with `G = max{ε, Γ₀} > 0`. -/
theorem c13_progress (F : Family K α) {ε : ℝ} (θ : Fin K → ℝ) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ℓ₀ u₀ : Fin K → ℕ → ℝ}
    (hw : Width ℓ₀ u₀) {h : ℕ} (hG : Good F ε θ ℓ₀ u₀ h) :
    (∀ i m, kIdx (gI F ε θ i) < m → m ≤ h → ¬ Queried F ε ℓ₀ u₀ i m) ∧
    (kIdx (Gsep F ε θ) ≤ h → ∃ m, m ≤ kIdx (Gsep F ε θ) ∧ Returns F ε (dec ε ℓ₀ u₀ m)) := by
  constructor
  · intro i m hkm hm
    exact not_queried_after F ε θ hε hθ hw (kIdx (gI F ε θ i))
      (fun j m' hm' => hG j m' (hm'.trans (hkm.le.trans hm))) i
      (rad_kIdx_le (gI_pos F θ hG0 i)) hkm
  · intro hH
    by_cases hnr : NoRet F ε ℓ₀ u₀ (kIdx (Gsep F ε θ))
    · exact ⟨_, le_rfl, returns_at F ε θ hε hθ hw _ hnr
        (fun j m' hm' => hG j m' (hm'.trans hH)) (rad_kIdx_le hG0)⟩
    · simp only [NoRet, not_forall, not_not] at hnr
      obtain ⟨m', hm', hr⟩ := hnr
      exact ⟨m', hm'.le, hr⟩

/-- **`thm:c13-complete`, positive-tolerance clause.**  For `ε > 0`, on every path the policy
returns by epoch `M = min{m : r_m ≤ ε/8}` (epoch `M` contains the deterministic fallback
round). -/
theorem c13_pathwise (F : Family K α) {ε : ℝ} (hε : 0 < ε) (ℓ₁ u₁ : ℕ → Fin K → ℕ → ℝ)
    (hw : Width (ℓ₁ (Mc ε)) (u₁ (Mc ε))) : ¬ Entered F ε ℓ₁ u₁ (Mc ε + 1) :=
  fun h => h (Mc ε) (Nat.lt_succ_self _) (c12_finite F hε hw)

/-- At `ε = 0`, correctness of an action means its retained set contains a global maximiser
(`cor:c13-exact`, last sentence). -/
lemma correct_zero_iff (F : Family K α) (θ : Fin K → ℝ) (a : α) :
    Correct F 0 θ a ↔ ∃ y ∈ F.S a, θ y = thetaStar θ := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_max θ
    by_cases hjS : j ∈ F.S a
    · exact ⟨j, hjS, hj⟩
    · obtain ⟨y, hy, hle⟩ := h j hjS
      exact ⟨y, hy, le_antisymm (le_thetaStar θ y) (by linarith)⟩
  · rintro ⟨y, hy, he⟩ z _
    exact ⟨y, hy, by linarith [le_thetaStar θ z]⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (ℓ u : Ω → ℕ → Fin K → ℕ → ℝ)

/-- The event that epoch `h` is entered. -/
def EntSet (h : ℕ) : Set Ω := {ω | Entered F ε (ℓ ω) (u ω) h}

/-- Call `(i, m)` of epoch `h` is entered (given that the epoch is). -/
abbrev QE (h : ℕ) (i : Fin K) (m : ℕ) : Set Ω :=
  QSet F ε (fun ω => ℓ ω h) (fun ω => u ω h) i m

/-- Call `(i, m)` of epoch `h` fails to cover. -/
abbrev BE (h : ℕ) (i : Fin K) (m : ℕ) : Set Ω :=
  BadSet θ (fun ω => ℓ ω h) (fun ω => u ω h) i m

/-- The epoch coverage event `𝒢_h`. -/
abbrev GE (h : ℕ) : Set Ω := GoodSet F ε θ (fun ω => ℓ ω h) (fun ω => u ω h) h

/-- Conditional on epoch entry, `𝒢_h` fails with probability at most `ζ_h`. -/
lemma epoch_bad {δ : ℝ} (hδ : 0 < δ) (h : ℕ)
    (hcov : ∀ i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h)) :
    μ (EntSet F ε ℓ u h ∩ (GE F ε θ ℓ u h)ᶜ) ≤
      ENNReal.ofReal (zetaE δ h) * μ (EntSet F ε ℓ u h) := by
  have := good_prob μ F ε θ (fun ω => ℓ ω h) (fun ω => u ω h) (EntSet F ε ℓ u h) h
    (etaE_pos K hδ h).le hcov
  rwa [card_mul_etaE] at this

/-- **`thm:c13-safe` (Safety across epochs).**  `hcov` is the conditional coverage of each
reached call, averaged: relative to entry of epoch `h`, an entered call fails to cover with
probability at most `η_h`.  Then the probability that at any reached decision round of any
entered epoch some incorrect action passes the test (in particular: of ever returning an
incorrect action) is at most `∑_h ζ_h = δ/15 < δ`.  No sign condition on `ε` and no separation
assumption is used; epochs need not be independent. -/
theorem c13_safe [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h)) :
    μ {ω | ∃ h, Entered F ε (ℓ ω) (u ω) h ∧ ∃ m, m ≤ h ∧ NoRet F ε (ℓ ω h) (u ω h) m ∧
        ∃ a, Passes F ε (dec ε (ℓ ω h) (u ω h) m) a ∧ ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧
    HasSum (zetaE δ) (δ / 15) ∧ δ / 15 < δ := by
  refine ⟨?_, hasSum_zetaE δ, by linarith⟩
  have hsub : {ω | ∃ h, Entered F ε (ℓ ω) (u ω) h ∧ ∃ m, m ≤ h ∧ NoRet F ε (ℓ ω h) (u ω h) m ∧
        ∃ a, Passes F ε (dec ε (ℓ ω h) (u ω h) m) a ∧ ¬ Correct F ε θ a}
      ⊆ ⋃ h, EntSet F ε ℓ u h ∩ (GE F ε θ ℓ u h)ᶜ := by
    rintro ω ⟨h, hE, m, hm, hnr, a, hp, hc⟩
    simp only [Set.mem_iUnion]
    exact ⟨h, hE, fun hG => hc ((safe_on_good F ε θ (ℓ ω h) (u ω h) hθ hG hm hnr).2 a hp)⟩
  calc _ ≤ μ (⋃ h, EntSet F ε ℓ u h ∩ (GE F ε θ ℓ u h)ᶜ) := measure_mono hsub
    _ ≤ ∑' h, μ (EntSet F ε ℓ u h ∩ (GE F ε θ ℓ u h)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' h, ENNReal.ofReal (zetaE δ h) := by
        refine ENNReal.tsum_le_tsum fun h => (epoch_bad μ F ε θ ℓ u hδ h (hcov h)).trans ?_
        calc ENNReal.ofReal (zetaE δ h) * μ (EntSet F ε ℓ u h)
            ≤ ENNReal.ofReal (zetaE δ h) * 1 := mul_le_mul' le_rfl prob_le_one
          _ = _ := mul_one _
    _ = ENNReal.ofReal (δ / 15) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun h => (zetaE_pos hδ h).le)
          (hasSum_zetaE δ).summable, (hasSum_zetaE δ).tsum_eq]

/-- For `h ≥ H`, entering epoch `h+1` forces the failure of `𝒢_h`. -/
lemma entered_succ_subset (hε : 0 ≤ ε) (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h)) {h : ℕ} (hH : kIdx (Gsep F ε θ) ≤ h) :
    EntSet F ε ℓ u (h + 1) ⊆ EntSet F ε ℓ u h ∩ (GE F ε θ ℓ u h)ᶜ := by
  intro ω hω
  refine ⟨fun h' hh' => hω h' (Nat.lt_succ_of_lt hh'), fun hG => ?_⟩
  obtain ⟨m, hm, hr⟩ := (c13_progress F θ hε hG0 hθ (hw ω h) hG).2 hH
  exact hω h (Nat.lt_succ_self h) ⟨m, hm.trans hH, hr⟩

/-- **`thm:c13-complete`, epoch tail** (`eq:c13-epoch-tail`, first part):
`Pr{epoch H+t is entered} ≤ ρ^t`. -/
theorem c13_tail [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h)) (t : ℕ) :
    μ (EntSet F ε ℓ u (kIdx (Gsep F ε θ) + t)) ≤ ENNReal.ofReal (rhoE δ ^ t) := by
  have hρ : 0 ≤ rhoE δ := by unfold rhoE; positivity
  induction t with
  | zero => rw [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  | succ t ih =>
    calc μ (EntSet F ε ℓ u (kIdx (Gsep F ε θ) + (t + 1)))
        ≤ μ (EntSet F ε ℓ u (kIdx (Gsep F ε θ) + t) ∩ (GE F ε θ ℓ u (kIdx (Gsep F ε θ) + t))ᶜ) :=
          measure_mono (entered_succ_subset F ε θ ℓ u hε hG0 hθ hw (Nat.le_add_right _ _))
      _ ≤ ENNReal.ofReal (zetaE δ (kIdx (Gsep F ε θ) + t)) *
            μ (EntSet F ε ℓ u (kIdx (Gsep F ε θ) + t)) := epoch_bad μ F ε θ ℓ u hδ _ (hcov _)
      _ ≤ ENNReal.ofReal (rhoE δ) * ENNReal.ofReal (rhoE δ ^ t) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (zetaE_le_rho hδ.le _)) ih
      _ = ENNReal.ofReal (rhoE δ ^ (t + 1)) := by
          rw [← ENNReal.ofReal_mul hρ, pow_succ, mul_comm]

/-- **`thm:c13-complete`, almost-sure return.**  When `G > 0` the event that every epoch is
entered (the policy never returns) is null. -/
theorem c13_as_return [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h)) :
    μ (⋂ h, EntSet F ε ℓ u h) = 0 := by
  have hρ0 : 0 ≤ rhoE δ := by unfold rhoE; positivity
  have hρ1 : rhoE δ < 1 := by unfold rhoE; linarith
  have htend : Tendsto (fun t : ℕ => ENNReal.ofReal (rhoE δ ^ t)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    simpa using this
  exact le_antisymm (ge_of_tendsto' htend fun t =>
    (measure_mono (Set.iInter_subset _ (kIdx (Gsep F ε θ) + t))).trans
      (c13_tail μ F ε θ ℓ u hδ hε hG0 hθ hw hcov t)) zero_le

/-- Reach-probability profile: `1` for `h ≤ H`, `ρ^{h-H}` afterwards. -/
def pE (ρ : ℝ) (H h : ℕ) : ℝ := if h ≤ H then 1 else ρ ^ (h - H)

lemma pE_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (H h : ℕ) : 0 ≤ pE ρ H h := by
  unfold pE; split_ifs
  · norm_num
  · exact pow_nonneg hρ _

lemma ent_le_pE [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h)) (h : ℕ) :
    μ (EntSet F ε ℓ u h) ≤ ENNReal.ofReal (pE (rhoE δ) (kIdx (Gsep F ε θ)) h) := by
  unfold pE
  by_cases hh : h ≤ kIdx (Gsep F ε θ)
  · rw [if_pos hh, ENNReal.ofReal_one]; exact prob_le_one
  · rw [if_neg hh]
    have := c13_tail μ F ε θ ℓ u hδ hε hG0 hθ hw hcov (h - kIdx (Gsep F ε θ))
    rwa [show kIdx (Gsep F ε θ) + (h - kIdx (Gsep F ε θ)) = h by omega] at this

/-- Splitting a `pE`-weighted sum into the head `h ≤ H` and the geometric tail. -/
lemma sum_pE_le {ρ : ℝ} (hρ : 0 ≤ ρ) (H n : ℕ) (a : ℕ → ℝ) (ha : ∀ h, 0 ≤ a h) :
    ∑ h ∈ range n, pE ρ H h * a h ≤
      ∑ h ∈ range (H + 1), a h + ∑ t ∈ range n, ρ ^ (t + 1) * a (H + 1 + t) := by
  calc ∑ h ∈ range n, pE ρ H h * a h
      ≤ ∑ h ∈ range (H + 1 + n), pE ρ H h * a h :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun h _ _ => mul_nonneg (pE_nonneg hρ H h) (ha h))
    _ = _ := by
        rw [sum_range_add]
        congr 1
        · refine sum_congr rfl fun h hh => ?_
          rw [pE, if_pos (Nat.lt_succ_iff.1 (mem_range.1 hh)), one_mul]
        · refine sum_congr rfl fun t _ => ?_
          rw [pE, if_neg (by omega), show H + 1 + t - H = t + 1 by omega]

lemma geo_sum_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ t ∈ range n, ρ ^ (t + 1) ≤ ρ / (1 - ρ) := by
  have := sum_le_hasSum (range n) (fun i _ => pow_nonneg hρ0 i)
    (hasSum_geometric_of_lt_one hρ0 hρ1)
  simp_rw [pow_succ]
  rw [← sum_mul]
  calc (∑ t ∈ range n, ρ ^ t) * ρ ≤ (1 - ρ)⁻¹ * ρ := mul_le_mul_of_nonneg_right this hρ0
    _ = ρ / (1 - ρ) := by rw [div_eq_mul_inv, mul_comm]

lemma geo_sum_le2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ t ∈ range n, ((t : ℝ) + 1) * ρ ^ (t + 1) ≤ ρ / (1 - ρ) ^ 2 := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ)
    (by rw [Real.norm_of_nonneg hρ0]; exact hρ1)
  have := sum_le_hasSum (range (n + 1))
    (fun i _ => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hρ0 i)) hs
  rw [sum_range_succ'] at this
  simpa using this

/-- **`thm:c13-complete`, expected number of epochs** (`eq:c13-epoch-tail`, second part):
`E T ≤ H + 1 + ρ/(1-ρ)`, where `T = ∑_h 1{epoch h entered}` is the number of epochs executed.
(`hEm`: the entry events are measurable.) -/
theorem c13_epochs [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (hEm : ∀ h, MeasurableSet (EntSet F ε ℓ u h))
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h)) :
    ∫⁻ ω, ∑' h, (EntSet F ε ℓ u h).indicator (1 : Ω → ℝ≥0∞) ω ∂μ ≤
      ENNReal.ofReal (kIdx (Gsep F ε θ) + 1 + rhoE δ / (1 - rhoE δ)) := by
  have hρ0 : 0 ≤ rhoE δ := by unfold rhoE; positivity
  have hρ1 : rhoE δ < 1 := by unfold rhoE; linarith
  rw [lintegral_tsum (fun h => (measurable_one.indicator (hEm h)).aemeasurable)]
  simp_rw [lintegral_indicator_one (hEm _)]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  calc ∑ h ∈ range n, μ (EntSet F ε ℓ u h)
      ≤ ∑ h ∈ range n, ENNReal.ofReal (pE (rhoE δ) (kIdx (Gsep F ε θ)) h) :=
        sum_le_sum fun h _ => ent_le_pE μ F ε θ ℓ u hδ hε hG0 hθ hw hcov h
    _ = ENNReal.ofReal (∑ h ∈ range n, pE (rhoE δ) (kIdx (Gsep F ε θ)) h) :=
        (ENNReal.ofReal_sum_of_nonneg fun h _ => pE_nonneg hρ0 _ h).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 := sum_pE_le hρ0 (kIdx (Gsep F ε θ)) n (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at h1
        have h2 := geo_sum_le hρ0 hρ1 n
        push_cast at h1
        linarith

/-! ### Cost of an epoch -/

lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

lemma log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num

/-- `A_h = log(8/η_h) + 1 ≥ 4 (h+1) log 2`. -/
lemma etaE_log_ge (K : ℕ) [NeZero K] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ℕ) :
    4 * ((h : ℝ) + 1) * Real.log 2 ≤ Real.log (8 / etaE K δ h) + 1 := by
  have hK := cast_K_ge_one K
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have e : (16 : ℝ) ^ (h + 1) ≤ 8 / etaE K δ h := by
    rw [le_div_iff₀ (etaE_pos K hδ h)]
    have : (16 : ℝ) ^ (h + 1) * etaE K δ h = δ / (K * (h + 1)) := by
      unfold etaE zetaE; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have l16 : Real.log ((16 : ℝ) ^ (h + 1)) = 4 * ((h : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_pow, log_sixteen]; push_cast; ring
  have := Real.log_le_log (by positivity) e
  linarith

/-- `B_{i,h}(η) ≤ (5/2) 4^{h-q} B_{i,q}(η)` when `A = log(8/η)+1 ≥ 4 (h+1) log 2`. -/
lemma Bc_ratio {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (q d : ℕ)
    (hA : 4 * (((q + d : ℕ) : ℝ) + 1) * Real.log 2 ≤ Real.log (8 / η) + 1) :
    Bc η s (q + d) ≤ 5 / 2 * 4 ^ d * Bc η s q := by
  have hDq := Dsc_pos hs q
  have hD := Dsc_le_pow hs q d
  have hl : Real.log (32 * Dsc s (q + d)) ≤ Real.log (32 * Dsc s q) + d * (2 * Real.log 2) := by
    have h1 := Real.log_le_log (by linarith [Dsc_pos hs (q + d)])
      (by linarith : 32 * Dsc s (q + d) ≤ 4 ^ d * (32 * Dsc s q))
    have h2 : Real.log (4 ^ d * (32 * Dsc s q))
        = d * Real.log 4 + Real.log (32 * Dsc s q) := by
      rw [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < 32 * Dsc s q).ne', Real.log_pow]
    rw [h2, log_four] at h1
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbq := brk_ge (η := η) hs q
  have hb1 : brk η s (q + d) ≤ brk η s q + 3 * (d * (2 * Real.log 2)) := by
    unfold brk; linarith
  have hd : (d : ℝ) * Real.log 2 ≤ (((q + d : ℕ) : ℝ) + 1) * Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ hlog2.le
    push_cast
    linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hb : brk η s (q + d) + 1 / 8 ≤ 5 / 2 * (brk η s q + 1 / 8) := by
    linarith [log_eta_nonneg hη hη1]
  have hbpos := brk_pos hη hη1 hs (q + d)
  have := mul_le_mul hD hb (by linarith) (by positivity : (0 : ℝ) ≤ 4 ^ d * Dsc s q)
  unfold Bc
  linarith

/-- `ζ_h B_{i,h}(η_h) ≤ (5δ/32) B_{i,q}(η_h)` for `q ≤ h`. -/
lemma zeta_Bc_le (K : ℕ) [NeZero K] {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
    {q h : ℕ} (hq : q ≤ h) :
    zetaE δ h * Bc (etaE K δ h) s h ≤ 5 * δ / 32 * Bc (etaE K δ h) s q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h1 := Bc_ratio (etaE_pos K hδ (q + d)) (etaE_le_one K hδ hδ1 (q + d)) hs q d
    (etaE_log_ge K hδ hδ1 (q + d))
  have h2 : (4 : ℝ) ^ d ≤ 16 ^ (q + d) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 16) d).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hB := Bc_nonneg (etaE_pos K hδ (q + d)) (etaE_le_one K hδ hδ1 (q + d)) hs q
  unfold zetaE
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc δ * Bc (etaE K δ (q + d)) s (q + d)
      ≤ δ * (5 / 2 * 4 ^ d * Bc (etaE K δ (q + d)) s q) := mul_le_mul_of_nonneg_left h1 hδ.le
    _ ≤ δ * (5 / 2 * 16 ^ (q + d) * Bc (etaE K δ (q + d)) s q) := by
        apply mul_le_mul_of_nonneg_left _ hδ.le
        apply mul_le_mul_of_nonneg_right _ hB
        linarith
    _ = 5 * δ / 32 * Bc (etaE K δ (q + d)) s q * 16 ^ (q + d + 1) := by
        rw [pow_succ]; ring

/-- **`lem:c13-epoch-cost` (Conditional epoch cost).**  `ℓ₀ u₀` are the tables of epoch `h`,
`E` any event of its entry history (so that the conditional coverage and cost guarantees of the
coordinate routine hold relative to `E`: `hcov`, `hcost`).  Then the expected observation cost
of the whole epoch on `E` is at most `C_δ ∑_i B_{i,min{k_i,h}}(η_h)` times `Pr(E)`; this is the
statement "conditional on every entry history".  Good and bad histories together. -/
theorem c13_epoch_cost (ℓ₀ u₀ : Ω → Fin K → ℕ → ℝ) (E : Set Ω) (h : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i) (hw : ∀ ω, Width (ℓ₀ ω) (u₀ ω))
    (N : Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ i m, Measurable (N i m))
    (hcov : ∀ i m, m ≤ h → μ (E ∩ QSet F ε ℓ₀ u₀ i m ∩ BadSet θ ℓ₀ u₀ i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ E)
    (hcost : ∀ i m, m ≤ h → ∫⁻ ω in E, N i m ω ∂μ
      ≤ ENNReal.ofReal (Bc (etaE K δ h) (s i) m) * μ (E ∩ QSet F ε ℓ₀ u₀ i m)) :
    ∫⁻ ω in E, ∑ i, ∑ m ∈ range (h + 1), N i m ω ∂μ ≤
      ENNReal.ofReal (Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h)) * μ E := by
  have hη := etaE_pos K hδ h
  have hη1 := etaE_le_one K hδ hδ1 h
  have hζ := (zetaE_pos hδ h).le
  have gen := epoch_cost_generic μ F ε θ ℓ₀ u₀ hε hθ hw E h N hN hη.le
    (le_of_eq (card_mul_etaE K δ h)) (fun i m => Bc (etaE K δ h) (s i) m)
    (fun i m => Bc_nonneg hη hη1 (hs i) m) (fun i => min (kIdx (gI F ε θ i)) h)
    (by
      intro i hlt
      rcases le_total (kIdx (gI F ε θ i)) h with hkh | hkh
      · rw [min_eq_left hkh]; exact rad_kIdx_le (gI_pos F θ hG0 i)
      · rw [min_eq_right hkh] at hlt; exact absurd hlt (lt_irrefl _))
    hcov hcost
  refine gen.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  unfold Cdel
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h0 := sum_ite_le (fun m => Bc (etaE K δ h) (s i) m)
    (fun m => Bc_nonneg hη hη1 (hs i) m) hζ (min_le_right (kIdx (gI F ε θ i)) h)
  have h1 := sum_Bc_le hη hη1 (hs i) (min (kIdx (gI F ε θ i)) h)
  have h2 := mul_le_mul_of_nonneg_left (sum_Bc_le hη hη1 (hs i) h) hζ
  have h3 := zeta_Bc_le K hδ hδ1 (hs i) (min_le_right (kIdx (gI F ε θ i)) h)
  linarith

end c13

/-! ### Total cost of the restarted policy -/

section c13total

lemma sum_min (g : ℕ → ℝ) {k H d : ℕ} (hd : H + 1 = k + d) :
    ∑ h ∈ range (H + 1), g (min k h) = ∑ h ∈ range k, g h + d * g k := by
  rw [hd, sum_range_add]
  congr 1
  · exact sum_congr rfl fun h hh => by rw [min_eq_right (mem_range.1 hh).le]
  · rw [sum_congr rfl (fun x _ => by rw [min_eq_left (Nat.le_add_right k x)] :
      ∀ x ∈ range d, g (min k (k + x)) = g k)]
    simp

/-- `log(1/η_{H+j}) - log(1/η_H) = 4 j log 2 + log((H+j+1)/(H+1)) ≤ c₀ j`. -/
lemma log_eta_diff (K : ℕ) [NeZero K] {δ : ℝ} (hδ : 0 < δ) (H j : ℕ) :
    Real.log (8 / etaE K δ (H + j)) - Real.log (8 / etaE K δ H) ≤ c0 * j := by
  have hK := cast_K_ge_one K
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have e : 8 / etaE K δ (H + j)
      = 8 / etaE K δ H * ((16 : ℝ) ^ j * (((H : ℝ) + j + 1) / ((H : ℝ) + 1))) := by
    unfold etaE zetaE
    push_cast
    rw [show H + j + 1 = H + 1 + j by ring, pow_add]
    field_simp
  have hpos1 : 0 < 8 / etaE K δ H := div_pos (by norm_num) (etaE_pos K hδ H)
  have hr : 0 < ((H : ℝ) + j + 1) / ((H : ℝ) + 1) := by positivity
  rw [e, Real.log_mul hpos1.ne' (by positivity), Real.log_mul (by positivity) hr.ne',
    Real.log_pow, log_sixteen]
  have h1 := Real.log_le_sub_one_of_pos hr
  have h2 : ((H : ℝ) + j + 1) / ((H : ℝ) + 1) - 1 ≤ j := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
  unfold c0
  linarith

lemma c0_pos : 0 < c0 := by
  unfold c0; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Epochs `h ≤ H`: `∑_{h ≤ H} B_{i,min{k,h}}(η_h) ≤ (H - k + 2) B_{i,k}(η_H)`. -/
lemma head_sum (K : ℕ) [NeZero K] {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) {k H : ℕ}
    (hk : k ≤ H) :
    ∑ h ∈ range (H + 1), Bc (etaE K δ h) s (min k h) ≤ ((H : ℝ) - k + 2) * Bc (etaE K δ H) s k := by
  have hη := etaE_pos K hδ H
  have hη1 := etaE_le_one K hδ hδ1 H
  calc ∑ h ∈ range (H + 1), Bc (etaE K δ h) s (min k h)
      ≤ ∑ h ∈ range (H + 1), Bc (etaE K δ H) s (min k h) :=
        sum_le_sum fun h hh =>
          Bc_anti_eta hη (etaE_anti K hδ (Nat.lt_succ_iff.1 (mem_range.1 hh))) hs _
    _ = ∑ h ∈ range k, Bc (etaE K δ H) s h + ((H + 1 - k : ℕ) : ℝ) * Bc (etaE K δ H) s k :=
        sum_min (fun h => Bc (etaE K δ H) s h) (d := H + 1 - k) (by omega)
    _ ≤ _ := by
        have := sum_Bc_lt hη hη1 hs k
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith

/-- The explicit per-terminal term of `eq:c13-total`. -/
def totalTerm (K : ℕ) (δ s : ℝ) (H k : ℕ) : ℝ :=
  ((H : ℝ) - k + 2 + rhoE δ / (1 - rhoE δ)) * Bc (etaE K δ H) s k
    + 128 * Dsc s k * c0 * (rhoE δ / (1 - rhoE δ) ^ 2)

lemma per_terminal (K : ℕ) [NeZero K] {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
    {k H : ℕ} (hk : k ≤ H) (n : ℕ) :
    ∑ h ∈ range n, pE (rhoE δ) H h * Bc (etaE K δ h) s (min k h) ≤ totalTerm K δ s H k := by
  have hρ0 : 0 ≤ rhoE δ := by unfold rhoE; positivity
  have hρ1 : rhoE δ < 1 := by unfold rhoE; linarith
  have h1 := sum_pE_le hρ0 H n (fun h => Bc (etaE K δ h) s (min k h))
    (fun h => Bc_nonneg (etaE_pos K hδ h) (etaE_le_one K hδ hδ1 h) hs _)
  have h2 := head_sum K hδ hδ1 hs hk
  have hB := Bc_nonneg (etaE_pos K hδ H) (etaE_le_one K hδ hδ1 H) hs k
  have hD := Dsc_pos hs k
  have hc0 := c0_pos
  have h3 : ∑ t ∈ range n, rhoE δ ^ (t + 1) * Bc (etaE K δ (H + 1 + t)) s (min k (H + 1 + t))
      ≤ ∑ t ∈ range n, (rhoE δ ^ (t + 1) * Bc (etaE K δ H) s k
          + 128 * Dsc s k * c0 * (((t : ℝ) + 1) * rhoE δ ^ (t + 1))) := by
    refine sum_le_sum fun t _ => ?_
    rw [min_eq_left (by omega), Nat.add_assoc]
    have hd := log_eta_diff K hδ H (1 + t)
    have ha := Bc_affine (etaE K δ H) (etaE K δ (H + (1 + t))) s k
    have hp := pow_nonneg hρ0 (t + 1)
    have hb : Bc (etaE K δ (H + (1 + t))) s k
        ≤ Bc (etaE K δ H) s k + 128 * Dsc s k * (c0 * ((t : ℝ) + 1)) := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 128 * Dsc s k)
      push_cast at this
      linarith
    calc rhoE δ ^ (t + 1) * Bc (etaE K δ (H + (1 + t))) s k
        ≤ rhoE δ ^ (t + 1) * (Bc (etaE K δ H) s k + 128 * Dsc s k * (c0 * ((t : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hb hp
      _ = _ := by ring
  rw [sum_add_distrib, ← sum_mul, ← mul_sum] at h3
  have g1 := mul_le_mul_of_nonneg_right (geo_sum_le hρ0 hρ1 n) hB
  have g2 := mul_le_mul_of_nonneg_left (geo_sum_le2 hρ0 hρ1 n)
    (by positivity : (0 : ℝ) ≤ 128 * Dsc s k * c0)
  unfold totalTerm
  linarith

lemma totalTerm_nonneg (K : ℕ) [NeZero K] {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
    {k H : ℕ} (hk : k ≤ H) : 0 ≤ totalTerm K δ s H k := by
  have := per_terminal K hδ hδ1 hs hk 0
  simpa using this

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) (ℓ u : Ω → ℕ → Fin K → ℕ → ℝ)

/-- **`thm:c13-total` (Expected cost without a final-tolerance logarithm), `eq:c13-total`.**
`N h i m` is the observation count of call `(i, m)` of epoch `h` (zero if the epoch is not
entered, `hN0`), `τ = Ninit + ∑_h ∑_{i, m ≤ h} N h i m`.  `hcov`/`hcost` are the coordinate
routine's conditional coverage and cost guarantees, averaged over the epoch-entry event.  If
`G > 0`, then
`E τ ≤ Ninit + C_δ ∑_i [(H - k_i + 2 + ρ/(1-ρ)) B_{i,k_i}(η_H) + 128 D_{i,k_i} c₀ ρ/(1-ρ)²]`.
All calls of all epochs (failed ones included) are counted; epoch length and epoch success are
not assumed independent. -/
theorem c13_total [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (N : ℕ → Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ h i m, Measurable (N h i m)) {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) (hEm : ∀ h, MeasurableSet (EntSet F ε ℓ u h))
    (hN0 : ∀ h i m ω, ω ∉ EntSet F ε ℓ u h → N h i m ω = 0)
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h))
    (hcost : ∀ h i m, m ≤ h → ∫⁻ ω in EntSet F ε ℓ u h, N h i m ω ∂μ
      ≤ ENNReal.ofReal (Bc (etaE K δ h) (s i) m) * μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m)) :
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' h, ∑ i, ∑ m ∈ range (h + 1), N h i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + Cdel δ *
        ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i))) := by
  have hρ0 : 0 ≤ rhoE δ := by unfold rhoE; positivity
  have hCd : 0 ≤ Cdel δ := by unfold Cdel; positivity
  have hf : ∀ h, Measurable (fun ω => ∑ i, ∑ m ∈ range (h + 1), N h i m ω) := fun h =>
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun m _ => hN h i m
  have hk := fun i => kIdx_gI_le_H F θ hG0 i
  have hT := fun i => totalTerm_nonneg K hδ hδ1 (hs i) (hk i)
  have hBn : ∀ h, 0 ≤ Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h) :=
    fun h => mul_nonneg hCd (sum_nonneg fun i _ =>
      Bc_nonneg (etaE_pos K hδ h) (etaE_le_one K hδ hδ1 h) (hs i) _)
  have hep : ∀ h, ∫⁻ ω, ∑ i, ∑ m ∈ range (h + 1), N h i m ω ∂μ ≤
      ENNReal.ofReal (pE (rhoE δ) (kIdx (Gsep F ε θ)) h *
        (Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h))) := by
    intro h
    have hz : ∫⁻ ω in (EntSet F ε ℓ u h)ᶜ, ∑ i, ∑ m ∈ range (h + 1), N h i m ω ∂μ = 0 := by
      rw [setLIntegral_congr_fun (hEm h).compl (g := fun _ => 0)
        (fun ω hω => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m _ =>
          hN0 h i m ω hω)]
      simp
    rw [← lintegral_add_compl _ (hEm h), hz, add_zero]
    refine (c13_epoch_cost μ F ε θ (fun ω => ℓ ω h) (fun ω => u ω h) (EntSet F ε ℓ u h) h hδ hδ1
      hε hG0 hθ s hs (fun ω => hw ω h) (N h) (hN h) (hcov h) (hcost h)).trans ?_
    rw [mul_comm (pE (rhoE δ) (kIdx (Gsep F ε θ)) h), ENNReal.ofReal_mul (hBn h)]
    exact mul_le_mul' le_rfl (ent_le_pE μ F ε θ ℓ u hδ hε hG0 hθ hw hcov h)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun h => (hf h).aemeasurable),
    ENNReal.ofReal_add hNi (mul_nonneg hCd (sum_nonneg fun i _ => hT i))]
  refine add_le_add le_rfl (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
  have e : ∑ h ∈ range n, pE (rhoE δ) (kIdx (Gsep F ε θ)) h *
        (Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h))
      = Cdel δ * ∑ i, ∑ h ∈ range n, pE (rhoE δ) (kIdx (Gsep F ε θ)) h *
          Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => by ring
  calc ∑ h ∈ range n, ∫⁻ ω, ∑ i, ∑ m ∈ range (h + 1), N h i m ω ∂μ
      ≤ ∑ h ∈ range n, ENNReal.ofReal (pE (rhoE δ) (kIdx (Gsep F ε θ)) h *
          (Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h))) :=
        sum_le_sum fun h _ => hep h
    _ = ENNReal.ofReal (∑ h ∈ range n, pE (rhoE δ) (kIdx (Gsep F ε θ)) h *
          (Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h))) :=
        (ENNReal.ofReal_sum_of_nonneg fun h _ =>
          mul_nonneg (pE_nonneg hρ0 _ h) (hBn h)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => per_terminal K hδ hδ1 (hs i) (hk i) n) hCd

/-- In the range `0 ≤ ε ≤ Γ₀` the gaps do not depend on `ε`:
`G = Γ₀` and `g_i = max{Γ₀, Δ_i}`. -/
lemma gaps_exact {ε : ℝ} (hεΓ : ε ≤ Gam0 F θ) :
    Gsep F ε θ = Gam0 F θ ∧ ∀ i, gI F ε θ i = max (Gam0 F θ) (gapD θ i) := by
  have h : Gsep F ε θ = Gam0 F θ := max_eq_right hεΓ
  exact ⟨h, fun i => by rw [gI, h]⟩

/-- **`cor:c13-exact` (Uniform bound down to zero tolerance).**  Fix a pool with `Γ₀ > 0`.  For
every `0 ≤ ε ≤ Γ₀` the restarted policy is `δ`-safe (error `≤ δ/15`), returns almost surely, and
its expected cost obeys `eq:c13-total` with `G = Γ₀`, `g_i = max{Γ₀, Δ_i}` — a bound that does
not depend on `ε`. -/
theorem c13_exact [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hΓ : 0 < Gam0 F θ) (hεΓ : ε ≤ Gam0 F θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i) (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (N : ℕ → Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ h i m, Measurable (N h i m)) {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) (hEm : ∀ h, MeasurableSet (EntSet F ε ℓ u h))
    (hN0 : ∀ h i m ω, ω ∉ EntSet F ε ℓ u h → N h i m ω = 0)
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h))
    (hcost : ∀ h i m, m ≤ h → ∫⁻ ω in EntSet F ε ℓ u h, N h i m ω ∂μ
      ≤ ENNReal.ofReal (Bc (etaE K δ h) (s i) m) * μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m)) :
    μ {ω | ∃ h, Entered F ε (ℓ ω) (u ω) h ∧ ∃ m, m ≤ h ∧ NoRet F ε (ℓ ω h) (u ω h) m ∧
        ∃ a, Passes F ε (dec ε (ℓ ω h) (u ω h) m) a ∧ ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧
    μ (⋂ h, EntSet F ε ℓ u h) = 0 ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' h, ∑ i, ∑ m ∈ range (h + 1), N h i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + Cdel δ *
        ∑ i, totalTerm K δ (s i) (kIdx (Gam0 F θ)) (kIdx (max (Gam0 F θ) (gapD θ i)))) := by
  obtain ⟨hG, hg⟩ := gaps_exact F θ hεΓ
  have hG0 : 0 < Gsep F ε θ := by rw [hG]; exact hΓ
  refine ⟨(c13_safe μ F ε θ ℓ u hδ hθ hcov).1,
    c13_as_return μ F ε θ ℓ u hδ hδ1 hε hG0 hθ hw hcov, ?_⟩
  have := c13_total μ F ε θ ℓ u hδ hδ1 hε hG0 hθ s hs hw N hN hNi hEm hN0 hcov hcost
  simp only [hG, hg] at this
  exact this

/-- **`cor:c13-exact`, zero-tolerance clause.**  At `ε = 0` every action that can pass (hence
the returned action) retains a global maximiser, except with probability at most `δ/15`. -/
theorem c13_exact_zero [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F 0 ℓ u h ∩ QE F 0 ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F 0 ℓ u h)) :
    μ {ω | ∃ h, Entered F 0 (ℓ ω) (u ω) h ∧ ∃ m, m ≤ h ∧ NoRet F 0 (ℓ ω h) (u ω h) m ∧
        ∃ a, Passes F 0 (dec 0 (ℓ ω h) (u ω h) m) a ∧ ¬ ∃ y ∈ F.S a, θ y = thetaStar θ}
      ≤ ENNReal.ofReal (δ / 15) := by
  have := (c13_safe μ F 0 θ ℓ u hδ hθ hcov).1
  simp only [correct_zero_iff] at this
  exact this

/-- Non-vacuity of the hypotheses of `c13_total` (and of the other `c13` results): with exact
intervals `ℓ = u = θ` and zero charged cost, every hypothesis (`hw`, `hEm`, `hN0`, `hcov`,
`hcost`) holds, on any probability space. -/
theorem c13_total_nonvacuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∫⁻ _ω : Ω, (ENNReal.ofReal 0 + ∑' h : ℕ, ∑ _i : Fin K, ∑ _m ∈ range (h + 1), (0 : ℝ≥0∞)) ∂μ ≤
      ENNReal.ofReal (0 + Cdel δ *
        ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i))) := by
  refine c13_total μ F ε θ (fun _ _ i _ => θ i) (fun _ _ i _ => θ i) hδ hδ1 hε hG0 hθ s hs
    (fun _ _ i m => by simpa using (mul_pos two_pos (rad_pos m)).le)
    (fun _ _ _ _ => 0) (fun _ _ _ => measurable_const) le_rfl
    (fun h => MeasurableSet.const _) (fun _ _ _ _ _ => rfl) ?_ ?_
  · intro h i m _
    have : BE θ (fun (_ : Ω) _ i _ => θ i) (fun _ _ i _ => θ i) h i m = ∅ := by
      ext ω; simp [BadSet, Covers]
    rw [this, Set.inter_empty, measure_empty]
    exact zero_le
  · intro h i m _
    simp

end c13total

/-! ## No universal exact completion at a tie (`prop:c13-tie`) -/

section tie

/-- Bernoulli(`p`) on `ℝ` (with `p` clamped to `[0,1]` so that it is always a probability
measure). -/
def bern (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - max 0 (min p 1)) • Measure.dirac 0
    + ENNReal.ofReal (max 0 (min p 1)) • Measure.dirac 1

instance (p : ℝ) : IsProbabilityMeasure (bern p) := ⟨by
  have h0 : (0 : ℝ) ≤ max 0 (min p 1) := le_max_left _ _
  have h1 : max 0 (min p 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp⟩

lemma bern_zero {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : bern p {0} = ENNReal.ofReal (1 - p) := by
  have e : max 0 (min p 1) = p := by rw [min_eq_left h1, max_eq_right h0]
  simp [bern, e]

/-- A sequential procedure for `K` terminals in tape form.  `u` is the internal randomness and
`x i n` the `n`-th observation of terminal `i`; `out u x` is `none` if the procedure never
returns and `some (a, N)` if it returns the singleton action `a` after `N i` observations of
each terminal `i`.  `stable` is non-anticipation: the outcome only depends on the observations
actually read (the first `N i` entries of each tape). -/
structure TapeProc (K : ℕ) (U : Type*) where
  out : U → (Fin K → ℕ → ℝ) → Option (Fin K × (Fin K → ℕ))
  stable : ∀ u x x' a N, out u x = some (a, N) → (∀ i n, n < N i → x' i n = x i n) →
    out u x' = some (a, N)

omit [NeZero K] in
/-- The all-zero deterministic instance: every observation is `0`. -/
def zeroTape : Fin K → ℕ → ℝ := fun _ _ => 0

omit [NeZero K] in
/-- The instance where terminal `i` has tape `y` and all other terminals are identically `0`. -/
def altTape (i : Fin K) (y : ℕ → ℝ) : Fin K → ℕ → ℝ := fun j => if j = i then y else fun _ => 0

/-- Likelihood step of `prop:c13-tie`: at the zero instance, the probability of returning another
terminal than `i` after at most `n₀` observations of `i` is at most `δ` (let `p ↓ 0` in
`δ ≥ E₀[1_{A_i} (1-p)^{N_i}]`). -/
lemma tie_step {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (P : TapeProc K U) {δ : ℝ} (hδ0 : 0 ≤ δ) (i : Fin K) (n0 : ℕ)
    (hsafe : ∀ p, 0 < p → p < 1 →
      (ν.prod (Measure.infinitePi fun _ : ℕ => bern p))
        {z | ∃ a N, P.out z.1 (altTape i z.2) = some (a, N) ∧ a ≠ i} ≤ ENNReal.ofReal δ) :
    ν {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i ∧ N i ≤ n0} ≤ ENNReal.ofReal δ := by
  set A0 : Set U := {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i ∧ N i ≤ n0} with hA0
  have key : ∀ p, 0 < p → p < 1 → ν A0 * ENNReal.ofReal ((1 - p) ^ n0) ≤ ENNReal.ofReal δ := by
    intro p hp0 hp1
    have hsub : A0 ×ˢ (Set.pi (↑(Finset.range n0)) (fun _ : ℕ => ({0} : Set ℝ))) ⊆
        {z | ∃ a N, P.out z.1 (altTape i z.2) = some (a, N) ∧ a ≠ i} := by
      rintro ⟨u, y⟩ ⟨⟨a, N, h1, h2, h3⟩, hy⟩
      refine ⟨a, N, P.stable u zeroTape (altTape i y) a N h1 ?_, h2⟩
      intro j n hn
      by_cases hj : j = i
      · subst hj
        have hyn : y n = 0 := by
          have := hy n (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
          simpa using this
        simp [altTape, zeroTape, hyn]
      · simp [altTape, zeroTape, hj]
    have hm := measure_mono (μ := ν.prod (Measure.infinitePi fun _ : ℕ => bern p)) hsub
    rw [Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton 0)] at hm
    simp only [bern_zero hp0.le hp1.le, prod_const, card_range] at hm
    rw [ENNReal.ofReal_pow (by linarith)]
    exact hm.trans (hsafe p hp0 hp1)
  by_contra hcon
  push Not at hcon
  have ha : δ < (ν A0).toReal := by
    rwa [ENNReal.ofReal_lt_iff_lt_toReal hδ0 (measure_ne_top _ _)] at hcon
  have ha1 : (ν A0).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : ν A0 ≤ 1)
    simpa using this
  have keyR : ∀ p, 0 < p → p < 1 → (ν A0).toReal * (1 - p) ^ n0 ≤ δ := by
    intro p hp0 hp1
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (key p hp0 hp1)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _),
      ENNReal.toReal_ofReal hδ0] at this
  set a := (ν A0).toReal with ha_def
  set p := min (1 / 2 : ℝ) ((a - δ) / (2 * (n0 + 1))) with hp
  have hn0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have hp0 : 0 < p := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) n0
  have h1 := keyR p hp0 hp1
  have hp2 : ((n0 : ℝ) + 1) * p ≤ (a - δ) / 2 := by
    have := min_le_right (1 / 2 : ℝ) ((a - δ) / (2 * (n0 + 1)))
    calc ((n0 : ℝ) + 1) * p ≤ ((n0 : ℝ) + 1) * ((a - δ) / (2 * (n0 + 1))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (a - δ) / 2 := by field_simp
  have h2 : a * (1 + n0 * (-p)) ≤ a * (1 + -p) ^ n0 :=
    mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
  rw [show (1 + -p : ℝ) = 1 - p by ring] at h2
  have h4 : a * (n0 * p) ≤ 1 * (n0 * p) :=
    mul_le_mul_of_nonneg_right ha1 (mul_nonneg hn0 hp0.le)
  linarith

/-- **`prop:c13-tie` (No universal exact completion at a tie).**  `K ≥ 2` singleton actions,
`δ < 1 - 1/K`.  Let `P` be any (possibly internally randomised, law `ν`) sequential procedure
in tape form.  Suppose it is `δ`-safe at zero tolerance on the instances "terminal `i` is iid
Bernoulli(`p`), all other terminals are deterministic `0`" (`0 < p < 1`; these are bounded iid
laws, and at zero tolerance the only correct singleton there is `i`).  Then it cannot return
almost surely at the all-zero instance.  No finiteness of the expected stopping time is assumed.
(`hmeas`: the events "returns `a` at the zero instance" are measurable.) -/
theorem c13_tie {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (P : TapeProc K U) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 - 1 / K)
    (hmeas : ∀ a, MeasurableSet {u | ∃ N, P.out u zeroTape = some (a, N)})
    (hsafe : ∀ i, ∀ p, 0 < p → p < 1 →
      (ν.prod (Measure.infinitePi fun _ : ℕ => bern p))
        {z | ∃ a N, P.out z.1 (altTape i z.2) = some (a, N) ∧ a ≠ i} ≤ ENNReal.ofReal δ) :
    ¬ (∀ᵐ u ∂ν, (P.out u zeroTape).isSome) := by
  intro hret
  classical
  set R : Fin K → Set U := fun a => {u | ∃ N, P.out u zeroTape = some (a, N)} with hR
  -- the probability of returning something else than `i` is at most `δ`
  have hA : ∀ i, ν {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i} ≤ ENNReal.ofReal δ := by
    intro i
    have hmono : Monotone (fun n0 : ℕ =>
        {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i ∧ N i ≤ n0}) := by
      rintro n m hnm u ⟨a, N, h1, h2, h3⟩
      exact ⟨a, N, h1, h2, h3.trans hnm⟩
    have hU : {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i} =
        ⋃ n0 : ℕ, {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i ∧ N i ≤ n0} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨a, N, h1, h2⟩; exact ⟨N i, a, N, h1, h2, le_rfl⟩
      · rintro ⟨_, a, N, h1, h2, _⟩; exact ⟨a, N, h1, h2⟩
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n0 => tie_step ν P hδ0 i n0 (hsafe i)
  have hpd : ∀ s : Finset (Fin K), Set.PairwiseDisjoint (↑s) R := by
    intro s a _ b _ hab
    refine Set.disjoint_left.2 ?_
    rintro u ⟨N, h1⟩ ⟨N', h2⟩
    rw [h1] at h2
    exact hab (Prod.mk.inj (Option.some.inj h2)).1
  have hAi : ∀ i, {u | ∃ a N, P.out u zeroTape = some (a, N) ∧ a ≠ i}
      = ⋃ a ∈ (univ : Finset (Fin K)).erase i, R a := by
    intro i
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_erase, mem_univ, and_true, hR, exists_prop]
    constructor
    · rintro ⟨a, N, h1, h2⟩; exact ⟨a, h2, N, h1⟩
    · rintro ⟨a, h2, N, h1⟩; exact ⟨a, N, h1, h2⟩
  have htot : ν (⋃ a ∈ (univ : Finset (Fin K)), R a) = 1 := by
    have hae : ∀ᵐ u ∂ν, u ∈ ⋃ a ∈ (univ : Finset (Fin K)), R a := by
      filter_upwards [hret] with u hu
      obtain ⟨⟨a, N⟩, h⟩ := Option.isSome_iff_exists.1 hu
      simp only [Set.mem_iUnion]
      exact ⟨a, mem_univ a, N, h⟩
    have heq : (⋃ a ∈ (univ : Finset (Fin K)), R a : Set U) =ᵐ[ν] Set.univ :=
      Filter.eventuallyEq_univ.2 hae
    rw [measure_congr heq, measure_univ]
  rw [measure_biUnion_finset (hpd _) (fun a _ => hmeas a)] at htot
  have hsum1 : ∑ a, (ν (R a)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), htot]; simp
  have hle : ∀ i, 1 - (ν (R i)).toReal ≤ δ := by
    intro i
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA i)
    rw [hAi i, measure_biUnion_finset (hpd _) (fun a _ => hmeas a),
      ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), ENNReal.toReal_ofReal hδ0,
      Finset.sum_erase_eq_sub (mem_univ i), hsum1] at h1
    exact h1
  have hK : (1 : ℝ) ≤ K := cast_K_ge_one K
  have hsumle : ∑ i : Fin K, (1 - (ν (R i)).toReal) ≤ ∑ _i : Fin K, δ :=
    sum_le_sum fun i _ => hle i
  rw [sum_sub_distrib, hsum1] at hsumle
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsumle
  have : δ * K < (1 - 1 / K) * K := mul_lt_mul_of_pos_right hδ (by linarith)
  rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ (by linarith : (K : ℝ) ≠ 0)] at this
  linarith

end tie

/-! ## Order bounds `eq:c12-order` and `eq:c13-order` with explicit absolute constants -/

section order

lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

lemma log_three_le : Real.log 3 ≤ 2 * Real.log 2 := by
  rw [← log_four]; exact Real.log_le_log (by norm_num) (by norm_num)

/-- Minimality of `k`: `D_{i,k} ≤ 32768 s/g² + 2048/g ≤ 32768 (s/g² + 1/g)`. -/
lemma Dsc_kIdx_le {g s : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hs : 0 ≤ s) :
    Dsc s (kIdx g) ≤ 32768 * (s / g ^ 2 + 1 / g) := by
  have hr := rad_pos (kIdx g)
  have hge := rad_kIdx_ge hg1
  have hsq : g ^ 2 ≤ 256 * rad (kIdx g) ^ 2 := by nlinarith
  have h1 : s / rad (kIdx g) ^ 2 ≤ 256 * (s / g ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc s = (s / g ^ 2) * g ^ 2 := by field_simp
      _ ≤ (s / g ^ 2) * (256 * rad (kIdx g) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (div_nonneg hs (by positivity))
      _ = 256 * (s / g ^ 2) * rad (kIdx g) ^ 2 := by ring
  have h2 : 1 / rad (kIdx g) ≤ 16 * (1 / g) := by
    rw [div_le_iff₀ hr]
    calc (1 : ℝ) = (1 / g) * g := by field_simp
      _ ≤ (1 / g) * (16 * rad (kIdx g)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * (1 / g) * rad (kIdx g) := by ring
  have h3 : (0 : ℝ) ≤ 1 / g := by positivity
  have h4 : 0 ≤ s / g ^ 2 := div_nonneg hs (by positivity)
  calc Dsc s (kIdx g) ≤ 128 * (s / rad (kIdx g) ^ 2 + 1 / rad (kIdx g)) := min_le_right _ _
    _ ≤ 32768 * (s / g ^ 2 + 1 / g) := by linarith

/-- `k log 2 ≤ log(1/g)` for `k = min{m : r_m ≤ g/8}`. -/
lemma kIdx_mul_log {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    (kIdx g : ℝ) * Real.log 2 ≤ Real.log (1 / g) := by
  have h := rad_kIdx_ge hg1
  unfold rad at h
  have h' : g ≤ (1 / 2 : ℝ) ^ kIdx g := by linarith
  have e : (2 : ℝ) ^ kIdx g * (1 / 2) ^ kIdx g = 1 := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ kIdx g ≤ 1 / g := by
    rw [le_div_iff₀ hg]
    calc (2 : ℝ) ^ kIdx g * g ≤ 2 ^ kIdx g * (1 / 2) ^ kIdx g :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 1 := e
  have := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at this

lemma DH_kIdx_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : DH (kIdx g) ≤ 128 / g ^ 2 := by
  have hr := rad_pos (kIdx g)
  have hge := rad_kIdx_ge hg1
  have hsq : g ^ 2 ≤ 256 * rad (kIdx g) ^ 2 := by nlinarith
  unfold DH
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma log_32DH_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    Real.log (32 * DH (kIdx g)) ≤ 12 * Real.log 2 + 2 * Real.log (1 / g) := by
  have h1 : 32 * DH (kIdx g) ≤ 2 ^ 12 * (1 / g) ^ 2 := by
    have := DH_kIdx_le hg hg1
    have e : (2 : ℝ) ^ 12 * (1 / g) ^ 2 = 32 * (128 / g ^ 2) := by field_simp; norm_num
    rw [e]; linarith
  have hpos : (0 : ℝ) < 32 * DH (kIdx g) := by linarith [DH_ge (kIdx g)]
  have hx : (0 : ℝ) < (1 / g) ^ 2 := by positivity
  have := Real.log_le_log hpos h1
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

/-- `H - k ≤ 1 + log₂(g/G)`, in the form `(H - k) log 2 ≤ log 2 + log(g/G)`. -/
lemma kIdx_sub_le {G g : ℝ} (hG : 0 < G) (hGg : G ≤ g) (hG1 : G ≤ 1) :
    ((kIdx G : ℝ) - kIdx g) * Real.log 2 ≤ Real.log 2 + Real.log (g / G) := by
  have hg : 0 < g := lt_of_lt_of_le hG hGg
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (kIdx_anti hG hGg)
  have h1 := rad_add (kIdx g) d
  rw [← hd] at h1
  have h2 := rad_kIdx_ge hG1
  have h3 := rad_kIdx_le hg
  have hx : (0 : ℝ) < 2 ^ d := by positivity
  have h4 : (2 : ℝ) ^ d ≤ 2 * (g / G) := by
    rw [mul_div_assoc', le_div_iff₀ hG]
    have := mul_le_mul_of_nonneg_right h2 hx.le
    nlinarith
  have hgG : 0 < g / G := div_pos hg hG
  have := Real.log_le_log hx h4
  rw [Real.log_pow, Real.log_mul two_ne_zero hgG.ne'] at this
  have e : (kIdx G : ℝ) - kIdx g = d := by rw [hd]; push_cast; ring
  rw [e]
  exact this

lemma log_K_delta_ge {δ : ℝ} (hK : 2 ≤ K) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    1 ≤ Real.log (K / δ) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h4 : (4 : ℝ) ≤ K / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have := Real.log_le_log (by norm_num) h4
  rw [log_four] at this
  linarith [log_two_gt_half]

/-- `C_* = O(log(K/δ) + log(1/ε))`. -/
lemma Cstar_le (hK : 2 ≤ K) {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Cstar K δ ε ≤ 7312 * (Real.log (K / δ) + Real.log (1 / ε)) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hM0 : (0 : ℝ) ≤ Mc ε := Nat.cast_nonneg _
  have hLe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hLK := log_K_delta_ge hK hδ hδ2
  have hMl := kIdx_mul_log hε hε1
  have hM2 : (Mc ε : ℝ) ≤ 2 * Real.log (1 / ε) := by
    have := mul_nonneg hM0 (by linarith [log_two_gt_half] : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
    nlinarith
  have hx1 : 0 < (K : ℝ) / δ := div_pos hKpos hδ
  have hx2 : 0 < (Mc ε : ℝ) + 1 := by linarith
  have hx3 : (0 : ℝ) < (1 / ε) ^ 2 := by positivity
  have e : 8 / etaC K δ ε = 2 ^ 9 * ((K : ℝ) / δ) * ((Mc ε : ℝ) + 1) * (1 / ε) ^ 2 := by
    unfold etaC zetaC; field_simp; norm_num
  have h1 : Real.log (8 / etaC K δ ε)
      ≤ 9 * Real.log 2 + Real.log (K / δ) + Mc ε + 2 * Real.log (1 / ε) := by
    rw [e, Real.log_mul (mul_pos (mul_pos (by norm_num) hx1) hx2).ne' hx3.ne',
      Real.log_mul (mul_pos (by norm_num) hx1).ne' hx2.ne',
      Real.log_mul (by norm_num) hx1.ne', Real.log_pow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hx2
    push_cast
    linarith
  have h2 := log_32DH_le hε hε1
  have h3 := log_three_le
  have h4 := log_two_lt_one
  unfold Cstar Qstar
  linarith

/-- **`thm:c12-cost`, order bound `eq:c12-order`** with an explicit absolute constant:
`2 C_* (1 + δ/64) ∑_i D_{i,k_i} ≤ C ∑_i (s_i/g_i² + 1/g_i)(log(K/δ) + log(1/ε))`,
`C = 3 · 7312 · 32768`. -/
theorem c12_order (F : Family K α) (hK : 2 ≤ K) {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (θ : Fin K → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (s : Fin K → ℝ)
    (hs : ∀ i, 0 ≤ s i) :
    2 * Cstar K δ ε * (1 + δ / 64) * ∑ i, Dsc (s i) (kIdx (gI F ε θ i)) ≤
      3 * 7312 * 32768 * ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
        (Real.log (K / δ) + Real.log (1 / ε)) := by
  have hgpos := fun i => lt_of_lt_of_le hε (eps_le_gI F ε θ i)
  have hC := Cstar_le hK hδ hδ2 hε hε1
  have hCpos : 0 < Cstar K δ ε := by
    unfold Cstar; linarith [Qstar_pos K hδ (by linarith) hε hε1]
  have hLe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hLK := log_K_delta_ge hK hδ hδ2
  have hD : ∑ i, Dsc (s i) (kIdx (gI F ε θ i))
      ≤ 32768 * ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Dsc_kIdx_le (hgpos i) (gI_le_one F ε θ hε1 hθ i) (hs i)
  have hD0 : 0 ≤ ∑ i, Dsc (s i) (kIdx (gI F ε θ i)) :=
    sum_nonneg fun i _ => (Dsc_pos (hs i) _).le
  have h1 := mul_le_mul hC hD hD0 (by linarith)
  have h0 := mul_nonneg hCpos.le hD0
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 + δ / 32 ≤ (3 : ℝ)) h0
  rw [← sum_mul]
  linarith

/-- `log(8/η_H) ≤ 7 log 2 + log(K/δ) + H + 4 H log 2`. -/
lemma log_etaE_le (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) (H : ℕ) :
    Real.log (8 / etaE K δ H)
      ≤ 7 * Real.log 2 + Real.log (K / δ) + H + 4 * H * Real.log 2 := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hx1 : 0 < (K : ℝ) / δ := div_pos hKpos hδ
  have hx2 : 0 < (H : ℝ) + 1 := by linarith
  have hx3 : (0 : ℝ) < 2 ^ (4 * (H + 1)) := by positivity
  have e : 8 / etaE K δ H = 2 ^ 3 * ((K : ℝ) / δ) * ((H : ℝ) + 1) * 2 ^ (4 * (H + 1)) := by
    have e16 : (16 : ℝ) ^ (H + 1) = 2 ^ (4 * (H + 1)) := by rw [pow_mul]; norm_num
    unfold etaE zetaE; rw [e16]; field_simp; norm_num
  rw [e, Real.log_mul (mul_pos (mul_pos (by norm_num) hx1) hx2).ne' hx3.ne',
    Real.log_mul (mul_pos (by norm_num) hx1).ne' hx2.ne',
    Real.log_mul (by norm_num) hx1.ne', Real.log_pow, Real.log_pow]
  have := Real.log_le_sub_one_of_pos hx2
  push_cast
  linarith

/-- Per-terminal order bound for `eq:c13-total`. -/
lemma totalTerm_le (hK : 2 ≤ K) {δ G g s : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hG : 0 < G)
    (hGg : G ≤ g) (hg1 : g ≤ 1) (hs : 0 ≤ s) :
    totalTerm K δ s (kIdx G) (kIdx g) ≤ 36480 * 32768 *
      ((s / g ^ 2 + 1 / g) * (1 + Real.log (g / G)) * (Real.log (K / δ) + Real.log (1 / G))) := by
  have hg : 0 < g := lt_of_lt_of_le hG hGg
  have hG1 : G ≤ 1 := hGg.trans hg1
  have hLG : 0 ≤ Real.log (1 / G) := Real.log_nonneg (by rw [le_div_iff₀ hG]; linarith)
  have hlg : 0 ≤ Real.log (g / G) := Real.log_nonneg (by rw [le_div_iff₀ hG]; linarith)
  have hLK := log_K_delta_ge hK hδ hδ2
  have hl2 := log_two_gt_half
  have hl2' := log_two_lt_one
  -- geometric constants
  have hρ0 : 0 < rhoE δ := by unfold rhoE; positivity
  have hρ1 : rhoE δ < 1 / 32 := by unfold rhoE; linarith
  have hr1 : rhoE δ / (1 - rhoE δ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hr2 : rhoE δ / (1 - rhoE δ) ^ 2 ≤ 1 := by
    rw [div_le_one (by nlinarith)]; nlinarith
  have hr2' : 0 ≤ rhoE δ / (1 - rhoE δ) ^ 2 := by
    apply div_nonneg hρ0.le; positivity
  -- epoch counts
  have hHk := kIdx_sub_le hG hGg hG1
  have hHk0 : (0 : ℝ) ≤ (kIdx G : ℝ) - kIdx g :=
    sub_nonneg.2 (Nat.cast_le.2 (kIdx_anti hG hGg))
  have hHk' : (kIdx G : ℝ) - kIdx g ≤ 2 + 2 * Real.log (g / G) := by
    have := mul_nonneg hHk0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
    nlinarith
  have hH0 : (0 : ℝ) ≤ kIdx G := Nat.cast_nonneg _
  have hHl := kIdx_mul_log hG hG1
  have hH2 : (kIdx G : ℝ) ≤ 2 * Real.log (1 / G) := by
    have := mul_nonneg hH0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
    nlinarith
  -- logarithmic bracket
  have h1 := log_etaE_le hK hδ (kIdx G)
  have hD0 := Dsc_pos hs (kIdx g)
  have h2 : Real.log (32 * Dsc s (kIdx g)) ≤ 12 * Real.log 2 + 2 * Real.log (1 / G) := by
    have ha := Real.log_le_log (by linarith : (0 : ℝ) < 32 * Dsc s (kIdx g))
      (by linarith [Dsc_le_DH s (kIdx g)] : 32 * Dsc s (kIdx g) ≤ 32 * DH (kIdx g))
    have hb := log_32DH_le hg hg1
    have hc : Real.log (1 / g) ≤ Real.log (1 / G) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hG hGg)
    linarith
  have h3 := log_three_le
  have hbrk : brk (etaE K δ (kIdx G)) s (kIdx g) + 1 / 8
      ≤ 56 * (Real.log (K / δ) + Real.log (1 / G)) := by
    unfold brk; linarith
  have hDW := Dsc_kIdx_le hg hg1 hs
  have hB : Bc (etaE K δ (kIdx G)) s (kIdx g)
      ≤ 7168 * (Real.log (K / δ) + Real.log (1 / G)) * Dsc s (kIdx g) := by
    have := mul_le_mul_of_nonneg_left hbrk hD0.le
    unfold Bc; linarith
  have hB0 := Bc_nonneg (etaE_pos K hδ (kIdx G)) (etaE_le_one K hδ (by linarith) (kIdx G)) hs
    (kIdx g)
  have hc0 : c0 ≤ 5 := by unfold c0; linarith
  have hL1 : 1 ≤ Real.log (K / δ) + Real.log (1 / G) := by linarith
  have t1 : ((kIdx G : ℝ) - kIdx g + 2 + rhoE δ / (1 - rhoE δ))
        * Bc (etaE K δ (kIdx G)) s (kIdx g)
      ≤ (5 * (1 + Real.log (g / G)))
        * (7168 * (Real.log (K / δ) + Real.log (1 / G)) * Dsc s (kIdx g)) :=
    mul_le_mul (by linarith) hB hB0 (by linarith)
  have t2 : 128 * Dsc s (kIdx g) * c0 * (rhoE δ / (1 - rhoE δ) ^ 2) ≤ 640 * Dsc s (kIdx g) := by
    have h := mul_le_mul hc0 hr2 hr2' (by norm_num : (0 : ℝ) ≤ 5)
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 128 * Dsc s (kIdx g))
    linarith
  have hLl : 1 ≤ (Real.log (K / δ) + Real.log (1 / G)) * (1 + Real.log (g / G)) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (K / δ) + Real.log (1 / G)) hlg
    linarith
  have t3 := mul_le_mul_of_nonneg_left hLl (by linarith : (0 : ℝ) ≤ 640 * Dsc s (kIdx g))
  have t4 := mul_le_mul_of_nonneg_right hDW
    (by linarith : (0 : ℝ) ≤ (Real.log (K / δ) + Real.log (1 / G)) * (1 + Real.log (g / G)))
  unfold totalTerm
  linarith

/-- **`thm:c13-total`, order bound `eq:c13-order`** with an explicit absolute constant:
`C_δ ∑_i [...] ≤ C ∑_i (s_i/g_i² + 1/g_i)(1 + log(g_i/G))(log(K/δ) + log(1/G))`,
`C = 3 · 36480 · 32768`. -/
theorem c13_order (F : Family K α) (hK : 2 ≤ K) {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hε1 : ε ≤ 1) (θ : Fin K → ℝ) (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Cdel δ * ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i)) ≤
      3 * 36480 * 32768 * ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
        (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
        (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)) := by
  have hT : ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i))
      ≤ 36480 * 32768 * ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
        (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
        (Real.log (K / δ) + Real.log (1 / Gsep F ε θ)) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => totalTerm_le hK hδ hδ2 hG0 (Gsep_le_gI F ε θ i)
      (gI_le_one F ε θ hε1 hθ i) (hs i)
  have hT0 : 0 ≤ ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i)) :=
    sum_nonneg fun i _ => totalTerm_nonneg K hδ (by linarith) (hs i) (kIdx_gI_le_H F θ hG0 i)
  have hCd : Cdel δ ≤ 3 := by unfold Cdel; linarith
  have := mul_le_mul_of_nonneg_right hCd hT0
  linarith

end order

/-! ## Assembled statements -/

section assembled

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- **`thm:c12-cost`, `eq:c12-order`, assembled**: under the hypotheses of `c12_cost` with
`K ≥ 2`, `δ < 1/2`,
`E τ ≤ Ninit + C ∑_i (s_i/g_i² + 1/g_i)(log(K/δ) + log(1/ε))` with the absolute constant
`C = 3 · 7312 · 32768`. -/
theorem c12_cost_order [IsProbabilityMeasure μ] (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ)
    (ℓ u : Ω → Fin K → ℕ → ℝ) (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ ω, Width (ℓ ω) (u ω))
    (N : Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ i m, Measurable (N i m)) {Ninit : ℝ} (hNi : 0 ≤ Ninit)
    (hcov : ∀ i m, m ≤ Mc ε →
      μ (QSet F ε ℓ u i m ∩ BadSet θ ℓ u i m) ≤ ENNReal.ofReal (etaC K δ ε))
    (hcost : ∀ i m, m ≤ Mc ε →
      ∫⁻ ω, N i m ω ∂μ ≤ ENNReal.ofReal (Bc (etaC K δ ε) (s i) m) * μ (QSet F ε ℓ u i m)) :
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑ i, ∑ m ∈ range (Mc ε + 1), N i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 7312 * 32768 *
        ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
          (Real.log (K / δ) + Real.log (1 / ε))) := by
  obtain ⟨h1, h2⟩ := c12_cost μ F ε θ ℓ u hδ (by linarith) hε hε1 hθ s hs hw N hN hNi hcov hcost
  exact h1.trans (ENNReal.ofReal_le_ofReal
    (h2.trans (by linarith [c12_order F hK hδ hδ2 hε hε1 θ hθ s hs])))

/-- **`thm:c13-total`, `eq:c13-order`, assembled** (this is the cost clause of the main-text
`thm:main-gap-exact`): under the hypotheses of `c13_total` with `K ≥ 2`, `δ < 1/2`, `ε ≤ 1`,
`E τ ≤ Ninit + C ∑_i (s_i/g_i² + 1/g_i)(1 + log(g_i/G))(log(K/δ) + log(1/G))` with the absolute
constant `C = 3 · 36480 · 32768`. -/
theorem c13_total_order [IsProbabilityMeasure μ] (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ)
    (ℓ u : Ω → ℕ → Fin K → ℕ → ℝ) (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ ω h, Width (ℓ ω h) (u ω h))
    (N : ℕ → Fin K → ℕ → Ω → ℝ≥0∞) (hN : ∀ h i m, Measurable (N h i m)) {Ninit : ℝ}
    (hNi : 0 ≤ Ninit) (hEm : ∀ h, MeasurableSet (EntSet F ε ℓ u h))
    (hN0 : ∀ h i m ω, ω ∉ EntSet F ε ℓ u h → N h i m ω = 0)
    (hcov : ∀ h i m, m ≤ h → μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m ∩ BE θ ℓ u h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε ℓ u h))
    (hcost : ∀ h i m, m ≤ h → ∫⁻ ω in EntSet F ε ℓ u h, N h i m ω ∂μ
      ≤ ENNReal.ofReal (Bc (etaE K δ h) (s i) m) * μ (EntSet F ε ℓ u h ∩ QE F ε ℓ u h i m)) :
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' h, ∑ i, ∑ m ∈ range (h + 1), N h i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
        ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
          (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
          (Real.log (K / δ) + Real.log (1 / Gsep F ε θ))) :=
  (c13_total μ F ε θ ℓ u hδ (by linarith) hε hG0 hθ s hs hw N hN hNi hEm hN0 hcov hcost).trans
    (ENNReal.ofReal_le_ofReal (by linarith [c13_order F hK hδ hδ2 hε1 θ hG0 hθ s hs]))

/-- Non-vacuity of the hypotheses of `c12_safe` / `c12_cost`: exact intervals `ℓ = u = θ` and
zero charged cost satisfy `hw`, `hcov`, `hcost` on any probability space. -/
theorem c12_cost_nonvacuous [IsProbabilityMeasure μ] (F : Family K α) (ε : ℝ) (θ : Fin K → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (s : Fin K → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∫⁻ _ω : Ω, (ENNReal.ofReal 0 + ∑ _i : Fin K, ∑ _m ∈ range (Mc ε + 1), (0 : ℝ≥0∞)) ∂μ ≤
      ENNReal.ofReal (0 + 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε))) := by
  refine (c12_cost μ F ε θ (fun _ i _ => θ i) (fun _ i _ => θ i) hδ hδ1 hε hε1 hθ s hs
    (fun _ i m => by simpa using (mul_pos two_pos (rad_pos m)).le)
    (fun _ _ _ => 0) (fun _ _ => measurable_const) le_rfl ?_ ?_).1
  · intro i m _
    have : BadSet θ (fun (_ : Ω) i _ => θ i) (fun _ i _ => θ i) i m = ∅ := by
      ext ω; simp [BadSet, Covers]
    rw [this, Set.inter_empty, measure_empty]
    exact zero_le
  · intro i m _
    simp

end assembled

end

end JointRootCert.NewC12
