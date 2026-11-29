/-
Closing pass for the persistent-record policy (`thm:c12-*`) and the restarted epoch policy
(`thm:c13-*`): the policy recursion of `NewC12` is composed with the *concrete* coordinate
precision routine `Estimate(i, r_m, η)` of `NewC10` (stages `n_ℓ = 2^ℓ`, calibration block,
evaluation block, radius `R_ℓ = min{Hoeffding, empirical grid}`, first stage with `R_ℓ ≤ r_m`,
output `[max{0, c - r_m}, min{1, c + r_m}]`).

Model.  A run is driven by a table of potential observations: `Yev i m ℓ t` / `Ycal i m ℓ t` is
the `t`-th evaluation / calibration observation of stage `ℓ` of the call `Estimate(i, r_m, η)`
(for the epoch policy the table carries an additional epoch index).  The observation contract
(`Contract`, `EpochContract`) is the manuscript's: observations in `[0,1]`, each evaluation
observation has conditional mean `θ_i` given its past, the past of a call's evaluation block
contains its calibration block and all observations of earlier rounds (and earlier epochs).
No independence is assumed.  From this contract the width `Width` and the coverage hypothesis
`hcov` of `NewC12` are *derived* (`width_tab`, `cov_core`), together with all measurability side
conditions.

The cost theorem `thm:c11-single-cost` is the single remaining input: it is the named
proposition `C11SingleCost`; `thm:c12-cost`, `lem:c13-epoch-cost`, `thm:c13-total` and
`cor:c13-exact` are proved from it (`*_concrete` in the section `cost`).

The contracts are proved for every table of independent `[0,1]`-valued observations with means
`θ_i` (`indep_epochContract`, `indep_epochCostContract`, explicit filtrations `evFil`,
`calFil`), and such a table is built on the product space `bernSpace θ` of Bernoulli laws
(`bern_epochContract`, `c12_safe_bernoulli`, `c13_safe_complete_bernoulli`).

Main statements: `c12_safe_concrete`, `c12_finite_concrete`, `c12_stop_gaps_concrete`,
`c13_safe_concrete`, `c13_progress_concrete`, `c13_complete_concrete`, `c13_exact_safe_return`,
`c13_exact_zero_concrete`, `c12_cost_concrete`, `c13_epoch_cost_concrete`, `c13_total_concrete`,
`c13_exact_concrete`.
-/
import JointRootCert.NewC12
import JointRootCert.NewC10

namespace JointRootCert.CloseC12

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open JointRootCert.NewC12 JointRootCert.NewC10

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

/-! ## Measurability of the deterministic policy -/

section policyMeas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {K : ℕ} [NeZero K] {α : Type*}

/-- A random policy state is measurable: both endpoint records are measurable and the events
`{j active}` are measurable. -/
structure MeasSt (s : Ω → St K) : Prop where
  mL : ∀ j, Measurable fun ω => (s ω).L j
  mU : ∀ j, Measurable fun ω => (s ω).U j
  mA : ∀ j, MeasurableSet {ω | j ∈ (s ω).A}

lemma measSt_init : MeasSt (mΩ := mΩ) (fun _ : Ω => (init : St K)) :=
  ⟨fun _ => measurable_const, fun _ => measurable_const, fun _ => MeasurableSet.const _⟩

lemma MeasSt.meas {s : Ω → St K} (hs : MeasSt s) {l u : Ω → Fin K → ℝ}
    (hl : ∀ j, Measurable fun ω => l ω j) (hu : ∀ j, Measurable fun ω => u ω j) :
    MeasSt (fun ω => NewC12.meas (l ω) (u ω) (s ω)) :=
  ⟨fun j => Measurable.ite (hs.mA j) ((hs.mL j).max (hl j)) (hs.mL j),
   fun j => Measurable.ite (hs.mA j) ((hs.mU j).min (hu j)) (hs.mU j), hs.mA⟩

lemma measurable_bval {s : Ω → St K} (hs : MeasSt s) : Measurable fun ω => bval (s ω) := by
  have h := Finset.measurable_sup' (univ_nonempty (α := Fin K))
    (f := fun j ω => (s ω).L j) (fun j _ => hs.mL j)
  convert h using 1
  ext ω
  simp [bval, Finset.sup'_apply]

lemma MeasSt.archive (ε : ℝ) {s : Ω → St K} (hs : MeasSt s) :
    MeasSt (fun ω => NewC12.archive ε (s ω)) :=
  ⟨hs.mL, hs.mU, fun j => by
    have : {ω | j ∈ (NewC12.archive ε (s ω)).A} =
        {ω | j ∈ (s ω).A} ∩ {ω | (s ω).U j ≤ bval (s ω) + ε / 2}ᶜ := by
      ext ω; simp [NewC12.archive]
    rw [this]
    exact (hs.mA j).inter
      (measurableSet_le (hs.mU j) ((measurable_bval hs).add_const _)).compl⟩

lemma measurableSet_passes (F : Family K α) (ε : ℝ) {s : Ω → St K} (hs : MeasSt s) (a : α) :
    MeasurableSet {ω | Passes F ε (s ω) a} := by
  have : {ω | Passes F ε (s ω) a} =
      ⋂ z ∈ {z | z ∉ F.S a}, ⋃ y ∈ {y | y ∈ F.S a}, {ω | (s ω).U z ≤ ε + (s ω).L y} := by
    ext ω; simp [Passes]
  rw [this]
  exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      measurableSet_le (hs.mU z) ((hs.mL y).const_add ε)

/-- The least-index maximiser, characterised. -/
lemma wit_eq_iff (s : St K) (w : Fin K) :
    wit s = w ↔ s.L w = bval s ∧ ∀ j, j < w → s.L j ≠ bval s := by
  constructor
  · rintro rfl
    refine ⟨L_wit s, fun j hj he => ?_⟩
    have : wit s ≤ j := Finset.min'_le _ _ (by simp [he])
    exact absurd hj (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    have hle : wit s ≤ w := Finset.min'_le _ _ (by simp [h1])
    rcases hle.lt_or_eq with h | h
    · exact absurd (L_wit s) (h2 _ h)
    · exact h

lemma measurableSet_returns (F : Family K α) (ε : ℝ) {s : Ω → St K} (hs : MeasSt s) :
    MeasurableSet {ω | Returns F ε (s ω)} := by
  have : {ω | Returns F ε (s ω)} = (⋃ a ∈ F.pool, {ω | Passes F ε (s ω) a}) ∪
      ⋃ w : Fin K, ({ω | wit (s ω) = w} ∩ {ω | Passes F ε (s ω) (F.f w)}) := by
    ext ω
    simp only [Returns, Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      exists_prop]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨_, rfl, h⟩
    · rintro (h | ⟨w, rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr h
  rw [this]
  refine MeasurableSet.union
    (Finset.measurableSet_biUnion _ fun a _ => measurableSet_passes F ε hs a)
    (MeasurableSet.iUnion fun w => MeasurableSet.inter ?_ (measurableSet_passes F ε hs _))
  have : {ω | wit (s ω) = w} = {ω | (s ω).L w = bval (s ω)} ∩
      ⋂ j ∈ {j | j < w}, {ω | (s ω).L j = bval (s ω)}ᶜ := by
    ext ω; simp [wit_eq_iff]
  rw [this]
  exact (measurableSet_eq_fun (hs.mL w) (measurable_bval hs)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (hs.mL j) (measurable_bval hs)).compl)

variable (F : Family K α) (ε : ℝ) {l u : Ω → Fin K → ℕ → ℝ}

lemma measSt_stAt {n : ℕ} (hl : ∀ j m, m < n → Measurable fun ω => l ω j m)
    (hu : ∀ j m, m < n → Measurable fun ω => u ω j m) :
    ∀ m, m ≤ n → MeasSt (fun ω => stAt ε (l ω) (u ω) m) := by
  intro m
  induction m with
  | zero => exact fun _ => measSt_init
  | succ m ih =>
    intro hm
    exact ((ih (by omega)).meas (fun j => hl j m (by omega))
      (fun j => hu j m (by omega))).archive ε

lemma measSt_dec {n : ℕ} (hl : ∀ j m, m < n → Measurable fun ω => l ω j m)
    (hu : ∀ j m, m < n → Measurable fun ω => u ω j m) {m : ℕ} (hm : m < n) :
    MeasSt (fun ω => dec ε (l ω) (u ω) m) :=
  (measSt_stAt ε hl hu m hm.le).meas (fun j => hl j m hm) (fun j => hu j m hm)

lemma measurableSet_noRet {n : ℕ} (hl : ∀ j m, m < n → Measurable fun ω => l ω j m)
    (hu : ∀ j m, m < n → Measurable fun ω => u ω j m) {m : ℕ} (hm : m ≤ n) :
    MeasurableSet {ω | NoRet F ε (l ω) (u ω) m} := by
  have : {ω | NoRet F ε (l ω) (u ω) m} =
      ⋂ m' ∈ {m' | m' < m}, {ω | Returns F ε (dec ε (l ω) (u ω) m')}ᶜ := by
    ext ω; simp [NoRet]
  rw [this]
  exact MeasurableSet.iInter fun m' => MeasurableSet.iInter fun hm' =>
    (measurableSet_returns F ε (measSt_dec ε hl hu (lt_of_lt_of_le hm' hm))).compl

/-- The entry event of call `(i, m)` is measurable with respect to any σ-algebra that makes the
interval tables of the rounds `< m` measurable. -/
lemma measurableSet_QSet {n : ℕ} (hl : ∀ j m, m < n → Measurable fun ω => l ω j m)
    (hu : ∀ j m, m < n → Measurable fun ω => u ω j m) (i : Fin K) {m : ℕ} (hm : m ≤ n) :
    MeasurableSet (QSet F ε l u i m) :=
  (measurableSet_noRet F ε hl hu hm).inter ((measSt_stAt ε hl hu m hm).mA i)

lemma measurableSet_epochRet {h : ℕ} (hl : ∀ j m, m < h + 1 → Measurable fun ω => l ω j m)
    (hu : ∀ j m, m < h + 1 → Measurable fun ω => u ω j m) :
    MeasurableSet {ω | EpochRet F ε (l ω) (u ω) h} := by
  have : {ω | EpochRet F ε (l ω) (u ω) h} =
      ⋃ m ∈ {m | m ≤ h}, {ω | Returns F ε (dec ε (l ω) (u ω) m)} := by
    ext ω; simp [EpochRet]
  rw [this]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm =>
    measurableSet_returns F ε (measSt_dec ε hl hu (Nat.lt_succ_of_le hm))

/-- The entry event of epoch `h` is measurable with respect to any σ-algebra that makes the
interval tables of the epochs `< h` measurable. -/
lemma measurableSet_EntSet {ℓ₁ u₁ : Ω → ℕ → Fin K → ℕ → ℝ} (h : ℕ)
    (hl : ∀ h' j m, h' < h → Measurable fun ω => ℓ₁ ω h' j m)
    (hu : ∀ h' j m, h' < h → Measurable fun ω => u₁ ω h' j m) :
    MeasurableSet (EntSet F ε ℓ₁ u₁ h) := by
  have : EntSet F ε ℓ₁ u₁ h =
      ⋂ h' ∈ {h' | h' < h}, {ω | EpochRet F ε (ℓ₁ ω h') (u₁ ω h') h'}ᶜ := by
    ext ω; simp [EntSet, Entered]
  rw [this]
  exact MeasurableSet.iInter fun h' => MeasurableSet.iInter fun hh' =>
    (measurableSet_epochRet F ε (fun j m _ => hl h' j m hh') (fun j m _ => hu h' j m hh')).compl

end policyMeas

/-! ## The concrete coordinate routine `Estimate(i, r_m, η)` -/

section routine

variable {Ω : Type*} {K : ℕ}
variable (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ)

/-- The stage budgets of `eq:c11-stage-budget`:
`log (2(ℓ+2)/η_ℓ) ≤ T_ℓ ≤ log (2(ℓ+2)/η_ℓ) + 1`, `η_ℓ = η/((ℓ+1)(ℓ+2))`. -/
def TOK (η : ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ ℓ : ℕ, Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) ≤ T ℓ ∧
    T ℓ ≤ Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) + 1

/-- The canonical choice `T_ℓ = log (2(ℓ+2)/η_ℓ)`. -/
def Tstd (η : ℝ) (ℓ : ℕ) : ℝ := Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2))))

lemma tok_std (η : ℝ) : TOK η (Tstd η) := fun ℓ => ⟨le_rfl, by unfold Tstd; linarith⟩

/-- Calibration mean `a_ℓ` of stage `ℓ` of call `(i, m)`. -/
def calM (i : Fin K) (m ℓ : ℕ) : Ω → ℝ := stageMean (Ycal i m ℓ) ℓ

/-- Stage `ℓ` of call `(i, m)` meets the stopping rule `R_ℓ ≤ r_m`. -/
def StopAt (i : Fin K) (m ℓ : ℕ) (ω : Ω) : Prop :=
  stageR (Yev i m ℓ) (calM Ycal i m ℓ) (T ℓ) ℓ ω ≤ NewC12.rad m

lemma stop_ex (i : Fin K) (m : ℕ) (ω : Ω) :
    ∃ N, StopAt Yev Ycal T i m N ω ∨ ¬ ∃ n, StopAt Yev Ycal T i m n ω := by
  by_cases h : ∃ n, StopAt Yev Ycal T i m n ω
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The stopping stage of call `(i, m)`: the first stage with `R_ℓ ≤ r_m` (`0` if there is none;
there always is one for admissible budgets, `stp_spec'`). -/
def stp (i : Fin K) (m : ℕ) (ω : Ω) : ℕ := Nat.find (stop_ex Yev Ycal T i m ω)

lemma stp_spec {i : Fin K} {m : ℕ} {ω : Ω} (h : ∃ n, StopAt Yev Ycal T i m n ω) :
    StopAt Yev Ycal T i m (stp Yev Ycal T i m ω) ω := by
  classical
  exact (Nat.find_spec (stop_ex Yev Ycal T i m ω)).resolve_right (not_not.2 h)

lemma stp_le {i : Fin K} {m n : ℕ} {ω : Ω} (h : StopAt Yev Ycal T i m n ω) :
    stp Yev Ycal T i m ω ≤ n := by
  classical
  exact Nat.find_min' _ (Or.inl h)

/-- No earlier stage meets the stopping rule: `stp` is the *first* such stage. -/
lemma stp_min {i : Fin K} {m n : ℕ} {ω : Ω} (h : n < stp Yev Ycal T i m ω) :
    ¬ StopAt Yev Ycal T i m n ω :=
  fun hn => absurd (stp_le Yev Ycal T hn) (not_le.2 h)

/-- The returned centre `c = c_ℓ` at the stopping stage. -/
def ctr (i : Fin K) (m : ℕ) (ω : Ω) : ℝ :=
  stageMean (Yev i m (stp Yev Ycal T i m ω)) (stp Yev Ycal T i m ω) ω

/-- Lower endpoint `max{0, c - r_m}` returned by call `(i, m)`. -/
def lo (ω : Ω) (i : Fin K) (m : ℕ) : ℝ := max 0 (ctr Yev Ycal T i m ω - NewC12.rad m)

/-- Upper endpoint `min{1, c + r_m}` returned by call `(i, m)`. -/
def hi (ω : Ω) (i : Fin K) (m : ℕ) : ℝ := min 1 (ctr Yev Ycal T i m ω + NewC12.rad m)

/-- Number of observations of call `(i, m)`: a calibration and an evaluation block of `2^ℓ`
observations for each stage `ℓ ≤ stp`. -/
def obs (i : Fin K) (m : ℕ) (ω : Ω) : ℕ := ∑ ℓ ∈ range (stp Yev Ycal T i m ω + 1), 2 * 2 ^ ℓ

/-- **Width of the returned interval** (used by `thm:c12-finite`): `u - ℓ ≤ 2 r_m`, on every
path.  This discharges the hypothesis `Width` of `NewC12`. -/
theorem width_tab (ω : Ω) : Width (lo Yev Ycal T ω) (hi Yev Ycal T ω) := by
  intro i m
  have h1 : hi Yev Ycal T ω i m ≤ ctr Yev Ycal T i m ω + NewC12.rad m := min_le_right _ _
  have h2 : ctr Yev Ycal T i m ω - NewC12.rad m ≤ lo Yev Ycal T ω i m := le_max_right _ _
  linarith

lemma sum_two_pow (n : ℕ) : ∑ ℓ ∈ range (n + 1), 2 * 2 ^ ℓ + 2 = 4 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- **`lem:c11-single-safety`, termination, for the concrete routine** (`c11_termination`).
For admissible budgets there is a stage `L₀` depending only on `r_m`, `η` and `T` (not on the
data, the terminal, or coverage) such that every call `(i, m)` stops at a stage `≤ L₀` meeting
the stopping rule, after fewer than `4·2^{L₀}` observations. -/
theorem call_terminates {η : ℝ} (hη : 0 < η) (hT : TOK η T) (m : ℕ) :
    ∃ L0 : ℕ, ∀ (i : Fin K) (ω : Ω), StopAt Yev Ycal T i m (stp Yev Ycal T i m ω) ω ∧
      stp Yev Ycal T i m ω ≤ L0 ∧ obs Yev Ycal T i m ω < 4 * 2 ^ L0 := by
  obtain ⟨L0, hL0⟩ := c11_termination (Ω := Ω) hη (NewC12.rad_pos m) (fun ℓ => (hT ℓ).2)
  refine ⟨L0, fun i ω => ?_⟩
  have h0 : StopAt Yev Ycal T i m L0 ω := hL0 _ _ ω
  have hle := stp_le Yev Ycal T h0
  refine ⟨stp_spec Yev Ycal T ⟨L0, h0⟩, hle, ?_⟩
  have hmono : obs Yev Ycal T i m ω ≤ ∑ ℓ ∈ range (L0 + 1), 2 * 2 ^ ℓ :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hle))
  have := sum_two_pow L0
  omega

lemma stp_spec' {η : ℝ} (hη : 0 < η) (hT : TOK η T) (i : Fin K) (m : ℕ) (ω : Ω) :
    stageR (Yev i m (stp Yev Ycal T i m ω)) (calM Ycal i m (stp Yev Ycal T i m ω))
      (T (stp Yev Ycal T i m ω)) (stp Yev Ycal T i m ω) ω ≤ NewC12.rad m := by
  obtain ⟨L0, hL0⟩ := call_terminates Yev Ycal T hη hT m
  exact (hL0 i ω).1

/-- A deterministic cap for all calls of rounds `≤ M`. -/
theorem calls_terminate {η : ℝ} (hη : 0 < η) (hT : TOK η T) (M : ℕ) :
    ∃ L0 : ℕ, ∀ (i : Fin K) (m : ℕ) (ω : Ω), m ≤ M →
      StopAt Yev Ycal T i m (stp Yev Ycal T i m ω) ω ∧
      stp Yev Ycal T i m ω ≤ L0 ∧ obs Yev Ycal T i m ω < 4 * 2 ^ L0 := by
  choose L hL using fun m => call_terminates Yev Ycal T hη hT (K := K) (Ω := Ω) m
  refine ⟨(range (M + 1)).sup L, fun i m ω hm => ?_⟩
  have hle : L m ≤ (range (M + 1)).sup L := le_sup (mem_range.2 (Nat.lt_succ_of_le hm))
  obtain ⟨h1, h2, h3⟩ := hL m i ω
  refine ⟨h1, h2.trans hle, lt_of_lt_of_le h3 ?_⟩
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hle)

/-! ### Measurability of the routine -/

section routineMeas

variable [mΩ : MeasurableSpace Ω]

lemma measurable_stageMean {Y : ℕ → Ω → ℝ} (ℓ : ℕ) (hY : ∀ t, Measurable (Y t)) :
    Measurable (stageMean Y ℓ) := by
  show Measurable fun ω => (∑ k ∈ range (2 ^ ℓ), Y k ω) / 2 ^ ℓ
  exact (Finset.measurable_fun_sum _ fun k _ => hY k).div_const _

lemma measurable_stageQ {Y : ℕ → Ω → ℝ} {cal : Ω → ℝ} (ℓ : ℕ) (hY : ∀ t, Measurable (Y t))
    (hc : Measurable cal) : Measurable (stageQ Y cal ℓ) := by
  show Measurable fun ω => (∑ k ∈ range (2 ^ ℓ), (Y k ω - cal ω) ^ 2) / (2 ^ ℓ) ^ 2
  exact (Finset.measurable_fun_sum _ fun k _ => ((hY k).sub hc).pow_const 2).div_const _

lemma RE_le_iff (b Q T : ℝ) (j : ℕ) (r : ℝ) :
    RE b Q T j ≤ r ↔ ∃ k ∈ range (j + 1), lam b k * Q + T / lam b k ≤ r :=
  Finset.inf'_le_iff (s := range (j + 1)) ⟨0, by simp⟩ (f := fun k => lam b k * Q + T / lam b k)

lemma measurableSet_stageR_le {Y : ℕ → Ω → ℝ} {cal : Ω → ℝ} (ℓ : ℕ)
    (hY : ∀ t, Measurable (Y t)) (hc : Measurable cal) (T r : ℝ) :
    MeasurableSet {ω | stageR Y cal T ℓ ω ≤ r} := by
  have : {ω | stageR Y cal T ℓ ω ≤ r} = {ω | RH (1 / 2 ^ ℓ) T ≤ r} ∪
      ⋃ k ∈ range (ℓ + 1),
        {ω | lam (1 / 2 ^ ℓ) k * stageQ Y cal ℓ ω + T / lam (1 / 2 ^ ℓ) k ≤ r} := by
    ext ω
    simp only [stageR, RE_le_iff, min_le_iff, Set.mem_setOf_eq, Set.mem_union,
      Set.mem_iUnion, exists_prop]
  rw [this]
  exact (MeasurableSet.const _).union (Finset.measurableSet_biUnion _ fun k _ =>
    measurableSet_le (((measurable_stageQ ℓ hY hc).const_mul _).add_const _) measurable_const)

variable {Yev Ycal T}

lemma measurableSet_stopAt {i : Fin K} {m : ℕ} (hY : ∀ ℓ t, Measurable (Yev i m ℓ t))
    (hC : ∀ ℓ t, Measurable (Ycal i m ℓ t)) (ℓ : ℕ) :
    MeasurableSet {ω | StopAt Yev Ycal T i m ℓ ω} :=
  measurableSet_stageR_le ℓ (hY ℓ) (measurable_stageMean ℓ (hC ℓ)) _ _

lemma measurable_stp {i : Fin K} {m : ℕ} (hY : ∀ ℓ t, Measurable (Yev i m ℓ t))
    (hC : ∀ ℓ t, Measurable (Ycal i m ℓ t)) : Measurable (stp Yev Ycal T i m) := by
  classical
  show Measurable fun ω => Nat.find (stop_ex Yev Ycal T i m ω)
  refine measurable_find _ fun k => ?_
  have : {ω | StopAt Yev Ycal T i m k ω ∨ ¬ ∃ n, StopAt Yev Ycal T i m n ω} =
      {ω | StopAt Yev Ycal T i m k ω} ∪ (⋃ n, {ω | StopAt Yev Ycal T i m n ω})ᶜ := by
    ext ω; simp
  rw [this]
  exact (measurableSet_stopAt hY hC k).union
    (MeasurableSet.iUnion fun n => measurableSet_stopAt hY hC n).compl

lemma measurable_ctr {i : Fin K} {m : ℕ} (hY : ∀ ℓ t, Measurable (Yev i m ℓ t))
    (hC : ∀ ℓ t, Measurable (Ycal i m ℓ t)) : Measurable (ctr Yev Ycal T i m) :=
  (measurable_from_prod_countable_left
    (f := fun p : Ω × ℕ => stageMean (Yev i m p.2) p.2 p.1)
    (fun n => measurable_stageMean n (hY n))).comp
    (measurable_id.prodMk (measurable_stp hY hC))

lemma measurable_lo {i : Fin K} {m : ℕ} (hY : ∀ ℓ t, Measurable (Yev i m ℓ t))
    (hC : ∀ ℓ t, Measurable (Ycal i m ℓ t)) : Measurable fun ω => lo Yev Ycal T ω i m :=
  measurable_const.max ((measurable_ctr hY hC).sub_const _)

lemma measurable_hi {i : Fin K} {m : ℕ} (hY : ∀ ℓ t, Measurable (Yev i m ℓ t))
    (hC : ∀ ℓ t, Measurable (Ycal i m ℓ t)) : Measurable fun ω => hi Yev Ycal T ω i m :=
  measurable_const.min ((measurable_ctr hY hC).add_const _)

lemma measurable_obs {i : Fin K} {m : ℕ} (hY : ∀ ℓ t, Measurable (Yev i m ℓ t))
    (hC : ∀ ℓ t, Measurable (Ycal i m ℓ t)) :
    Measurable fun ω => (obs Yev Ycal T i m ω : ℝ≥0∞) :=
  (measurable_from_nat (f := fun n : ℕ => ((∑ ℓ ∈ range (n + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞))).comp
    (measurable_stp hY hC)

end routineMeas

end routine

/-! ## The observation contract and the derived coverage (`lem:c11-single-safety` wired in) -/

section cover

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}

/-- **The observation contract of one run of the persistent-record policy** (one epoch).

`Yev i m ℓ t` and `Ycal i m ℓ t` are the evaluation and calibration observations of stage `ℓ` of
the call `Estimate(i, r_m, η)`; `ℱ i m ℓ` is the filtration of that stage's evaluation block.
* observations lie in `[0,1]`;
* (`ev_adapted`, `ev_mean`) the evaluation observations form a martingale-difference array with
  conditional mean `θ_i` given the past (`eq:c9-model`); no independence, no stationarity;
* (`cal_past`) the stage's calibration block belongs to the past of its evaluation block;
* (`rounds_past`) so do all observations of the calls of earlier outer rounds (the "entry
  history" of the call).
Nothing is assumed about coverage, widths or stopping stages: these are derived. -/
structure Contract (μ : Measure Ω) (θ : Fin K → ℝ) (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (ℱ : Fin K → ℕ → ℕ → Filtration ℕ m0) : Prop where
  ev_adapted : ∀ i m ℓ t, Measurable[ℱ i m ℓ (t + 1)] (Yev i m ℓ t)
  ev_range : ∀ i m ℓ t ω, Yev i m ℓ t ω ∈ Set.Icc (0 : ℝ) 1
  ev_mean : ∀ i m ℓ t, μ[Yev i m ℓ t | ℱ i m ℓ t] =ᵐ[μ] fun _ => θ i
  cal_past : ∀ i m ℓ t, Measurable[ℱ i m ℓ 0] (Ycal i m ℓ t)
  cal_range : ∀ i m ℓ t ω, Ycal i m ℓ t ω ∈ Set.Icc (0 : ℝ) 1
  rounds_past : ∀ i m ℓ j m' ℓ' t, m' < m →
    Measurable[ℱ i m ℓ 0] (Yev j m' ℓ' t) ∧ Measurable[ℱ i m ℓ 0] (Ycal j m' ℓ' t)

lemma stageMean_mem {Y : ℕ → Ω → ℝ} (hY : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) (ℓ : ℕ) (ω : Ω) :
    stageMean Y ℓ ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  unfold stageMean
  constructor
  · exact div_nonneg (sum_nonneg fun k _ => (hY k ω).1) h2.le
  · rw [div_le_one h2]
    calc ∑ k ∈ range (2 ^ ℓ), Y k ω ≤ ∑ _k ∈ range (2 ^ ℓ), (1 : ℝ) :=
          sum_le_sum fun k _ => (hY k ω).2
      _ = 2 ^ ℓ := by simp

variable {μ : Measure Ω} {θ : Fin K → ℝ} {Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
  {ℱ : Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma Contract.ev_meas (hC : Contract μ θ Yev Ycal ℱ) (i : Fin K) (m ℓ t : ℕ) :
    Measurable (Yev i m ℓ t) :=
  (hC.ev_adapted i m ℓ t).mono ((ℱ i m ℓ).le _) le_rfl

lemma Contract.cal_meas (hC : Contract μ θ Yev Ycal ℱ) (i : Fin K) (m ℓ t : ℕ) :
    Measurable (Ycal i m ℓ t) :=
  (hC.cal_past i m ℓ t).mono ((ℱ i m ℓ).le _) le_rfl

/-- The entry event of call `(i, m)` belongs to the past of each of its evaluation blocks. -/
lemma Contract.measurableSet_QSet (hC : Contract μ θ Yev Ycal ℱ) (F : Family K α) (ε : ℝ)
    (T : ℕ → ℝ) (i : Fin K) (m ℓ : ℕ) :
    MeasurableSet[ℱ i m ℓ 0] (QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m) :=
  CloseC12.measurableSet_QSet (mΩ := ℱ i m ℓ 0) F ε (n := m)
    (fun j m' hm' => measurable_lo (mΩ := ℱ i m ℓ 0)
      (fun ℓ' t => (hC.rounds_past i m ℓ j m' ℓ' t hm').1)
      (fun ℓ' t => (hC.rounds_past i m ℓ j m' ℓ' t hm').2))
    (fun j m' hm' => measurable_hi (mΩ := ℱ i m ℓ 0)
      (fun ℓ' t => (hC.rounds_past i m ℓ j m' ℓ' t hm').1)
      (fun ℓ' t => (hC.rounds_past i m ℓ j m' ℓ' t hm').2)) i le_rfl

/-- All interval tables are measurable (ambient σ-algebra). -/
lemma Contract.measurable_lo (hC : Contract μ θ Yev Ycal ℱ) (T : ℕ → ℝ) (i : Fin K) (m : ℕ) :
    Measurable fun ω => lo Yev Ycal T ω i m :=
  CloseC12.measurable_lo (fun ℓ t => hC.ev_meas i m ℓ t) (fun ℓ t => hC.cal_meas i m ℓ t)

lemma Contract.measurable_hi (hC : Contract μ θ Yev Ycal ℱ) (T : ℕ → ℝ) (i : Fin K) (m : ℕ) :
    Measurable fun ω => hi Yev Ycal T ω i m :=
  CloseC12.measurable_hi (fun ℓ t => hC.ev_meas i m ℓ t) (fun ℓ t => hC.cal_meas i m ℓ t)

lemma Contract.measurableSet_QSet' (hC : Contract μ θ Yev Ycal ℱ) (F : Family K α) (ε : ℝ)
    (T : ℕ → ℝ) (i : Fin K) (m : ℕ) :
    MeasurableSet (QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m) :=
  CloseC12.measurableSet_QSet F ε (n := m) (fun j m' _ => hC.measurable_lo T j m')
    (fun j m' _ => hC.measurable_hi T j m') i le_rfl

/-- A miss of the returned interval is a miss of the centre by more than `r_m`
(`c11_interval`, contrapositive). -/
lemma badSet_subset (θ : Fin K → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (i : Fin K) (m : ℕ) :
    BadSet θ (lo Yev Ycal T) (hi Yev Ycal T) i m ⊆
      {ω | NewC12.rad m < |ctr Yev Ycal T i m ω - θ i|} := by
  intro ω hbad
  by_contra hnot
  have h := c11_interval (c := ctr Yev Ycal T i m ω) (r := NewC12.rad m)
    (show θ i ∈ Set.Icc (0 : ℝ) 1 from ⟨(hθ i).1, (hθ i).2⟩) (le_of_not_gt hnot)
  exact hbad ⟨h.1.1, h.1.2⟩

/-- **Coverage of a reached call, derived** (`lem:c11-single-safety` for the concrete routine,
"conditional on any entry history", averaged).  `E` is any event of the entry history of the
call (measurable in the past of each of its evaluation blocks).  Relative to `E`, the call
`(i, m)` is entered and returns an interval missing `θ_i` with probability at most `η`.

This is exactly the hypothesis `hcov` of `NewC12.good_prob`, `c12_safe`, `c12_cost`,
`c13_epoch_cost` (and, with `E` the epoch-entry event, of the `c13` theorems): here it is a
theorem. -/
theorem cov_core [IsFiniteMeasure μ] (F : Family K α) (ε : ℝ) (hC : Contract μ θ Yev Ycal ℱ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {T : ℕ → ℝ}
    (hT : TOK η T) (i : Fin K) (m : ℕ) {E : Set Ω} (hE : ∀ ℓ, MeasurableSet[ℱ i m ℓ 0] E) :
    μ (E ∩ QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m ∩
        BadSet θ (lo Yev Ycal T) (hi Yev Ycal T) i m) ≤ ENNReal.ofReal η * μ E := by
  have key := c11_single_safety (μ := μ) (ℱ i m) (Y := Yev i m) (cal := calM Ycal i m)
    (θ := θ i) (r := NewC12.rad m) (η := η) (T := T) (stop := stp Yev Ycal T i m)
    (H := E ∩ QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m) hη hη1 (fun ℓ => (hT ℓ).1)
    (hC.ev_adapted i m) (hC.ev_range i m) ⟨(hθ i).1, (hθ i).2⟩ (hC.ev_mean i m)
    (fun ℓ => measurable_stageMean (mΩ := ℱ i m ℓ 0) ℓ (hC.cal_past i m ℓ))
    (fun ℓ ω => stageMean_mem (hC.cal_range i m ℓ) ℓ ω)
    (fun ℓ => (hE ℓ).inter (hC.measurableSet_QSet F ε T i m ℓ))
    (fun ω _ => stp_spec' Yev Ycal T hη hT i m ω)
  refine (measure_mono ?_).trans (key.trans (mul_le_mul' le_rfl
    (measure_mono Set.inter_subset_left)))
  rintro ω ⟨hEQ, hbad⟩
  exact ⟨hEQ, badSet_subset θ hθ Yev Ycal T i m hbad⟩

end cover

/-! ## The persistent-record policy on the concrete routine
(`thm:c12-safe`, `thm:c12-finite`, `lem:c12-stop-gaps`) -/

section c12

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}
variable {μ : Measure Ω} {θ : Fin K → ℝ} {Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
  {ℱ : Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma etaC_lt_one (K : ℕ) [NeZero K] {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : etaC K δ ε < 1 := by
  have hK := cast_K_ge_one K
  have hM : (1 : ℝ) ≤ (Mc ε : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (Mc ε : ℝ) := Nat.cast_nonneg _
    linarith
  have hz : zetaC δ ε ≤ 1 / 64 := by
    unfold zetaC
    have : δ * ε ^ 2 ≤ 1 * 1 := mul_le_mul hδ1 (by nlinarith) (by positivity) (by norm_num)
    linarith
  unfold etaC
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The coverage hypothesis of `NewC12.c12_safe` / `c12_cost`, derived. -/
theorem c12_hcov [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : Contract μ θ Yev Ycal ℱ) {T : ℕ → ℝ} (hT : TOK (etaC K δ ε) T) (i : Fin K) (m : ℕ) :
    μ (QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m ∩
        BadSet θ (lo Yev Ycal T) (hi Yev Ycal T) i m) ≤ ENNReal.ofReal (etaC K δ ε) := by
  have h := cov_core F ε hC hθ (etaC_pos K hδ hε) (etaC_le_one K hδ hδ1 hε hε1) hT i m
    (E := Set.univ) (fun _ => MeasurableSet.univ)
  simpa using h

/-- **`thm:c12-safe` (Simultaneous reuse and safety), for the concrete coordinate routine.**
The policy of `NewC12` (`stAt`/`dec`) run on the intervals `[max{0,c-r_m}, min{1,c+r_m}]`
returned by the concrete routine `Estimate(i, r_m, η)`, `η = ζ/(K(M+1))`, `ζ = δε²/64`, under
the observation contract (`[0,1]`-valued observations with conditional mean `θ_i`).  Then
(1) with probability at least `1 - ζ` every entered call of the rounds `≤ M` covers;
(2) on that event all endpoint records cover at every reached decision round and *every* action
passing `eq:c12-action-test` is `ε`-correct, whatever data-dependent rule selects it;
(3) the probability that an incorrect action can pass at some reached round is at most
`ζ ≤ δ`: the policy is `δ`-safe.
Composition: `NewC12.c12_safe` with its coverage hypothesis discharged by `cov_core`
(`NewC10.c11_single_safety`, `c11_interval`, `c11_termination`).  No coverage hypothesis. -/
theorem c12_safe_concrete [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : Contract μ θ Yev Ycal ℱ) {T : ℕ → ℝ} (hT : TOK (etaC K δ ε) T) :
    μ (GoodSet F ε θ (lo Yev Ycal T) (hi Yev Ycal T) (Mc ε))ᶜ ≤ ENNReal.ofReal (zetaC δ ε) ∧
    (∀ ω ∈ GoodSet F ε θ (lo Yev Ycal T) (hi Yev Ycal T) (Mc ε), ∀ m, m ≤ Mc ε →
      NoRet F ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m →
      (∀ i, (dec ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m).L i ≤ θ i ∧
        θ i ≤ (dec ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m).U i) ∧
      ∀ a, Passes F ε (dec ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m) a → Correct F ε θ a) ∧
    μ {ω | ∃ m, m ≤ Mc ε ∧ NoRet F ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m ∧
        ∃ a, Passes F ε (dec ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m) a ∧ ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal δ ∧
    zetaC δ ε ≤ δ :=
  c12_safe μ F ε θ (lo Yev Ycal T) (hi Yev Ycal T) hδ hε hε1 hθ
    (fun i m _ => c12_hcov F hδ hδ1 hε hε1 hθ hC hT i m)

/-- **`thm:c12-finite` (Completion on every observation path), in full, for the concrete
routine.**  For every table of observations (bounded or not, no probabilistic assumption, no
coverage) and every admissible budget sequence `T`:
(1) the policy returns by the end of round `M`;
(2) no round beyond `M` is reached;
(3) *every precision call terminates*: there is a stage `L₀`, deterministic (depending only on
`η`, `T`, `M`), such that every call `(i, m)`, `m ≤ M`, stops at a stage `≤ L₀` meeting the
stopping rule after fewer than `4·2^{L₀}` observations (`c11_termination`); and
(4) the pathwise cap `eq:c12-pathwise`: the total number of new observations is
`< 4 K (M+1) 2^{L₀}`.
The action scan of a round ranges over the finite set `pool ∪ {f(w)}` (a `Finset`), so it is
finite by construction.
Composition: `NewC12.c12_finite`, `c12_not_reached` with `Width` discharged by `width_tab`,
plus `NewC10.c11_termination` through `calls_terminate`. -/
theorem c12_finite_concrete (F : Family K α) {ε : ℝ} (hε : 0 < ε)
    (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ) {η : ℝ} (hη : 0 < η) {T : ℕ → ℝ} (hT : TOK η T) :
    (∀ ω, ∃ m, m ≤ Mc ε ∧ Returns F ε (dec ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m)) ∧
    (∀ ω m, Mc ε < m → ¬ NoRet F ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) m) ∧
    ∃ L0 : ℕ,
      (∀ (i : Fin K) (m : ℕ) (ω : Ω), m ≤ Mc ε →
        StopAt Yev Ycal T i m (stp Yev Ycal T i m ω) ω ∧
        stp Yev Ycal T i m ω ≤ L0 ∧ obs Yev Ycal T i m ω < 4 * 2 ^ L0) ∧
      ∀ ω, ∑ i, ∑ m ∈ range (Mc ε + 1), obs Yev Ycal T i m ω < 4 * K * (Mc ε + 1) * 2 ^ L0 := by
  refine ⟨fun ω => c12_finite F hε (width_tab Yev Ycal T ω),
    fun ω m hm => c12_not_reached F hε (width_tab Yev Ycal T ω) hm, ?_⟩
  obtain ⟨L0, hL0⟩ := calls_terminate Yev Ycal T hη hT (Mc ε)
  refine ⟨L0, hL0, fun ω => ?_⟩
  calc ∑ i, ∑ m ∈ range (Mc ε + 1), obs Yev Ycal T i m ω
      < ∑ _i : Fin K, ∑ _m ∈ range (Mc ε + 1), 4 * 2 ^ L0 :=
        sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
          sum_lt_sum_of_nonempty (by simp) fun m hm =>
            (hL0 i m ω (Nat.lt_succ_iff.1 (mem_range.1 hm))).2.2
    _ = 4 * K * (Mc ε + 1) * 2 ^ L0 := by
        simp only [sum_const, card_univ, Fintype.card_fin, card_range, smul_eq_mul]
        ring

/-- **`lem:c12-stop-gaps` for the concrete routine**: on the coverage event, terminal `i` is
never queried in a round `m > k_i`.  (`NewC12.c12_stop_gaps` with `Width` discharged.) -/
theorem c12_stop_gaps_concrete (F : Family K α) (θ : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ) (ω : Ω)
    (hG : ω ∈ GoodSet F ε θ (lo Yev Ycal T) (hi Yev Ycal T) (Mc ε)) (i : Fin K) {m : ℕ}
    (hm : kIdx (gI F ε θ i) < m) :
    ¬ Queried F ε (lo Yev Ycal T ω) (hi Yev Ycal T ω) i m :=
  c12_stop_gaps F θ hε hθ (width_tab Yev Ycal T ω) hG i hm

end c12

/-! ## The restarted epoch policy on the concrete routine
(`thm:c13-safe`, `lem:c13-progress`, `thm:c13-complete`, `cor:c13-exact`) -/

section c13

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}

/-- **The observation contract of the restarted policy.**  The table carries an epoch index:
`Yev h i m ℓ t` is an evaluation observation of the call `Estimate(i, r_m, η_h)` of epoch `h`.
Each epoch satisfies the one-epoch `Contract`, and (`epochs_past`) all observations of earlier
epochs belong to the past of every evaluation block of a later epoch.  Epochs are not assumed
independent. -/
structure EpochContract (μ : Measure Ω) (θ : Fin K → ℝ)
    (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (ℱ : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0) : Prop where
  epoch : ∀ h, Contract μ θ (Yev h) (Ycal h) (ℱ h)
  epochs_past : ∀ h i m ℓ h' j m' ℓ' t, h' < h →
    Measurable[ℱ h i m ℓ 0] (Yev h' j m' ℓ' t) ∧ Measurable[ℱ h i m ℓ 0] (Ycal h' j m' ℓ' t)

/-- Lower-endpoint table of the restarted policy: epoch `h` runs the concrete routine on its own
observations with its own budgets `T h`. -/
@[reducible] def loE (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℕ → ℝ) :
    Ω → ℕ → Fin K → ℕ → ℝ := fun ω h => lo (Yev h) (Ycal h) (T h) ω

/-- Upper-endpoint table of the restarted policy. -/
@[reducible] def hiE (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℕ → ℝ) :
    Ω → ℕ → Fin K → ℕ → ℝ := fun ω h => hi (Yev h) (Ycal h) (T h) ω

variable {μ : Measure Ω} {θ : Fin K → ℝ} {Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
  {ℱ : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma width_tabE (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℕ → ℝ) (ω : Ω) (h : ℕ) :
    Width (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) :=
  width_tab (Yev h) (Ycal h) (T h) ω

/-- The entry event of epoch `h` belongs to the past of every evaluation block of epoch `h`. -/
lemma EpochContract.measurableSet_EntSet (hC : EpochContract μ θ Yev Ycal ℱ) (F : Family K α)
    (ε : ℝ) (T : ℕ → ℕ → ℝ) (h : ℕ) (i : Fin K) (m ℓ : ℕ) :
    MeasurableSet[ℱ h i m ℓ 0] (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) :=
  CloseC12.measurableSet_EntSet (mΩ := ℱ h i m ℓ 0) F ε h
    (fun h' j m' hh' => measurable_lo (mΩ := ℱ h i m ℓ 0)
      (fun ℓ' t => (hC.epochs_past h i m ℓ h' j m' ℓ' t hh').1)
      (fun ℓ' t => (hC.epochs_past h i m ℓ h' j m' ℓ' t hh').2))
    (fun h' j m' hh' => measurable_hi (mΩ := ℱ h i m ℓ 0)
      (fun ℓ' t => (hC.epochs_past h i m ℓ h' j m' ℓ' t hh').1)
      (fun ℓ' t => (hC.epochs_past h i m ℓ h' j m' ℓ' t hh').2))

/-- The epoch-entry events are measurable (the hypothesis `hEm` of `NewC12.c13_epochs`,
`c13_total`, derived). -/
lemma EpochContract.measurableSet_EntSet' (hC : EpochContract μ θ Yev Ycal ℱ) (F : Family K α)
    (ε : ℝ) (T : ℕ → ℕ → ℝ) (h : ℕ) :
    MeasurableSet (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) :=
  CloseC12.measurableSet_EntSet F ε h
    (fun h' j m' _ => (hC.epoch h').measurable_lo (T h') j m')
    (fun h' j m' _ => (hC.epoch h').measurable_hi (T h') j m')

lemma etaE_lt_one (K : ℕ) [NeZero K] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ℕ) :
    etaE K δ h < 1 := by
  have hK := cast_K_ge_one K
  have hh : (1 : ℝ) ≤ (h : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith
  have hz : zetaE δ h ≤ 1 / 16 := by
    have := zetaE_le_rho hδ.le h
    unfold rhoE at this
    linarith
  unfold etaE
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The per-epoch coverage hypothesis of the `NewC12.c13_*` theorems, derived: relative to the
entry of epoch `h`, an entered call fails to cover with probability at most `η_h`. -/
theorem c13_hcov [IsProbabilityMeasure μ] (F : Family K α) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hC : EpochContract μ θ Yev Ycal ℱ)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) (h : ℕ) (i : Fin K) (m : ℕ) :
    μ (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h ∩
        QE F ε (loE Yev Ycal T) (hiE Yev Ycal T) h i m ∩
        BE θ (loE Yev Ycal T) (hiE Yev Ycal T) h i m)
      ≤ ENNReal.ofReal (etaE K δ h) * μ (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) :=
  cov_core F ε (hC.epoch h) hθ (etaE_pos K hδ h) (etaE_le_one K hδ hδ1 h) (hT h) i m
    (fun ℓ => hC.measurableSet_EntSet F ε T h i m ℓ)

/-- **`thm:c13-safe` (Safety across epochs), in full, for the concrete routine.**
The restarted policy calls `Estimate(i, r_m, η_h)` (concrete routine, budgets `T h` admissible
for `η_h = ζ_h/(K(h+1))`, `ζ_h = δ/16^{h+1}`) under the observation contract.  Then
(1) the probability that at any reached decision round of any entered epoch some incorrect
action passes the test — in particular of ever returning an incorrect action — is at most
`∑_h ζ_h = δ/15 < δ`; no sign condition on `ε` (so also at `ε = 0`) and no separation;
(2) *each epoch terminates after finitely many observations, on every path* (also on
incorrect-interval histories): epoch `h` uses fewer than `4 K (h+1) 2^{L_h}` observations for a
deterministic `L_h`, and each of its calls stops at a stage `≤ L_h`.
Composition: `NewC12.c13_safe` with coverage discharged by `c13_hcov`; termination from
`NewC10.c11_termination`. -/
theorem c13_safe_concrete [IsProbabilityMeasure μ] (F : Family K α) (ε : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : EpochContract μ θ Yev Ycal ℱ) {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) :
    μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧
    HasSum (zetaE δ) (δ / 15) ∧ δ / 15 < δ ∧
    ∀ h, ∃ L : ℕ,
      (∀ (i : Fin K) (m : ℕ) (ω : Ω), m ≤ h →
        StopAt (Yev h) (Ycal h) (T h) i m (stp (Yev h) (Ycal h) (T h) i m ω) ω ∧
        stp (Yev h) (Ycal h) (T h) i m ω ≤ L ∧ obs (Yev h) (Ycal h) (T h) i m ω < 4 * 2 ^ L) ∧
      ∀ ω, ∑ i, ∑ m ∈ range (h + 1), obs (Yev h) (Ycal h) (T h) i m ω
        < 4 * K * (h + 1) * 2 ^ L := by
  obtain ⟨h1, h2, h3⟩ := c13_safe μ F ε θ (loE Yev Ycal T) (hiE Yev Ycal T) hδ hθ
    (fun h i m _ => c13_hcov F ε hδ hδ1 hθ hC hT h i m)
  refine ⟨h1, h2, h3, fun h => ?_⟩
  obtain ⟨L0, hL0⟩ := calls_terminate (Yev h) (Ycal h) (T h) (etaE_pos K hδ h) (hT h) h
  refine ⟨L0, hL0, fun ω => ?_⟩
  calc ∑ i, ∑ m ∈ range (h + 1), obs (Yev h) (Ycal h) (T h) i m ω
      < ∑ _i : Fin K, ∑ _m ∈ range (h + 1), 4 * 2 ^ L0 :=
        sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
          sum_lt_sum_of_nonempty (by simp) fun m hm =>
            (hL0 i m ω (Nat.lt_succ_iff.1 (mem_range.1 hm))).2.2
    _ = 4 * K * (h + 1) * 2 ^ L0 := by
        simp only [sum_const, card_univ, Fintype.card_fin, card_range, smul_eq_mul]
        ring

/-- **`lem:c13-progress` for the concrete routine** (`NewC12.c13_progress` with `Width`
discharged): on `𝒢_h`, no terminal is queried at an inner round in `(k_i, h]`, and if `h ≥ H`
the epoch returns by inner round `H`. -/
theorem c13_progress_concrete (F : Family K α) {ε : ℝ} (θ : Fin K → ℝ) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℕ → ℝ) (ω : Ω) {h : ℕ}
    (hG : ω ∈ GE F ε θ (loE Yev Ycal T) (hiE Yev Ycal T) h) :
    (∀ i m, kIdx (gI F ε θ i) < m → m ≤ h →
      ¬ Queried F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) i m) ∧
    (kIdx (Gsep F ε θ) ≤ h → ∃ m, m ≤ kIdx (Gsep F ε θ) ∧
      Returns F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m)) :=
  c13_progress F θ hε hG0 hθ (width_tabE Yev Ycal T ω h) hG

/-- **`thm:c13-complete` (Completion and epoch tail), for the concrete routine.**  Under the
observation contract and `G = max{ε, Γ₀} > 0`:
(1) `Pr{epoch H+t is entered} ≤ ρ^t` for all `t`;
(2) the policy returns almost surely (the event that every epoch is entered is null);
(3) `E T ≤ H + 1 + ρ/(1-ρ)` for the number `T` of epochs executed;
(4) if `ε > 0`, on *every* path (any table of observations) epoch `M + 1` is not entered, i.e.
return occurs by epoch `M = min{m : r_m ≤ ε/8}`.
Composition: `NewC12.c13_tail`, `c13_as_return`, `c13_epochs`, `c13_pathwise`, with the
hypotheses `hw` (width), `hEm` (measurability of the entry events) and `hcov` (coverage) all
derived (`width_tabE`, `EpochContract.measurableSet_EntSet'`, `c13_hcov`). -/
theorem c13_complete_concrete [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hG0 : 0 < Gsep F ε θ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hC : EpochContract μ θ Yev Ycal ℱ) {T : ℕ → ℕ → ℝ}
    (hT : ∀ h, TOK (etaE K δ h) (T h)) :
    (∀ t : ℕ, μ (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) (kIdx (Gsep F ε θ) + t))
      ≤ ENNReal.ofReal (rhoE δ ^ t)) ∧
    μ (⋂ h, EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) = 0 ∧
    ∫⁻ ω, ∑' h, (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h).indicator
        (1 : Ω → ℝ≥0∞) ω ∂μ
      ≤ ENNReal.ofReal (kIdx (Gsep F ε θ) + 1 + rhoE δ / (1 - rhoE δ)) ∧
    (0 < ε → ∀ ω, ¬ Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) (Mc ε + 1)) := by
  have hw : ∀ ω h, Width (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) :=
    fun ω h => width_tabE Yev Ycal T ω h
  have hcov := fun h i m (_ : m ≤ h) => c13_hcov F ε hδ hδ1 hθ hC hT h i m
  exact ⟨fun t => c13_tail μ F ε θ _ _ hδ hε hG0 hθ hw hcov t,
    c13_as_return μ F ε θ _ _ hδ hδ1 hε hG0 hθ hw hcov,
    c13_epochs μ F ε θ _ _ hδ hδ1 hε hG0 hθ hw
      (fun h => hC.measurableSet_EntSet' F ε T h) hcov,
    fun hε' ω => c13_pathwise F hε' _ _ (hw ω (Mc ε))⟩

/-- **`thm:c13-complete`, positive-tolerance clause, on every table of observations** (no
contract at all): for `ε > 0` the restarted policy on the concrete routine returns by epoch
`M`. -/
theorem c13_pathwise_concrete (F : Family K α) {ε : ℝ} (hε : 0 < ε)
    (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℕ → ℝ) (ω : Ω) :
    ¬ Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) (Mc ε + 1) :=
  c13_pathwise F hε _ _ (width_tabE Yev Ycal T ω (Mc ε))

/-- **`cor:c13-exact`, safety and return, for the concrete routine.**  Fix a pool with
`Γ₀ > 0`.  For every `0 ≤ ε ≤ Γ₀`, under the observation contract, the restarted policy is
`δ`-safe (error `≤ δ/15`), returns almost surely, and its epoch tail is governed by
`H = min{m : r_m ≤ Γ₀/8}`, which does not depend on `ε`.  No coverage hypothesis. -/
theorem c13_exact_safe_return [IsProbabilityMeasure μ] (F : Family K α) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hΓ : 0 < Gam0 F θ) (hεΓ : ε ≤ Gam0 F θ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hC : EpochContract μ θ Yev Ycal ℱ) {T : ℕ → ℕ → ℝ}
    (hT : ∀ h, TOK (etaE K δ h) (T h)) :
    μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧
    μ (⋂ h, EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) = 0 ∧
    (∀ t : ℕ, μ (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) (kIdx (Gam0 F θ) + t))
      ≤ ENNReal.ofReal (rhoE δ ^ t)) := by
  obtain ⟨hG, -⟩ := gaps_exact F θ hεΓ
  have hG0 : 0 < Gsep F ε θ := by rw [hG]; exact hΓ
  obtain ⟨h1, h2, -, -⟩ := c13_complete_concrete F hδ hδ1 hε hG0 hθ hC hT
  rw [hG] at h1
  exact ⟨(c13_safe_concrete F ε hδ hδ1 hθ hC hT).1, h2, h1⟩

/-- **`cor:c13-exact`, zero-tolerance clause, for the concrete routine.**  At `ε = 0`, under the
observation contract, every action that can pass at a reached round (hence the returned action)
retains a global maximiser, except with probability at most `δ/15`. -/
theorem c13_exact_zero_concrete [IsProbabilityMeasure μ] (F : Family K α) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hC : EpochContract μ θ Yev Ycal ℱ) {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) :
    μ {ω | ∃ h, Entered F 0 (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F 0 (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F 0 (dec 0 (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ ∃ y ∈ F.S a, θ y = thetaStar θ}
      ≤ ENNReal.ofReal (δ / 15) :=
  c13_exact_zero μ F θ (loE Yev Ycal T) (hiE Yev Ycal T) hδ hθ
    (fun h i m _ => c13_hcov F 0 hδ hδ1 hθ hC hT h i m)

end c13

/-! ## Cost: everything from the single input `thm:c11-single-cost`
(`thm:c12-cost`, `lem:c13-epoch-cost`, `thm:c13-total`, cost part of `cor:c13-exact`) -/

section cost

universe u

/-- `D_i = min{1/(2r²), 128(s_i/r² + 1/r)}` of `eq:c11-D`. -/
def Dr (s r : ℝ) : ℝ := min (1 / (2 * r ^ 2)) (128 * (s / r ^ 2 + 1 / r))

/-- `B_i(η) = 128 D_i Q_i(η) + 16 D_i`, `Q_i(η) = A(η) + 2 log 3 + 3 log(32 D_i) + 6`,
`A(η) = log(8/η) + 1` (`eq:c11-B`). -/
def Br (η s r : ℝ) : ℝ :=
  128 * Dr s r * (Real.log (8 / η) + 1 + 2 * Real.log 3 + 3 * Real.log (32 * Dr s r) + 6) +
    16 * Dr s r

lemma Br_rad (η s : ℝ) (m : ℕ) : Br η s (NewC12.rad m) = Bc η s m := rfl

/-- **The statement of `thm:c11-single-cost` (Cost of adaptive coordinate precision) that the
composition needs: the one remaining input.**

One call of `Estimate(i, r, η)`, `0 < r ≤ 1/16`, `0 < η < 1`, on any probability space.
Stage `ℓ` has `2^ℓ` calibration observations `Yc ℓ t` (filtration `𝒞 ℓ`) and `2^ℓ` evaluation
observations `Ye ℓ t` (filtration `ℱ ℓ`, whose time `0` contains the calibration block).  All
observations lie in `[0,1]`, have conditional mean `θ` and conditional variance at most `s`
(`eq:c11-variances`, `0 ≤ s ≤ 1/4`) given their past.  `T` are admissible stage budgets
(`eq:c11-stage-budget`), `stop` is the first stage with `R_ℓ ≤ r` (`eq:c11-radius`), and `H` is
any event of the entry history (in the time-`0` σ-algebra of every calibration block).  Then the
number `N = ∑_{ℓ ≤ stop} 2·2^ℓ` of observations of the call satisfies
`E[N; H] ≤ B_i(η) · P(H)`, i.e. `E[N | entry history] ≤ B_i(η)` (`eq:c11-single-cost`,
`eq:c11-B`). -/
def C11SingleCost.{v} : Prop :=
  ∀ (Ω : Type v) (m0 : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒞 ℱ : ℕ → Filtration ℕ m0) (Yc Ye : ℕ → ℕ → Ω → ℝ) (θ s r η : ℝ) (T : ℕ → ℝ)
    (stop : Ω → ℕ) (H : Set Ω),
    0 < r → r ≤ 1 / 16 → 0 < η → η < 1 → 0 ≤ s → s ≤ 1 / 4 → θ ∈ Set.Icc (0 : ℝ) 1 →
    (∀ ℓ : ℕ, Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) ≤ T ℓ ∧
      T ℓ ≤ Real.log (2 * (ℓ + 2) / (η / ((ℓ + 1) * (ℓ + 2)))) + 1) →
    (∀ ℓ t, Measurable[𝒞 ℓ (t + 1)] (Yc ℓ t)) →
    (∀ ℓ t ω, Yc ℓ t ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ℓ t, μ[Yc ℓ t | 𝒞 ℓ t] =ᵐ[μ] fun _ => θ) →
    (∀ ℓ t, μ[fun ω => (Yc ℓ t ω - θ) ^ 2 | 𝒞 ℓ t] ≤ᵐ[μ] fun _ => s) →
    (∀ ℓ t, 𝒞 ℓ t ≤ ℱ ℓ 0) →
    (∀ ℓ t, Measurable[ℱ ℓ (t + 1)] (Ye ℓ t)) →
    (∀ ℓ t ω, Ye ℓ t ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ℓ t, μ[Ye ℓ t | ℱ ℓ t] =ᵐ[μ] fun _ => θ) →
    (∀ ℓ t, μ[fun ω => (Ye ℓ t ω - θ) ^ 2 | ℱ ℓ t] ≤ᵐ[μ] fun _ => s) →
    (∀ ℓ, MeasurableSet[𝒞 ℓ 0] H) →
    ((∀ ω, stageR (Ye (stop ω)) (stageMean (Yc (stop ω)) (stop ω)) (T (stop ω)) (stop ω) ω ≤ r) ∧
      ∀ ω ℓ, ℓ < stop ω → r < stageR (Ye ℓ) (stageMean (Yc ℓ) ℓ) (T ℓ) ℓ ω) →
    ∫⁻ ω in H, ((∑ ℓ ∈ range (stop ω + 1), 2 * 2 ^ ℓ : ℕ) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (Br η s r) * μ H

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {K : ℕ} [NeZero K] {α : Type*}

/-- **The additional contract for the cost results** (one epoch): the calibration observations
are a martingale-difference array too (filtration `𝒞 i m ℓ` of the calibration block of stage
`ℓ` of call `(i, m)`, contained in the past of the stage's evaluation block), all conditional
variances are at most `s_i` (`eq:c11-variances`), and the observations of earlier rounds belong
to the past of the calibration block. -/
structure CostContract (μ : Measure Ω) (θ s : Fin K → ℝ)
    (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (ℱ 𝒞 : Fin K → ℕ → ℕ → Filtration ℕ m0) : Prop where
  cal_adapted : ∀ i m ℓ t, Measurable[𝒞 i m ℓ (t + 1)] (Ycal i m ℓ t)
  cal_mean : ∀ i m ℓ t, μ[Ycal i m ℓ t | 𝒞 i m ℓ t] =ᵐ[μ] fun _ => θ i
  cal_var : ∀ i m ℓ t, μ[fun ω => (Ycal i m ℓ t ω - θ i) ^ 2 | 𝒞 i m ℓ t] ≤ᵐ[μ] fun _ => s i
  ev_var : ∀ i m ℓ t, μ[fun ω => (Yev i m ℓ t ω - θ i) ^ 2 | ℱ i m ℓ t] ≤ᵐ[μ] fun _ => s i
  cal_le : ∀ i m ℓ t, 𝒞 i m ℓ t ≤ ℱ i m ℓ 0
  rounds_past_cal : ∀ i m ℓ j m' ℓ' t, m' < m →
    Measurable[𝒞 i m ℓ 0] (Yev j m' ℓ' t) ∧ Measurable[𝒞 i m ℓ 0] (Ycal j m' ℓ' t)

/-- The cost contract of the restarted policy. -/
structure EpochCostContract (μ : Measure Ω) (θ s : Fin K → ℝ)
    (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (ℱ 𝒞 : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0) : Prop where
  epoch : ∀ h, CostContract μ θ s (Yev h) (Ycal h) (ℱ h) (𝒞 h)
  epochs_past_cal : ∀ h i m ℓ h' j m' ℓ' t, h' < h →
    Measurable[𝒞 h i m ℓ 0] (Yev h' j m' ℓ' t) ∧ Measurable[𝒞 h i m ℓ 0] (Ycal h' j m' ℓ' t)

/-- Charged observation count of call `(i, m)`: the routine's count if the call is entered,
zero otherwise. -/
def Ncall (F : Family K α) (ε : ℝ) (Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ) (T : ℕ → ℝ)
    (i : Fin K) (m : ℕ) : Ω → ℝ≥0∞ :=
  (QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m).indicator
    (fun ω => (obs Yev Ycal T i m ω : ℝ≥0∞))

/-- Charged observation count of call `(i, m)` of epoch `h` (zero if the epoch or the call is
not entered). -/
def NcallE (F : Family K α) (ε : ℝ) (Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ)
    (T : ℕ → ℕ → ℝ) (h : ℕ) (i : Fin K) (m : ℕ) : Ω → ℝ≥0∞ :=
  (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h).indicator
    (Ncall F ε (Yev h) (Ycal h) (T h) i m)

lemma setLIntegral_indicator_inter {μ : Measure Ω} {E Q : Set Ω} (hQ : MeasurableSet Q)
    (f : Ω → ℝ≥0∞) : ∫⁻ ω in E, Q.indicator f ω ∂μ = ∫⁻ ω in E ∩ Q, f ω ∂μ := by
  rw [lintegral_indicator hQ, Measure.restrict_restrict hQ, Set.inter_comm]

section oneEpoch

variable {μ : Measure Ω} {θ s : Fin K → ℝ} {Yev Ycal : Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
  {ℱ 𝒞 : Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma measurable_Ncall (hC : Contract μ θ Yev Ycal ℱ) (F : Family K α) (ε : ℝ) (T : ℕ → ℝ)
    (i : Fin K) (m : ℕ) : Measurable (Ncall F ε Yev Ycal T i m) :=
  (measurable_obs (fun ℓ t => hC.ev_meas i m ℓ t) (fun ℓ t => hC.cal_meas i m ℓ t)).indicator
    (hC.measurableSet_QSet' F ε T i m)

/-- **Expected cost of a reached call, from `thm:c11-single-cost`** ("conditional on every entry
history", averaged): for every event `E` of the entry history of call `(i, m)`,
`E[N_{i,m}; E ∩ {call entered}] ≤ B_{i,m}(η) · P(E ∩ {call entered})`. -/
theorem call_cost (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ] (F : Family K α)
    (ε : ℝ) (hC : Contract μ θ Yev Ycal ℱ) (hK : CostContract μ θ s Yev Ycal ℱ 𝒞)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) {T : ℕ → ℝ} (hT : TOK η T) (i : Fin K) (m : ℕ) {E : Set Ω}
    (hE : ∀ ℓ, MeasurableSet[𝒞 i m ℓ 0] E) :
    ∫⁻ ω in E ∩ QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m,
        (obs Yev Ycal T i m ω : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (Bc η (s i) m) *
        μ (E ∩ QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m) := by
  have hQ : ∀ ℓ, MeasurableSet[𝒞 i m ℓ 0] (QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m) :=
    fun ℓ => CloseC12.measurableSet_QSet (mΩ := 𝒞 i m ℓ 0) F ε (n := m)
      (fun j m' hm' => measurable_lo (mΩ := 𝒞 i m ℓ 0)
        (fun ℓ' t => (hK.rounds_past_cal i m ℓ j m' ℓ' t hm').1)
        (fun ℓ' t => (hK.rounds_past_cal i m ℓ j m' ℓ' t hm').2))
      (fun j m' hm' => measurable_hi (mΩ := 𝒞 i m ℓ 0)
        (fun ℓ' t => (hK.rounds_past_cal i m ℓ j m' ℓ' t hm').1)
        (fun ℓ' t => (hK.rounds_past_cal i m ℓ j m' ℓ' t hm').2)) i le_rfl
  have h := hcost Ω m0 μ (𝒞 i m) (ℱ i m) (Ycal i m) (Yev i m) (θ i) (s i) (NewC12.rad m) η T
    (stp Yev Ycal T i m) (E ∩ QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m)
    (NewC12.rad_pos m) (rad_le_sixteenth m) hη hη1 (hs i).1 (hs i).2 ⟨(hθ i).1, (hθ i).2⟩ hT
    (hK.cal_adapted i m) (hC.cal_range i m) (hK.cal_mean i m) (hK.cal_var i m) (hK.cal_le i m)
    (hC.ev_adapted i m) (hC.ev_range i m) (hC.ev_mean i m) (hK.ev_var i m)
    (fun ℓ => (hE ℓ).inter (hQ ℓ))
    ⟨fun ω => stp_spec' Yev Ycal T hη hT i m ω,
      fun ω ℓ hℓ => not_le.1 (stp_min Yev Ycal T hℓ)⟩
  rw [Br_rad] at h
  exact h

/-- The cost hypothesis `hcost` of `NewC12.c12_cost`, derived from `thm:c11-single-cost`. -/
theorem c12_hcost (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ] (F : Family K α)
    (ε : ℝ) (hC : Contract μ θ Yev Ycal ℱ) (hK : CostContract μ θ s Yev Ycal ℱ 𝒞)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) {T : ℕ → ℝ} (hT : TOK η T) (i : Fin K) (m : ℕ) :
    ∫⁻ ω, Ncall F ε Yev Ycal T i m ω ∂μ ≤
      ENNReal.ofReal (Bc η (s i) m) * μ (QSet F ε (lo Yev Ycal T) (hi Yev Ycal T) i m) := by
  have h := call_cost hcost F ε hC hK hθ hs hη hη1 hT i m (E := Set.univ)
    (fun _ => MeasurableSet.univ)
  rw [Set.univ_inter] at h
  unfold Ncall
  rw [lintegral_indicator (hC.measurableSet_QSet' F ε T i m)]
  exact h

/-- **`thm:c12-cost` (Explicit gap-sensitive expected cost), both lines of `eq:c12-cost`, for
the concrete routine, from `thm:c11-single-cost` alone.**  `τ = N_init + ∑_{i, m ≤ M} N_{i,m}`
where `N_{i,m}` is the number of observations of the concrete call `(i, m)` (zero if it is not
entered).  Under the observation contracts,
`E τ ≤ N_init + 2 C_* ∑_i (D_{i,k_i} + ζ D_{i,M}) ≤ N_init + 2 C_* (1 + δ/64) ∑_i D_{i,k_i}`.
Composition: `NewC12.c12_cost` with `hw` (`width_tab`), `hN` (`measurable_Ncall`), `hcov`
(`c12_hcov`) derived and `hcost` obtained from the single hypothesis `C11SingleCost`. -/
theorem c12_cost_concrete (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ]
    (F : Family K α) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : Contract μ θ Yev Ycal ℱ) (hK : CostContract μ θ s Yev Ycal ℱ 𝒞) {T : ℕ → ℝ}
    (hT : TOK (etaC K δ ε) T) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    ∫⁻ ω, (ENNReal.ofReal Ninit +
        ∑ i, ∑ m ∈ range (Mc ε + 1), Ncall F ε Yev Ycal T i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε))) ∧
    Ninit + 2 * Cstar K δ ε *
        ∑ i, (Dsc (s i) (kIdx (gI F ε θ i)) + zetaC δ ε * Dsc (s i) (Mc ε)) ≤
      Ninit + 2 * Cstar K δ ε * (1 + δ / 64) * ∑ i, Dsc (s i) (kIdx (gI F ε θ i)) :=
  c12_cost μ F ε θ (lo Yev Ycal T) (hi Yev Ycal T) hδ hδ1 hε hε1 hθ s (fun i => (hs i).1)
    (fun ω => width_tab Yev Ycal T ω) (Ncall F ε Yev Ycal T)
    (fun i m => measurable_Ncall hC F ε T i m) hNi
    (fun i m _ => c12_hcov F hδ hδ1 hε hε1 hθ hC hT i m)
    (fun i m _ => c12_hcost hcost F ε hC hK hθ hs (etaC_pos K hδ hε)
      (etaC_lt_one K hδ hδ1 hε hε1) hT i m)

/-- **`thm:c12-cost`, order form `eq:c12-order`, for the concrete routine**:
`E τ ≤ N_init + C ∑_i (s_i/g_i² + 1/g_i)(log(K/δ) + log(1/ε))`, `C = 3·7312·32768`. -/
theorem c12_cost_order_concrete (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ]
    (F : Family K α) (hK2 : 2 ≤ K) {ε δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : Contract μ θ Yev Ycal ℱ) (hK : CostContract μ θ s Yev Ycal ℱ 𝒞) {T : ℕ → ℝ}
    (hT : TOK (etaC K δ ε) T) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    ∫⁻ ω, (ENNReal.ofReal Ninit +
        ∑ i, ∑ m ∈ range (Mc ε + 1), Ncall F ε Yev Ycal T i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 7312 * 32768 *
        ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
          (Real.log (K / δ) + Real.log (1 / ε))) :=
  c12_cost_order μ F ε θ (lo Yev Ycal T) (hi Yev Ycal T) hK2 hδ hδ2 hε hε1 hθ s
    (fun i => (hs i).1) (fun ω => width_tab Yev Ycal T ω) (Ncall F ε Yev Ycal T)
    (fun i m => measurable_Ncall hC F ε T i m) hNi
    (fun i m _ => c12_hcov F hδ (by linarith) hε hε1 hθ hC hT i m)
    (fun i m _ => c12_hcost hcost F ε hC hK hθ hs (etaC_pos K hδ hε)
      (etaC_lt_one K hδ (by linarith) hε hε1) hT i m)

/-- **`lem:c13-epoch-cost` (Conditional epoch cost), for the concrete routine, from
`thm:c11-single-cost` alone.**  The tables are those of one epoch with horizon `h` and
confidence `η_h`; `E` is any event of the epoch's entry history (in the past of every
calibration block of the epoch).  Then the expected observation cost of the whole epoch on `E`
is at most `C_δ ∑_i B_{i,min{k_i,h}}(η_h) · P(E)`, good and bad histories together. -/
theorem c13_epoch_cost_concrete (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ]
    (F : Family K α) {ε δ : ℝ} (h : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : Contract μ θ Yev Ycal ℱ) (hK : CostContract μ θ s Yev Ycal ℱ 𝒞) {T : ℕ → ℝ}
    (hT : TOK (etaE K δ h) T) {E : Set Ω} (hE : ∀ i m ℓ, MeasurableSet[𝒞 i m ℓ 0] E) :
    ∫⁻ ω in E, ∑ i, ∑ m ∈ range (h + 1), Ncall F ε Yev Ycal T i m ω ∂μ ≤
      ENNReal.ofReal (Cdel δ * ∑ i, Bc (etaE K δ h) (s i) (min (kIdx (gI F ε θ i)) h)) * μ E :=
  c13_epoch_cost μ F ε θ (lo Yev Ycal T) (hi Yev Ycal T) E h hδ hδ1 hε hG0 hθ s
    (fun i => (hs i).1) (fun ω => width_tab Yev Ycal T ω) (Ncall F ε Yev Ycal T)
    (fun i m => measurable_Ncall hC F ε T i m)
    (fun i m _ => cov_core F ε hC hθ (etaE_pos K hδ h) (etaE_le_one K hδ hδ1 h) hT i m
      (fun ℓ => hK.cal_le i m ℓ 0 _ (hE i m ℓ)))
    (fun i m _ => by
      unfold Ncall
      rw [setLIntegral_indicator_inter (hC.measurableSet_QSet' F ε T i m)]
      exact call_cost hcost F ε hC hK hθ hs (etaE_pos K hδ h) (etaE_lt_one K hδ hδ1 h) hT i m
        (hE i m))

end oneEpoch

section epochs

variable {μ : Measure Ω} {θ s : Fin K → ℝ} {Yev Ycal : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ}
  {ℱ 𝒞 : ℕ → Fin K → ℕ → ℕ → Filtration ℕ m0}

lemma measurable_NcallE (hC : EpochContract μ θ Yev Ycal ℱ) (F : Family K α) (ε : ℝ)
    (T : ℕ → ℕ → ℝ) (h : ℕ) (i : Fin K) (m : ℕ) : Measurable (NcallE F ε Yev Ycal T h i m) :=
  (measurable_Ncall (hC.epoch h) F ε (T h) i m).indicator (hC.measurableSet_EntSet' F ε T h)

/-- The cost hypothesis `hcost` of `NewC12.c13_total`, derived from `thm:c11-single-cost`. -/
theorem c13_hcost (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ] (F : Family K α)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4) (hC : EpochContract μ θ Yev Ycal ℱ)
    (hK : EpochCostContract μ θ s Yev Ycal ℱ 𝒞) {T : ℕ → ℕ → ℝ}
    (hT : ∀ h, TOK (etaE K δ h) (T h)) (h : ℕ) (i : Fin K) (m : ℕ) :
    ∫⁻ ω in EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h, NcallE F ε Yev Ycal T h i m ω ∂μ ≤
      ENNReal.ofReal (Bc (etaE K δ h) (s i) m) *
        μ (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h ∩
          QE F ε (loE Yev Ycal T) (hiE Yev Ycal T) h i m) := by
  have hEnt : ∀ ℓ, MeasurableSet[𝒞 h i m ℓ 0]
      (EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) := fun ℓ =>
    CloseC12.measurableSet_EntSet (mΩ := 𝒞 h i m ℓ 0) F ε h
      (fun h' j m' hh' => measurable_lo (mΩ := 𝒞 h i m ℓ 0)
        (fun ℓ' t => (hK.epochs_past_cal h i m ℓ h' j m' ℓ' t hh').1)
        (fun ℓ' t => (hK.epochs_past_cal h i m ℓ h' j m' ℓ' t hh').2))
      (fun h' j m' hh' => measurable_hi (mΩ := 𝒞 h i m ℓ 0)
        (fun ℓ' t => (hK.epochs_past_cal h i m ℓ h' j m' ℓ' t hh').1)
        (fun ℓ' t => (hK.epochs_past_cal h i m ℓ h' j m' ℓ' t hh').2))
  have h1 : ∫⁻ ω in EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h,
        NcallE F ε Yev Ycal T h i m ω ∂μ ≤
      ∫⁻ ω in EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h,
        Ncall F ε (Yev h) (Ycal h) (T h) i m ω ∂μ :=
    lintegral_mono fun ω => Set.indicator_le_self _ _ ω
  refine h1.trans ?_
  unfold Ncall
  rw [setLIntegral_indicator_inter ((hC.epoch h).measurableSet_QSet' F ε (T h) i m)]
  exact call_cost hcost F ε (hC.epoch h) (hK.epoch h) hθ hs (etaE_pos K hδ h)
    (etaE_lt_one K hδ hδ1 h) (hT h) i m hEnt

/-- **`thm:c13-total` (Expected cost without a final-tolerance logarithm), `eq:c13-total`, for
the concrete routine, from `thm:c11-single-cost` alone.**
`τ = N_init + ∑_h ∑_{i, m ≤ h} N_{h,i,m}`, where `N_{h,i,m}` is the number of observations of
the concrete call `(i, m)` of epoch `h` (zero if not entered).  If `G > 0`, under the
observation contracts,
`E τ ≤ N_init + C_δ ∑_i [(H - k_i + 2 + ρ/(1-ρ)) B_{i,k_i}(η_H) + 128 D_{i,k_i} c₀ ρ/(1-ρ)²]`.
Composition: `NewC12.c13_total` with `hw`, `hN`, `hEm`, `hN0`, `hcov` derived and `hcost`
obtained from the single hypothesis `C11SingleCost`. -/
theorem c13_total_concrete (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ]
    (F : Family K α) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : EpochContract μ θ Yev Ycal ℱ) (hK : EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    ∫⁻ ω, (ENNReal.ofReal Ninit +
        ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + Cdel δ *
        ∑ i, totalTerm K δ (s i) (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i))) :=
  c13_total μ F ε θ (loE Yev Ycal T) (hiE Yev Ycal T) hδ hδ1 hε hG0 hθ s (fun i => (hs i).1)
    (fun ω h => width_tabE Yev Ycal T ω h) (NcallE F ε Yev Ycal T)
    (fun h i m => measurable_NcallE hC F ε T h i m) hNi
    (fun h => hC.measurableSet_EntSet' F ε T h)
    (fun h i m ω hω => Set.indicator_of_notMem hω _)
    (fun h i m _ => c13_hcov F ε hδ hδ1 hθ hC hT h i m)
    (fun h i m _ => c13_hcost hcost F ε hδ hδ1 hθ hs hC hK hT h i m)

/-- **`thm:c13-total`, order form `eq:c13-order`, for the concrete routine** (the cost clause of
the main-text `thm:main-gap-exact`):
`E τ ≤ N_init + C ∑_i (s_i/g_i² + 1/g_i)(1 + log(g_i/G))(log(K/δ) + log(1/G))`,
`C = 3·36480·32768`. -/
theorem c13_total_order_concrete (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ]
    (F : Family K α) (hK2 : 2 ≤ K) {ε δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hG0 : 0 < Gsep F ε θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4) (hC : EpochContract μ θ Yev Ycal ℱ)
    (hK : EpochCostContract μ θ s Yev Ycal ℱ 𝒞) {T : ℕ → ℕ → ℝ}
    (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    ∫⁻ ω, (ENNReal.ofReal Ninit +
        ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + 3 * 36480 * 32768 *
        ∑ i, (s i / gI F ε θ i ^ 2 + 1 / gI F ε θ i) *
          (1 + Real.log (gI F ε θ i / Gsep F ε θ)) *
          (Real.log (K / δ) + Real.log (1 / Gsep F ε θ))) :=
  (c13_total_concrete hcost F hδ (by linarith) hε hG0 hθ hs hC hK hT hNi).trans
    (ENNReal.ofReal_le_ofReal (by
      linarith [c13_order F hK2 hδ hδ2 hε1 θ hG0 hθ s (fun i => (hs i).1)]))

/-- **`cor:c13-exact` (Uniform bound down to zero tolerance), in full, for the concrete routine,
from `thm:c11-single-cost` alone.**  Fix a pool with `Γ₀ > 0`.  For every `0 ≤ ε ≤ Γ₀`, under
the observation contracts, the restarted policy is `δ`-safe (error `≤ δ/15`), returns almost
surely, and its expected cost obeys `eq:c13-total` with `G = Γ₀`, `g_i = max{Γ₀, Δ_i}` — a bound
that does not depend on `ε`.  (Safety and return need no cost input: `c13_exact_safe_return`;
the zero-tolerance clause is `c13_exact_zero_concrete`.) -/
theorem c13_exact_concrete (hcost : C11SingleCost.{u}) [IsProbabilityMeasure μ]
    (F : Family K α) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hΓ : 0 < Gam0 F θ)
    (hεΓ : ε ≤ Gam0 F θ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 / 4)
    (hC : EpochContract μ θ Yev Ycal ℱ) (hK : EpochCostContract μ θ s Yev Ycal ℱ 𝒞)
    {T : ℕ → ℕ → ℝ} (hT : ∀ h, TOK (etaE K δ h) (T h)) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    μ {ω | ∃ h, Entered F ε (loE Yev Ycal T ω) (hiE Yev Ycal T ω) h ∧ ∃ m, m ≤ h ∧
        NoRet F ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m ∧
        ∃ a, Passes F ε (dec ε (loE Yev Ycal T ω h) (hiE Yev Ycal T ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧
    μ (⋂ h, EntSet F ε (loE Yev Ycal T) (hiE Yev Ycal T) h) = 0 ∧
    ∫⁻ ω, (ENNReal.ofReal Ninit +
        ∑' h, ∑ i, ∑ m ∈ range (h + 1), NcallE F ε Yev Ycal T h i m ω) ∂μ ≤
      ENNReal.ofReal (Ninit + Cdel δ *
        ∑ i, totalTerm K δ (s i) (kIdx (Gam0 F θ)) (kIdx (max (Gam0 F θ) (gapD θ i)))) :=
  c13_exact μ F ε θ (loE Yev Ycal T) (hiE Yev Ycal T) hδ hδ1 hε hΓ hεΓ hθ s
    (fun i => (hs i).1) (fun ω h => width_tabE Yev Ycal T ω h) (NcallE F ε Yev Ycal T)
    (fun h i m => measurable_NcallE hC F ε T h i m) hNi
    (fun h => hC.measurableSet_EntSet' F ε T h)
    (fun h i m ω hω => Set.indicator_of_notMem hω _)
    (fun h i m _ => c13_hcov F ε hδ hδ1 hθ hC hT h i m)
    (fun h i m _ => c13_hcost hcost F ε hδ hδ1 hθ hs hC hK hT h i m)

end epochs

end cost

/-! ## The contracts hold for independent observations; a concrete probability space

The contracts above are stated for general (martingale) observation arrays.  Here they are
*proved* for a table of independent observations with means `θ_i` (the i.i.d.-per-terminal
model is a special case), with explicit filtrations, and such a table is constructed on the
product space of Bernoulli laws.  This shows that the hypotheses of all the theorems of this
file are jointly satisfiable with genuinely random observations. -/

section indep

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {K : ℕ}

/-- A slot of the observation table: `(b, h, i, m, ℓ, t)` is the `t`-th evaluation (`b = true`)
or calibration (`b = false`) observation of stage `ℓ` of the call `(i, m)` of epoch `h`. -/
abbrev Slot (K : ℕ) : Type := Bool × ℕ × Fin K × ℕ × ℕ × ℕ

/-- Evaluation observations of a slot table. -/
def evOf (X : Slot K → Ω → ℝ) : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ :=
  fun h i m ℓ t => X (true, h, i, m, ℓ, t)

/-- Calibration observations of a slot table. -/
def calOf (X : Slot K → Ω → ℝ) : ℕ → Fin K → ℕ → ℕ → ℕ → Ω → ℝ :=
  fun h i m ℓ t => X (false, h, i, m, ℓ, t)

/-- Slots in the past of the `t`-th evaluation observation of stage `ℓ` of call `(h, i, m)`:
everything except the evaluation observations `t' ≥ t` of that block. -/
def evPast (h : ℕ) (i : Fin K) (m ℓ t : ℕ) : Set (Slot K) :=
  {σ | ∀ t', t ≤ t' → σ ≠ (true, h, i, m, ℓ, t')}

/-- Slots in the past of the `t`-th calibration observation of stage `ℓ` of call `(h, i, m)`:
everything except that stage's evaluation block and its calibration observations `t' ≥ t`. -/
def calPast (h : ℕ) (i : Fin K) (m ℓ t : ℕ) : Set (Slot K) :=
  {σ | (∀ t', σ ≠ (true, h, i, m, ℓ, t')) ∧ ∀ t', t ≤ t' → σ ≠ (false, h, i, m, ℓ, t')}

/-- The σ-algebra generated by the observations in a set of slots. -/
@[reducible] def sig (X : Slot K → Ω → ℝ) (S : Set (Slot K)) : MeasurableSpace Ω :=
  ⨆ σ ∈ S, MeasurableSpace.comap (X σ) inferInstance

lemma sig_mono (X : Slot K → Ω → ℝ) {S S' : Set (Slot K)} (h : S ⊆ S') : sig X S ≤ sig X S' :=
  biSup_mono h

lemma sig_le (X : Slot K → Ω → ℝ) (hX : ∀ σ, Measurable (X σ)) (S : Set (Slot K)) :
    sig X S ≤ m0 :=
  iSup₂_le fun σ _ => (hX σ).comap_le

lemma measurable_sig (X : Slot K → Ω → ℝ) {S : Set (Slot K)} {σ : Slot K} (hσ : σ ∈ S) :
    Measurable[sig X S] (X σ) :=
  (comap_measurable (X σ)).mono (le_biSup (fun σ => MeasurableSpace.comap (X σ) inferInstance) hσ)
    le_rfl

/-- Filtration of the evaluation block of stage `ℓ` of call `(h, i, m)`. -/
def evFil (X : Slot K → Ω → ℝ) (hX : ∀ σ, Measurable (X σ)) (h : ℕ) (i : Fin K) (m ℓ : ℕ) :
    Filtration ℕ m0 where
  seq t := sig X (evPast h i m ℓ t)
  mono' := fun a b hab => sig_mono X fun σ hσ t' ht' => hσ t' (le_trans hab ht')
  le' := fun t => sig_le X hX _

/-- Filtration of the calibration block of stage `ℓ` of call `(h, i, m)`. -/
def calFil (X : Slot K → Ω → ℝ) (hX : ∀ σ, Measurable (X σ)) (h : ℕ) (i : Fin K) (m ℓ : ℕ) :
    Filtration ℕ m0 where
  seq t := sig X (calPast h i m ℓ t)
  mono' := fun a b hab => sig_mono X fun σ hσ => ⟨hσ.1, fun t' ht' => hσ.2 t' (le_trans hab ht')⟩
  le' := fun t => sig_le X hX _

/-- Independence: an observation outside `S` has constant conditional expectation given the
observations in `S`, for every measurable function of it. -/
lemma condExp_sig {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Slot K → Ω → ℝ}
    (hI : iIndepFun X μ) (hX : ∀ σ, Measurable (X σ)) {σ0 : Slot K} {S : Set (Slot K)}
    (hσ0 : σ0 ∉ S) {g : ℝ → ℝ} (hg : Measurable g) :
    μ[fun ω => g (X σ0 ω) | sig X S] =ᵐ[μ] fun _ => ∫ ω, g (X σ0 ω) ∂μ := by
  have hind : iIndep (fun σ => MeasurableSpace.comap (X σ) inferInstance) μ :=
    (iIndepFun_iff_iIndep _ _ _).1 hI
  have h1 := indep_iSup_of_disjoint (fun σ => (hX σ).comap_le) hind
    (S := {σ0}) (T := S) (Set.disjoint_singleton_left.2 hσ0)
  rw [_root_.iSup_singleton] at h1
  exact condExp_indep_eq (hX σ0).comap_le (sig_le X hX S)
    ((hg.comp (comap_measurable (X σ0))).stronglyMeasurable) h1

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Slot K → Ω → ℝ} {θ s : Fin K → ℝ}

/-- **Independent observations satisfy the observation contract.**  If the table `X` consists of
independent `[0,1]`-valued observations and every observation of terminal `i` has mean `θ_i`,
then the restarted-policy contract `EpochContract` holds with the explicit filtrations `evFil`.
(In particular the one-epoch `Contract` holds for each epoch's table.) -/
theorem indep_epochContract (hI : iIndepFun X μ) (hX : ∀ σ, Measurable (X σ))
    (hrange : ∀ σ ω, X σ ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ b h i m ℓ t, ∫ ω, X (b, h, i, m, ℓ, t) ω ∂μ = θ i) :
    EpochContract μ θ (evOf X) (calOf X) (evFil X hX) where
  epoch h :=
    { ev_adapted := fun i m ℓ t => measurable_sig X (S := evPast h i m ℓ (t + 1)) (by
        intro t' ht' he
        simp only [Prod.mk.injEq, true_and] at he
        omega)
      ev_range := fun i m ℓ t ω => hrange _ ω
      ev_mean := fun i m ℓ t => by
        have h1 := condExp_sig hI hX (σ0 := (true, h, i, m, ℓ, t)) (S := evPast h i m ℓ t)
          (fun hmem => hmem t le_rfl rfl) measurable_id
        simp only [id] at h1
        rw [hmean] at h1
        exact h1
      cal_past := fun i m ℓ t => measurable_sig X (S := evPast h i m ℓ 0) (by
        intro t' _ he
        simp at he)
      cal_range := fun i m ℓ t ω => hrange _ ω
      rounds_past := fun i m ℓ j m' ℓ' t hm' =>
        ⟨measurable_sig X (S := evPast h i m ℓ 0) (by
            intro t' _ he
            simp only [Prod.mk.injEq, true_and] at he
            omega),
          measurable_sig X (S := evPast h i m ℓ 0) (by
            intro t' _ he
            simp at he)⟩ }
  epochs_past h i m ℓ h' j m' ℓ' t hh' :=
    ⟨measurable_sig X (S := evPast h i m ℓ 0) (by
        intro t' _ he
        simp only [Prod.mk.injEq, true_and] at he
        omega),
      measurable_sig X (S := evPast h i m ℓ 0) (by
        intro t' _ he
        simp at he)⟩

/-- **Independent observations satisfy the cost contract**, when moreover every observation of
terminal `i` has variance at most `s_i`. -/
theorem indep_epochCostContract (hI : iIndepFun X μ) (hX : ∀ σ, Measurable (X σ))
    (hmean : ∀ b h i m ℓ t, ∫ ω, X (b, h, i, m, ℓ, t) ω ∂μ = θ i)
    (hvar : ∀ b h i m ℓ t, ∫ ω, (X (b, h, i, m, ℓ, t) ω - θ i) ^ 2 ∂μ ≤ s i) :
    EpochCostContract μ θ s (evOf X) (calOf X) (evFil X hX) (calFil X hX) where
  epoch h :=
    { cal_adapted := fun i m ℓ t => measurable_sig X (S := calPast h i m ℓ (t + 1)) (by
        refine ⟨fun t' he => by simp at he, fun t' ht' he => ?_⟩
        simp only [Prod.mk.injEq, true_and] at he
        omega)
      cal_mean := fun i m ℓ t => by
        have h1 := condExp_sig hI hX (σ0 := (false, h, i, m, ℓ, t)) (S := calPast h i m ℓ t)
          (fun hmem => hmem.2 t le_rfl rfl) measurable_id
        simp only [id] at h1
        rw [hmean] at h1
        exact h1
      cal_var := fun i m ℓ t => by
        have h1 := condExp_sig hI hX (σ0 := (false, h, i, m, ℓ, t)) (S := calPast h i m ℓ t)
          (fun hmem => hmem.2 t le_rfl rfl)
          (g := fun x => (x - θ i) ^ 2) ((measurable_id.sub_const _).pow_const 2)
        filter_upwards [h1] with ω hω
        show (μ[fun ω => (X (false, h, i, m, ℓ, t) ω - θ i) ^ 2 | sig X (calPast h i m ℓ t)]) ω
          ≤ s i
        rw [hω]
        exact hvar false h i m ℓ t
      ev_var := fun i m ℓ t => by
        have h1 := condExp_sig hI hX (σ0 := (true, h, i, m, ℓ, t)) (S := evPast h i m ℓ t)
          (fun hmem => hmem t le_rfl rfl)
          (g := fun x => (x - θ i) ^ 2) ((measurable_id.sub_const _).pow_const 2)
        filter_upwards [h1] with ω hω
        show (μ[fun ω => (X (true, h, i, m, ℓ, t) ω - θ i) ^ 2 | sig X (evPast h i m ℓ t)]) ω
          ≤ s i
        rw [hω]
        exact hvar true h i m ℓ t
      cal_le := fun i m ℓ t => sig_mono X fun σ hσ t' _ => hσ.1 t'
      rounds_past_cal := fun i m ℓ j m' ℓ' t hm' =>
        ⟨measurable_sig X (S := calPast h i m ℓ 0) (by
            refine ⟨fun t' he => ?_, fun t' _ he => by simp at he⟩
            simp only [Prod.mk.injEq, true_and] at he
            omega),
          measurable_sig X (S := calPast h i m ℓ 0) (by
            refine ⟨fun t' he => by simp at he, fun t' _ he => ?_⟩
            simp only [Prod.mk.injEq, true_and] at he
            omega)⟩ }
  epochs_past_cal h i m ℓ h' j m' ℓ' t hh' :=
    ⟨measurable_sig X (S := calPast h i m ℓ 0) (by
        refine ⟨fun t' he => ?_, fun t' _ he => by simp at he⟩
        simp only [Prod.mk.injEq, true_and] at he
        omega),
      measurable_sig X (S := calPast h i m ℓ 0) (by
        refine ⟨fun t' he => by simp at he, fun t' _ he => ?_⟩
        simp only [Prod.mk.injEq, true_and] at he
        omega)⟩

end indep

/-! ## A concrete probability space: independent Bernoulli observations -/

section bernoulli

variable {K : ℕ}

/-- The product probability space of the observation table: slot `(b, h, i, m, ℓ, t)` carries an
independent Bernoulli(`θ_i`) observation. -/
def bernSpace (θ : Fin K → ℝ) : Measure (Slot K → ℝ) :=
  Measure.infinitePi fun σ : Slot K => bern (θ σ.2.2.1)

instance (θ : Fin K → ℝ) : IsProbabilityMeasure (bernSpace θ) := by
  unfold bernSpace; infer_instance

/-- The observation in slot `σ` (clipped to `[0,1]`, which does not change its law). -/
def bernObs : Slot K → (Slot K → ℝ) → ℝ := fun σ ω => max 0 (min (ω σ) 1)

lemma measurable_bernObs (σ : Slot K) : Measurable (bernObs σ) :=
  measurable_const.max ((measurable_pi_apply σ).min measurable_const)

lemma bernObs_range (σ : Slot K) (ω : Slot K → ℝ) : bernObs σ ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma integral_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : ℝ → ℝ) :
    ∫ x, g x ∂(bern p) = (1 - p) * g 0 + p * g 1 := by
  have e : max 0 (min p 1) = p := by rw [min_eq_left h1, max_eq_right h0]
  unfold bern
  rw [e, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  simp [smul_eq_mul]

lemma integral_bernSpace (θ : Fin K → ℝ) (σ : Slot K) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω σ) ∂(bernSpace θ) = ∫ x, g x ∂(bern (θ σ.2.2.1)) := by
  have h := Measure.infinitePi_map_eval (fun σ : Slot K => bern (θ σ.2.2.1)) σ
  rw [← h, integral_map (measurable_pi_apply σ).aemeasurable hg.aestronglyMeasurable]
  rfl

lemma iIndepFun_bernObs (θ : Fin K → ℝ) : iIndepFun (bernObs (K := K)) (bernSpace θ) :=
  iIndepFun_infinitePi (P := fun σ : Slot K => bern (θ σ.2.2.1))
    (X := fun _ x => max 0 (min x 1)) (fun _ => measurable_const.max
      (measurable_id.min measurable_const))

lemma bernObs_mean {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (b : Bool) (h : ℕ)
    (i : Fin K) (m ℓ t : ℕ) : ∫ ω, bernObs (b, h, i, m, ℓ, t) ω ∂(bernSpace θ) = θ i := by
  have h1 := integral_bernSpace θ (b, h, i, m, ℓ, t) (g := fun x => max 0 (min x 1))
    (measurable_const.max (measurable_id.min measurable_const))
  have h2 := integral_bern (hθ i).1 (hθ i).2 (fun x => max 0 (min x 1))
  simp only [bernObs]
  rw [h1, h2]
  simp

lemma bernObs_var {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (b : Bool) (h : ℕ)
    (i : Fin K) (m ℓ t : ℕ) :
    ∫ ω, (bernObs (b, h, i, m, ℓ, t) ω - θ i) ^ 2 ∂(bernSpace θ) ≤ θ i * (1 - θ i) := by
  have h1 := integral_bernSpace θ (b, h, i, m, ℓ, t)
    (g := fun x => (max 0 (min x 1) - θ i) ^ 2)
    (((measurable_const.max (measurable_id.min measurable_const)).sub_const _).pow_const 2)
  have h2 := integral_bern (hθ i).1 (hθ i).2 (fun x => (max 0 (min x 1) - θ i) ^ 2)
  simp only [bernObs]
  rw [h1, h2]
  simp only [min_eq_left zero_le_one, max_self, min_self, max_eq_right zero_le_one]
  nlinarith

/-- **The Bernoulli table satisfies the observation contract** (explicit space, explicit
filtrations, no hypothesis beyond `θ_i ∈ [0,1]`). -/
theorem bern_epochContract {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    EpochContract (bernSpace θ) θ (evOf bernObs) (calOf bernObs)
      (evFil bernObs measurable_bernObs) :=
  indep_epochContract (iIndepFun_bernObs θ) measurable_bernObs bernObs_range (bernObs_mean hθ)

/-- **The Bernoulli table satisfies the cost contract** with `s_i = θ_i (1 - θ_i) ≤ 1/4`. -/
theorem bern_epochCostContract {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    EpochCostContract (bernSpace θ) θ (fun i => θ i * (1 - θ i)) (evOf bernObs)
      (calOf bernObs) (evFil bernObs measurable_bernObs) (calFil bernObs measurable_bernObs) :=
  indep_epochCostContract (iIndepFun_bernObs θ) measurable_bernObs (bernObs_mean hθ)
    (bernObs_var hθ)

lemma bern_var_range {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (i : Fin K) :
    0 ≤ θ i * (1 - θ i) ∧ θ i * (1 - θ i) ≤ 1 / 4 :=
  ⟨mul_nonneg (hθ i).1 (by linarith [(hθ i).2]), by nlinarith [sq_nonneg (θ i - 1 / 2)]⟩

variable [NeZero K] {α : Type*}

/-- **End-to-end instance of `thm:c12-safe`** (no hypothesis on the observations): on the
product space of independent Bernoulli(`θ_i`) observations, the persistent-record policy calling
the concrete routine with the canonical budgets is `δ`-safe; the coverage event has probability
at least `1 - ζ`. -/
theorem c12_safe_bernoulli (F : Family K α) {θ : Fin K → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    bernSpace θ (GoodSet F ε θ
        (lo (evOf bernObs 0) (calOf bernObs 0) (Tstd (etaC K δ ε)))
        (hi (evOf bernObs 0) (calOf bernObs 0) (Tstd (etaC K δ ε))) (Mc ε))ᶜ
      ≤ ENNReal.ofReal (zetaC δ ε) ∧
    bernSpace θ {ω | ∃ m, m ≤ Mc ε ∧
        NoRet F ε (lo (evOf bernObs 0) (calOf bernObs 0) (Tstd (etaC K δ ε)) ω)
          (hi (evOf bernObs 0) (calOf bernObs 0) (Tstd (etaC K δ ε)) ω) m ∧
        ∃ a, Passes F ε (dec ε (lo (evOf bernObs 0) (calOf bernObs 0) (Tstd (etaC K δ ε)) ω)
          (hi (evOf bernObs 0) (calOf bernObs 0) (Tstd (etaC K δ ε)) ω) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal δ := by
  obtain ⟨h1, -, h3, -⟩ := c12_safe_concrete F hδ hδ1 hε hε1 hθ
    ((bern_epochContract hθ).epoch 0) (tok_std (etaC K δ ε))
  exact ⟨h1, h3⟩

/-- **End-to-end instance of `thm:c13-safe` and `thm:c13-complete`** (no hypothesis on the
observations): on the product space of independent Bernoulli(`θ_i`) observations, the restarted
policy calling the concrete routine with the canonical budgets returns an incorrect action with
probability at most `δ/15`, for every `ε` (also `ε = 0`), and if `G > 0`, `ε ≥ 0` it returns
almost surely. -/
theorem c13_safe_complete_bernoulli (F : Family K α) {θ : Fin K → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernSpace θ {ω | ∃ h,
        Entered F ε (loE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) ω)
          (hiE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) ω) h ∧
        ∃ m, m ≤ h ∧
        NoRet F ε (loE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) ω h)
          (hiE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) ω h) m ∧
        ∃ a, Passes F ε (dec ε
            (loE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) ω h)
            (hiE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) ω h) m) a ∧
          ¬ Correct F ε θ a}
      ≤ ENNReal.ofReal (δ / 15) ∧
    (0 ≤ ε → 0 < Gsep F ε θ →
      bernSpace θ (⋂ h, EntSet F ε
        (loE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)))
        (hiE (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h))) h) = 0) :=
  ⟨(c13_safe_concrete F ε hδ hδ1 hθ (bern_epochContract hθ)
      (fun h => tok_std (etaE K δ h))).1,
    fun hε hG0 => (c13_complete_concrete F hδ hδ1 hε hG0 hθ (bern_epochContract hθ)
      (fun h => tok_std (etaE K δ h))).2.1⟩

/-- **The cost theorems on the Bernoulli space depend on `thm:c11-single-cost` only**:
`eq:c13-total` for the restarted policy on independent Bernoulli(`θ_i`) observations, with
`s_i = θ_i(1-θ_i)`. -/
theorem c13_total_bernoulli (hcost : C11SingleCost.{0}) (F : Family K α) {θ : Fin K → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hG0 : 0 < Gsep F ε θ) {Ninit : ℝ} (hNi : 0 ≤ Ninit) :
    ∫⁻ ω, (ENNReal.ofReal Ninit + ∑' h, ∑ i, ∑ m ∈ range (h + 1),
        NcallE F ε (evOf bernObs) (calOf bernObs) (fun h => Tstd (etaE K δ h)) h i m ω)
        ∂(bernSpace θ) ≤
      ENNReal.ofReal (Ninit + Cdel δ * ∑ i, totalTerm K δ (θ i * (1 - θ i))
        (kIdx (Gsep F ε θ)) (kIdx (gI F ε θ i))) :=
  c13_total_concrete hcost F hδ hδ1 hε hG0 hθ (bern_var_range hθ) (bern_epochContract hθ)
    (bern_epochCostContract hθ) (fun h => tok_std (etaE K δ h)) hNi

end bernoulli

end

end JointRootCert.CloseC12
