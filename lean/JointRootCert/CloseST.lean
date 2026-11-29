/-
Audit round 3, closing pass: block "Observable completeness / symbolic exchange /
Lipschitz impossibility / structural intersections".

* `thm:observable-completeness-v12` (b), finite termination under the `T_t/2` reserve
  rule: `reserve_test_implies_floor`, `v12_reserve_terminates`.
* `thm:observable-completeness-v12` (a)(iii), the wrapper as a procedure and the validity of
  the returned certificate: `InfoFloorRun`, `InfoFloorRun.challenger_is_frontier`,
  `InfoFloorRun.terminates`, `InfoFloorRun.certified_valid`,
  `InfoFloorRun.terminates_valid`, `info_floor_delta_correct`.
* `thm:lipschitz-impossibility` (a) as one probability statement:
  `lipschitz_propagation_whp`; (b) for `δ`-correct procedures on the spike family in the
  oracle-interaction model: `spikeOracle_diff`, `spike_coupling`, `spike_family_lower_bound`.
* `thm:ev9-ev12-symbolic` (b): the definition `UE` of `U_E(a, P)` (the three-case assembly
  implemented by `certify_commuting_cell_exchange`), `UE_sound`, `validEnv_dual`,
  `UE_dual_sound`, `additive_residual_pen`.
* `prop:structural-intersection-risk` (1), (2) for the commuting-DAG model, without the
  abstract exchange contract: `commuting_exchange_intersection`,
  `commuting_witness_intersection`.
-/
import Mathlib
import JointRootCert.NewST
import JointRootCert.NewV13e
import JointRootCert.NewGrow

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace JointRootCert.CloseST

set_option linter.unusedSectionVars false

open JointRootCert.NewST

/-! ## `thm:observable-completeness-v12` (b): termination under the reserve rule -/

section Reserve

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rational reserve floor `T_t = a_*² / (c_max (4 b_t² + a_*²))`, `a_* = 3ε/4`,
`b_t = max(1, β_t)` of `thm:observable-completeness-v12` (b). -/
noncomputable def reserveT (cmax ε β : ℝ) : ℝ :=
  (3 * ε / 4) ^ 2 / (cmax * (4 * (max 1 β) ^ 2 + (3 * ε / 4) ^ 2))

/-- The equivalent tolerance of the reserve rule: `ε'² = 2 a_*² / (4 + a_*²)`. -/
noncomputable def reserveEps (ε : ℝ) : ℝ :=
  Real.sqrt (2 * (3 * ε / 4) ^ 2 / (4 + (3 * ε / 4) ^ 2))

lemma reserveEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < reserveEps ε :=
  Real.sqrt_pos.mpr (by positivity)

/-- The reserve test `J ≥ T_t/2` implies the information-floor test of part (a) with
`ϑ = 1`, radius `b_t = max(1, β_t)` and tolerance `ε'`:
`(1/c_max) log(1 + ε'²/(4 b_t²)) ≤ T_t / 2`. -/
theorem reserve_test_implies_floor {cmax ε : ℝ} (hcmax : 0 < cmax) (hε : 0 < ε) (β : ℝ) :
    1 / cmax * Real.log (1 + reserveEps ε ^ 2 / (4 * (max 1 β) ^ 2)) ≤
      reserveT cmax ε β / 2 := by
  set a := 3 * ε / 4 with ha
  set b := max 1 β with hb
  have ha0 : 0 < a := by positivity
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb1
  have hE : reserveEps ε ^ 2 = 2 * a ^ 2 / (4 + a ^ 2) := by
    unfold reserveEps
    rw [Real.sq_sqrt (by positivity)]
  have hu0 : 0 ≤ reserveEps ε ^ 2 / (4 * b ^ 2) := by positivity
  have hlog : Real.log (1 + reserveEps ε ^ 2 / (4 * b ^ 2)) ≤
      reserveEps ε ^ 2 / (4 * b ^ 2) := by
    have := Real.log_le_sub_one_of_pos (x := 1 + reserveEps ε ^ 2 / (4 * b ^ 2)) (by linarith)
    linarith
  have hkey : reserveEps ε ^ 2 / (4 * b ^ 2) ≤ a ^ 2 / (4 * b ^ 2 + a ^ 2) / 2 := by
    rw [hE, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb2 : 0 ≤ b ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg a)) hb2]
  have hT : reserveT cmax ε β / 2 = 1 / cmax * (a ^ 2 / (4 * b ^ 2 + a ^ 2) / 2) := by
    unfold reserveT
    rw [← ha, ← hb]
    field_simp
  rw [hT]
  exact mul_le_mul_of_nonneg_left (hlog.trans hkey) (by positivity)

/-- **`thm:observable-completeness-v12` (b), finite termination under the reserve rule.**
Consider an infinite sequence of uncertified checkpoints of the finite-precision wrapper:
each checkpoint either expands a frontier node (precision matrix unchanged) or executes a
measurement that was accepted by the reserve rule `Jlo_t(x) ≥ T_t/2`, where `Jlo` is a
validated lower enclosure of the rate `J_t(x)`.  With finitely many expansions (finite
graph), bounded features, costs in `[c_min, ∞)`, `c_min > 0`, and `β_t² ≤ C_β log(t+2)`,
such a sequence cannot exist.  Reduction to `NewST.info_floor_terminates` with radius
`b_t = max(1, β_t)`, `ϑ = 1` and tolerance `ε' = reserveEps ε`
(`reserve_test_implies_floor`). -/
theorem v12_reserve_terminates [Nonempty n] {V : ℕ → Matrix n n ℝ} {lam : ℝ}
    (hV0 : Coercive (V 0) lam) (hlam : 0 < lam) (φ : ℕ → n → ℝ) (meas : ℕ → Prop)
    (hmeas : ∀ t, meas t → V (t + 1) = V t + vecMulVec (φ t) (φ t))
    (hfin : ∃ T0, ∀ t, T0 ≤ t → meas t)
    (hexp : ∀ t, ¬ meas t → V (t + 1) = V t) {L : ℝ} (hL : ∀ t, φ t ⬝ᵥ φ t ≤ L ^ 2)
    {cmin cmax ε Cβ : ℝ} (hcmin : 0 < cmin) (hcmax : 0 < cmax) (hε : 0 < ε)
    (hCβ : 0 < Cβ) (β : ℕ → ℝ)
    (hβ : ∀ t : ℕ, β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2))
    (cost : ℕ → ℝ) (hcost : ∀ t, cmin ≤ cost t) (Jlo : ℕ → ℝ)
    (hJlo : ∀ t, Jlo t ≤ (1 / cost t) * Real.log (1 + qinv (V t) (φ t)))
    (htest : ∀ t, meas t → reserveT cmax ε (β t) / 2 ≤ Jlo t) : False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine info_floor_terminates hV0 hlam φ meas hmeas hfin hexp hL hcmin hcmax one_pos
    (reserveEps_pos hε) (lt_max_of_lt_left hCβ : 0 < max Cβ (1 / Real.log 2))
    (fun t => max 1 (β t)) (fun t => lt_of_lt_of_le one_pos (le_max_left _ _)) (fun t => ?_)
    cost hcost (fun t ht => ?_)
  · have hlt : Real.log 2 ≤ Real.log ((t : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    have hl0 : 0 ≤ Real.log ((t : ℝ) + 2) := hlog2.le.trans hlt
    have h1 : (1 : ℝ) ≤ max Cβ (1 / Real.log 2) * Real.log ((t : ℝ) + 2) := by
      calc (1 : ℝ) = 1 / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ max Cβ (1 / Real.log 2) * Real.log ((t : ℝ) + 2) :=
          mul_le_mul (le_max_right _ _) hlt hlog2.le
            ((by positivity : (0 : ℝ) ≤ 1 / Real.log 2).trans (le_max_right _ _))
    have h2 : β t ^ 2 ≤ max Cβ (1 / Real.log 2) * Real.log ((t : ℝ) + 2) :=
      (hβ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl0)
    rcases le_total 1 (β t) with h | h
    · rw [max_eq_right h]
      exact h2
    · rw [max_eq_left h]
      simpa using h1
  · exact (reserve_test_implies_floor hcmax hε (β t)).trans ((htest t ht).trans (hJlo t))

end Reserve

/-! ## `thm:ev9-ev12-symbolic` (b): the symbolic exchange bound `U_E(a, P)` -/

section Exchange

variable {M Site K n : Type*} [Fintype K] [DecidableEq M] [DecidableEq Site] [Fintype n]

/-- A legal completion of the resource-constrained commuting-upgrade DAG: exactly `D`
moves, on distinct sites, within the budget. -/
def Legal (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ) (Z : Finset M) : Prop :=
  Z.card = D ∧ Set.InjOn site (Z : Set M) ∧ ∀ k, ∑ m ∈ Z, c m k ≤ Bcap k

/-- `U` is a validated capacity envelope for the case `(Q, I)`: it dominates the resource
use of every legal completion of the partial state `Q` whose new moves sit on sites of
`I`. -/
def ValidEnv (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ) (Q : Finset M)
    (I : Finset Site) (U : K → ℝ) : Prop :=
  ∀ Z, Legal site c Bcap D Z → Q ⊆ Z → (∀ m ∈ Z \ Q, site m ∈ I) →
    ∀ k, ∑ m ∈ Z, c m k ≤ U k

/-- The dual-certified envelope `U_ℓ^*(Q, I, q)` of `thm:ev9-ev12-symbolic` (b), from dual
multipliers `(λ^ℓ, τ^ℓ, ν^ℓ)`, one triple per resource coordinate `ℓ`. -/
def envU (c : M → K → ℝ) (Bcap : K → ℝ) (Q : Finset M) (I : Finset Site) (q : ℕ)
    (lam : K → Site → ℝ) (τ : K → ℝ) (ν : K → K → ℝ) : K → ℝ :=
  fun ℓ => min (Bcap ℓ) (∑ m ∈ Q, c m ℓ + ∑ i ∈ I, lam ℓ i + q * τ ℓ +
    ∑ k, ν ℓ k * (Bcap k - ∑ m ∈ Q, c m k))

/-- Dual feasibility `eq:ev12-dual`, for every resource coordinate. -/
def DualFeasible (site : M → Site) (c : M → K → ℝ) (I : Finset Site) (lam : K → Site → ℝ)
    (τ : K → ℝ) (ν : K → K → ℝ) : Prop :=
  ∀ ℓ, (∀ i ∈ I, 0 ≤ lam ℓ i) ∧ (∀ k, 0 ≤ ν ℓ k) ∧
    ∀ m, site m ∈ I → c m ℓ ≤ lam ℓ (site m) + τ ℓ + ∑ k, ν ℓ k * c m k

/-- The budget itself is a validated envelope (mode `v11_dom` of the code). -/
lemma validEnv_budget (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (Q : Finset M) (I : Finset Site) : ValidEnv site c Bcap D Q I Bcap :=
  fun _ hZ _ _ k => hZ.2.2 k

/-- **Dual certificates give validated envelopes** (`NewST.dual_capacity_envelope` in the
form used by `UE`). -/
theorem validEnv_dual (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (Q : Finset M) (I : Finset Site) (lam : K → Site → ℝ) (τ : K → ℝ) (ν : K → K → ℝ)
    (hd : DualFeasible site c I lam τ ν) :
    ValidEnv site c Bcap D Q I (envU c Bcap Q I (D - Q.card) lam τ ν) := by
  rintro Z ⟨hcard, hinj, hcap⟩ hQZ hI ℓ
  obtain ⟨hl, hν, hdual⟩ := hd ℓ
  have hR : (Z \ Q).card = D - Q.card := by
    have := Finset.card_sdiff_add_card_eq_card hQZ
    omega
  have e : ∀ k, ∑ m ∈ Q, c m k + ∑ m ∈ Z \ Q, c m k = ∑ m ∈ Z, c m k := fun k => by
    rw [add_comm]
    exact Finset.sum_sdiff hQZ
  have h := dual_capacity_envelope site c Bcap ℓ Q (Z \ Q) I (D - Q.card) hR
    (hinj.mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1))
    hI (fun k => by rw [e k]; exact hcap k) (lam ℓ) hl (τ ℓ) (ν ℓ) hν hdual
  rw [e ℓ] at h
  exact h

variable [Fintype M] [Fintype Site]

/-- Sites not used by the partial state `P`. -/
def unusedSites (site : M → Site) (P : Finset M) : Finset Site :=
  Finset.univ \ P.image site

open Classical in
/-- Eligible swaps `E_U(P) = {b ∈ P : U + c_a - c_b ≤ B}`. -/
noncomputable def eligible (c : M → K → ℝ) (Bcap : K → ℝ) (a : M) (P : Finset M)
    (U : K → ℝ) : Finset M :=
  P.filter fun b => ∀ k, U k + c a k - c b k ≤ Bcap k

open Classical in
/-- The feasible future wrong-variant moves of the cell `P` for the target `a`: moves `β`
on the site of `a`, different from `a`, whose base `Q_β = P ∪ {β}` is within budget and
can still be completed (`|P| < D`, `D - |Q_β| ≤ |I_β|`). -/
noncomputable def wrongVariants (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (a : M) (P : Finset M) : Finset M :=
  Finset.univ.filter fun β => site β = site a ∧ β ≠ a ∧
    (∀ k, ∑ m ∈ P, c m k + c β k ≤ Bcap k) ∧ P.card + 1 ≤ D ∧
    D - (P.card + 1) ≤ ((unusedSites site P).erase (site a)).card

open Classical in
/-- **The symbolic exchange bound `U_E(a, P)` of `thm:ev9-ev12-symbolic` (b)**, as
implemented by `certify_commuting_cell_exchange`.  Data: the support function `h` of the
parameter confidence set, residual penalties `pen`, validated capacity envelopes `Uw`
(wrong variant already in `P`), `Uabs` (absent-site case) and `Uβ β` (future wrong-variant
case `Q_β`), and a mixture `w` over the eligible swaps.

* `a ∈ P`: `-∞` (no excluded completion).
* `(s_a, β) ∈ P`, `β ≠ α` (wrong variant): `-∞` if `P` has no completion
  (`D - |P| >` number of unused sites); otherwise `h(g_b - g_a) + pen_b` if
  `Uw + c_a - c_b ≤ B`, and `+∞` if the swap test fails.
* site `s_a` absent from `P`: the maximum of
  (a) the absent-site value (if `D - |P| ≤ |unused \ {s_a}|`):
      `h(∑_{b ∈ E_U} w_b (g_b - g_a)) + ∑_{b ∈ E_U} w_b pen_b` over the eligible swaps
      `E_U = {b ∈ P : Uabs + c_a - c_b ≤ B}`, `+∞` if `E_U = ∅`;
  (b) for every feasible future wrong variant `β` (`wrongVariants`):
      `h(g_β - g_a) + pen_β` if `Uβ β + c_a - c_β ≤ B`, else `+∞`
  (and `-∞` if there is no case at all). -/
noncomputable def UE (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (g : M → n → ℝ) (h : (n → ℝ) → ℝ) (pen : M → ℝ) (a : M) (P : Finset M)
    (Uw Uabs : K → ℝ) (Uβ : M → K → ℝ) (w : M → ℝ) : EReal :=
  if a ∈ P then ⊥
  else if (P.filter fun b => site b = site a).Nonempty then
    (P.filter fun b => site b = site a).sup fun b =>
      if (unusedSites site P).card < D - P.card then ⊥
      else if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ((h (g b - g a) + pen b : ℝ) : EReal)
      else ⊤
  else
    max
      (if D - P.card ≤ ((unusedSites site P).erase (site a)).card then
        (if (eligible c Bcap a P Uabs).Nonempty then
          ((h (∑ b ∈ eligible c Bcap a P Uabs, w b • (g b - g a)) +
            ∑ b ∈ eligible c Bcap a P Uabs, w b * pen b : ℝ) : EReal)
        else ⊤)
      else ⊥)
      ((wrongVariants site c Bcap D a P).sup fun β =>
        if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then ((h (g β - g a) + pen β : ℝ) : EReal)
        else ⊤)

omit [Fintype K] [Fintype n] [Fintype M] in
/-- New moves of a legal completion sit on unused sites. -/
lemma site_mem_unused {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ}
    {Z P : Finset M} (hZ : Legal site c Bcap D Z) (hPZ : P ⊆ Z) {m : M} (hm : m ∈ Z \ P) :
    site m ∈ unusedSites site P := by
  obtain ⟨hmZ, hmP⟩ := Finset.mem_sdiff.mp hm
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun himg => ?_⟩
  obtain ⟨p, hp, hps⟩ := Finset.mem_image.mp himg
  exact hmP (hZ.2.1 (Finset.mem_coe.mpr (hPZ hp)) (Finset.mem_coe.mpr hmZ) hps ▸ hp)

omit [Fintype K] [Fintype n] [Fintype M] [Fintype Site] in
/-- A legal completion of `Q` on sites of `I` needs `D - |Q| ≤ |I|`. -/
lemma card_le_sites {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ}
    {Z Q : Finset M} {I : Finset Site} (hZ : Legal site c Bcap D Z) (hQZ : Q ⊆ Z)
    (hI : ∀ m ∈ Z \ Q, site m ∈ I) : D - Q.card ≤ I.card := by
  have hR : (Z \ Q).card = D - Q.card := by
    have := Finset.card_sdiff_add_card_eq_card hQZ
    have := hZ.1
    omega
  rw [← hR]
  refine Finset.card_le_card_of_injOn site hI (hZ.2.1.mono ?_)
  intro x hx
  exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1

omit [Fintype n] in
/-- A wrong-variant completion of an absent-site cell goes through a feasible future
wrong-variant base `Q_β`. -/
lemma mem_wrongVariants {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ}
    (hc : ∀ m k, 0 ≤ c m k) {a : M} {P Z : Finset M} (hZ : Legal site c Bcap D Z)
    (hPZ : P ⊆ Z) (hPs : ∀ b ∈ P, site b ≠ site a) {β : M} (hβZ : β ∈ Z)
    (hβs : site β = site a) (hβa : β ≠ a) :
    β ∈ wrongVariants site c Bcap D a P ∧ insert β P ⊆ Z ∧
      ∀ m ∈ Z \ insert β P, site m ∈ (unusedSites site P).erase (site a) := by
  classical
  have hβP : β ∉ P := fun hb => hPs β hb hβs
  have hsub : insert β P ⊆ Z := Finset.insert_subset hβZ hPZ
  have hsites : ∀ m ∈ Z \ insert β P, site m ∈ (unusedSites site P).erase (site a) := by
    intro m hm
    obtain ⟨hmZ, hmn⟩ := Finset.mem_sdiff.mp hm
    have hmβ : m ≠ β := fun e => hmn (e ▸ Finset.mem_insert_self _ _)
    have hmP : m ∉ P := fun e => hmn (Finset.mem_insert_of_mem e)
    refine Finset.mem_erase.mpr ⟨fun e => hmβ ?_, site_mem_unused hZ hPZ
      (Finset.mem_sdiff.mpr ⟨hmZ, hmP⟩)⟩
    exact hZ.2.1 (Finset.mem_coe.mpr hmZ) (Finset.mem_coe.mpr hβZ) (e.trans hβs.symm)
  have hcardle : (insert β P).card ≤ D := hZ.1 ▸ Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hβP] at hcardle
  refine ⟨?_, hsub, hsites⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβs, hβa, fun k => ?_, hcardle, ?_⟩
  · have h1 : ∑ m ∈ insert β P, c m k ≤ ∑ m ∈ Z, c m k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hc m k
    rw [Finset.sum_insert hβP] at h1
    linarith [hZ.2.2 k]
  · have := card_le_sites hZ hsub hsites
    rwa [Finset.card_insert_of_notMem hβP] at this

omit [Fintype M] [Fintype Site] in
/-- One certified swap: if the capacity test passes for the rival `b` of a legal excluded
completion `Z`, its regret is at most `h(g_b - g_a) + pen_b`. -/
lemma swap_bound {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ} {g : M → n → ℝ}
    {h : (n → ℝ) → ℝ} {pen : M → ℝ} {a : M} {θ : n → ℝ} (hh : ∀ v, v ⬝ᵥ θ ≤ h v)
    {ρ : Finset M → ℝ}
    (hρ : ∀ Z b, Legal site c Bcap D Z → b ∈ Z → a ∉ Z →
      ρ Z - ρ (insert a (Z.erase b)) ≤ pen b)
    {Vstar : ℝ}
    (hV : ∀ Y, a ∈ Y → Legal site c Bcap D Y → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    {Z : Finset M} (hZ : Legal site c Bcap D Z) (haZ : a ∉ Z) {b : M} (hb : b ∈ Z)
    (hsite : ∀ m ∈ Z, m ≠ b → site m ≠ site a) {U : K → ℝ}
    (hU : ∀ k, ∑ m ∈ Z, c m k ≤ U k) (hswap : ∀ k, U k + c a k - c b k ≤ Bcap k) :
    (∑ m ∈ Z, g m) ⬝ᵥ θ + ρ Z - Vstar ≤ h (g b - g a) + pen b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    capacity_swap_legal (n := n) site c Bcap D Z a b U hZ.1 hZ.2.1 hb haZ hsite hU hswap
  have h6 := hV _ h4 ⟨h1, h2, h3⟩
  rw [h5 g, add_dotProduct, sub_dotProduct] at h6
  have h7 := hh (g b - g a)
  rw [sub_dotProduct] at h7
  linarith [hρ Z b hZ hb haZ]

/-- **`thm:ev9-ev12-symbolic` (b), soundness of `U_E(a, P)`.**  Resources are nonnegative,
`θ` lies in the confidence set with support function `h` (`hh`), the payoff of a completion
is `f(Z) = (∑_{m ∈ Z} g_m)ᵀθ + ρ(Z)` where a single swap changes the residual by at most
the penalty (`hρ`; e.g. a Lipschitz residual, `additive_residual_pen`), `Vstar ≥ f(Y)` for
every legal `Y ∋ a`, the three envelopes are validated (`ValidEnv`; e.g. dual-certified,
`validEnv_dual`), and `w` is a mixture on the eligible swaps.  Then every legal excluded
completion `Z ⊇ P`, `a ∉ Z`, satisfies `f(Z) - Vstar ≤ U_E(a, P)`.  The three exhaustive
cases are handled with `NewST.capacity_swap_legal` and `NewST.capacity_swap_regret`. -/
theorem UE_sound (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ) (g : M → n → ℝ)
    (h : (n → ℝ) → ℝ) (pen : M → ℝ) (a : M) (P : Finset M) (Uw Uabs : K → ℝ)
    (Uβ : M → K → ℝ) (w : M → ℝ) (hc : ∀ m k, 0 ≤ c m k) (θ : n → ℝ)
    (hh : ∀ v, v ⬝ᵥ θ ≤ h v) (ρ : Finset M → ℝ)
    (hρ : ∀ Z b, Legal site c Bcap D Z → b ∈ Z → a ∉ Z →
      ρ Z - ρ (insert a (Z.erase b)) ≤ pen b)
    (Vstar : ℝ)
    (hV : ∀ Y, a ∈ Y → Legal site c Bcap D Y → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    (hUw : ValidEnv site c Bcap D P (unusedSites site P) Uw)
    (hUabs : ValidEnv site c Bcap D P ((unusedSites site P).erase (site a)) Uabs)
    (hUβ : ∀ β, site β = site a →
      ValidEnv site c Bcap D (insert β P) ((unusedSites site P).erase (site a)) (Uβ β))
    (hw : (eligible c Bcap a P Uabs).Nonempty →
      (∀ b ∈ eligible c Bcap a P Uabs, 0 ≤ w b) ∧ ∑ b ∈ eligible c Bcap a P Uabs, w b = 1)
    (Z : Finset M) (hZ : Legal site c Bcap D Z) (hPZ : P ⊆ Z) (haZ : a ∉ Z) :
    (((∑ m ∈ Z, g m) ⬝ᵥ θ + ρ Z - Vstar : ℝ) : EReal) ≤
      UE site c Bcap D g h pen a P Uw Uabs Uβ w := by
  classical
  have haP : a ∉ P := fun hp => haZ (hPZ hp)
  have hunused : ∀ m ∈ Z \ P, site m ∈ unusedSites site P := fun m hm =>
    site_mem_unused hZ hPZ hm
  unfold UE
  simp only [haP, ↓reduceIte]
  by_cases hne : (P.filter fun b => site b = site a).Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hbP, hbs⟩ := Finset.mem_filter.mp hb
    refine le_trans ?_ (Finset.le_sup (f := fun b =>
      if (unusedSites site P).card < D - P.card then (⊥ : EReal)
      else if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ((h (g b - g a) + pen b : ℝ) : EReal)
      else ⊤) hb)
    show _ ≤ (if (unusedSites site P).card < D - P.card then (⊥ : EReal)
      else if ∀ k, Uw k + c a k - c b k ≤ Bcap k then ((h (g b - g a) + pen b : ℝ) : EReal)
      else ⊤)
    have hnl := not_lt.mpr (card_le_sites hZ hPZ hunused)
    simp only [hnl, ↓reduceIte]
    split_ifs with hok
    · refine EReal.coe_le_coe_iff.mpr (swap_bound hh hρ hV hZ haZ (hPZ hbP) ?_
        (hUw Z hZ hPZ hunused) hok)
      intro m hm hmb hms
      exact hmb (hZ.2.1 (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr (hPZ hbP))
        (hms.trans hbs.symm))
    · exact le_top
  · simp only [hne, ↓reduceIte]
    have hPs : ∀ b ∈ P, site b ≠ site a := fun b hb hs =>
      hne ⟨b, Finset.mem_filter.mpr ⟨hb, hs⟩⟩
    by_cases hex : ∃ β ∈ Z, site β = site a
    · obtain ⟨β, hβZ, hβs⟩ := hex
      have hβa : β ≠ a := fun e => haZ (e ▸ hβZ)
      obtain ⟨hβW, hsub, hsites⟩ := mem_wrongVariants hc hZ hPZ hPs hβZ hβs hβa
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (Finset.le_sup (f := fun β =>
        if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then ((h (g β - g a) + pen β : ℝ) : EReal)
        else ⊤) hβW)
      show _ ≤ (if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then
        ((h (g β - g a) + pen β : ℝ) : EReal) else ⊤)
      split_ifs with hok
      · refine EReal.coe_le_coe_iff.mpr (swap_bound hh hρ hV hZ haZ hβZ ?_
          (hUβ β hβs Z hZ hsub hsites) hok)
        intro m hm hmb hms
        exact hmb (hZ.2.1 (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hβZ)
          (hms.trans hβs.symm))
      · exact le_top
    · have hnos : ∀ m ∈ Z, site m ≠ site a := fun m hm hs => hex ⟨m, hm, hs⟩
      have hsites : ∀ m ∈ Z \ P, site m ∈ (unusedSites site P).erase (site a) := fun m hm =>
        Finset.mem_erase.mpr ⟨hnos m (Finset.mem_sdiff.mp hm).1, hunused m hm⟩
      refine le_trans ?_ (le_max_left _ _)
      have hcs := card_le_sites hZ hPZ hsites
      simp only [hcs, ↓reduceIte]
      by_cases hE : (eligible c Bcap a P Uabs).Nonempty
      · simp only [hE, ↓reduceIte]
        obtain ⟨hw0, hw1⟩ := hw hE
        have hUZ := hUabs Z hZ hPZ hsites
        have h1 := capacity_swap_regret site c Bcap D Z a Uabs g θ ρ Vstar
          (fun Y haY hc1 hc2 hc3 => hV Y haY ⟨hc1, hc2, hc3⟩) hZ.1 hZ.2.1 haZ hUZ
          (eligible c Bcap a P Uabs)
          (fun b hb => ⟨hPZ (Finset.mem_filter.mp hb).1, fun m hm _ => hnos m hm,
            (Finset.mem_filter.mp hb).2⟩) w hw0 hw1
        have h2 : ∑ b ∈ eligible c Bcap a P Uabs,
            w b * ((g b - g a) ⬝ᵥ θ + ρ Z - ρ (insert a (Z.erase b))) ≤
            ∑ b ∈ eligible c Bcap a P Uabs, (w b * ((g b - g a) ⬝ᵥ θ) + w b * pen b) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have := mul_le_mul_of_nonneg_left
            (hρ Z b hZ (hPZ (Finset.mem_filter.mp hb).1) haZ) (hw0 b hb)
          nlinarith
        have h3 : ∑ b ∈ eligible c Bcap a P Uabs, w b * ((g b - g a) ⬝ᵥ θ) =
            (∑ b ∈ eligible c Bcap a P Uabs, w b • (g b - g a)) ⬝ᵥ θ := by
          rw [sum_dotProduct]
          exact Finset.sum_congr rfl fun b _ => by rw [smul_dotProduct, smul_eq_mul]
        rw [Finset.sum_add_distrib, h3] at h2
        exact EReal.coe_le_coe_iff.mpr (by
          linarith [hh (∑ b ∈ eligible c Bcap a P Uabs, w b • (g b - g a))])
      · simp only [hE, ↓reduceIte]
        exact le_top

/-- **`thm:ev9-ev12-symbolic` (b), `U_E(a, P)` with dual-certified envelopes.**  The
statement of `UE_sound` with the three envelopes computed from dual multipliers satisfying
`eq:ev12-dual` (`NewST.dual_capacity_envelope` through `validEnv_dual`): no envelope
hypothesis remains. -/
theorem UE_dual_sound (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ)
    (g : M → n → ℝ) (h : (n → ℝ) → ℝ) (pen : M → ℝ) (a : M) (P : Finset M) (w : M → ℝ)
    (hc : ∀ m k, 0 ≤ c m k) (θ : n → ℝ) (hh : ∀ v, v ⬝ᵥ θ ≤ h v) (ρ : Finset M → ℝ)
    (hρ : ∀ Z b, Legal site c Bcap D Z → b ∈ Z → a ∉ Z →
      ρ Z - ρ (insert a (Z.erase b)) ≤ pen b)
    (Vstar : ℝ)
    (hV : ∀ Y, a ∈ Y → Legal site c Bcap D Y → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    (lamw lama : K → Site → ℝ) (τw τa : K → ℝ) (νw νa : K → K → ℝ)
    (lamβ : M → K → Site → ℝ) (τβ : M → K → ℝ) (νβ : M → K → K → ℝ)
    (hdw : DualFeasible site c (unusedSites site P) lamw τw νw)
    (hda : DualFeasible site c ((unusedSites site P).erase (site a)) lama τa νa)
    (hdβ : ∀ β, site β = site a →
      DualFeasible site c ((unusedSites site P).erase (site a)) (lamβ β) (τβ β) (νβ β))
    (hw : (eligible c Bcap a P (envU c Bcap P ((unusedSites site P).erase (site a))
        (D - P.card) lama τa νa)).Nonempty →
      (∀ b ∈ eligible c Bcap a P (envU c Bcap P ((unusedSites site P).erase (site a))
        (D - P.card) lama τa νa), 0 ≤ w b) ∧
      ∑ b ∈ eligible c Bcap a P (envU c Bcap P ((unusedSites site P).erase (site a))
        (D - P.card) lama τa νa), w b = 1)
    (Z : Finset M) (hZ : Legal site c Bcap D Z) (hPZ : P ⊆ Z) (haZ : a ∉ Z) :
    (((∑ m ∈ Z, g m) ⬝ᵥ θ + ρ Z - Vstar : ℝ) : EReal) ≤
      UE site c Bcap D g h pen a P
        (envU c Bcap P (unusedSites site P) (D - P.card) lamw τw νw)
        (envU c Bcap P ((unusedSites site P).erase (site a)) (D - P.card) lama τa νa)
        (fun β => envU c Bcap (insert β P) ((unusedSites site P).erase (site a))
          (D - (insert β P).card) (lamβ β) (τβ β) (νβ β)) w :=
  UE_sound site c Bcap D g h pen a P _ _ _ w hc θ hh ρ hρ Vstar hV
    (validEnv_dual site c Bcap D P _ lamw τw νw hdw)
    (validEnv_dual site c Bcap D P _ lama τa νa hda)
    (fun β hβ => validEnv_dual site c Bcap D (insert β P) _ (lamβ β) (τβ β) (νβ β) (hdβ β hβ))
    hw Z hZ hPZ haZ

omit [Fintype K] [Fintype n] [Fintype M] [Fintype Site] in
/-- The residual model of the code (`ResourceConstrainedCommutingDAG`): an additive
residual `ρ(Z) = ∑_{m ∈ Z} r_m` with `|r_m| ≤ L w_{site m} / 2` satisfies the penalty
hypothesis `hρ` of `UE_sound` with `pen_b = L (w_{s_a} + w_{site b})` when `L, w ≥ 0`
(for a wrong variant `b` on the site of `a` already `pen_b = L w_{s_a}` works, which is the
value the code uses in that case). -/
lemma additive_residual_pen (site : M → Site) (r : M → ℝ) (wt : Site → ℝ) {L : ℝ}
    (hr : ∀ m, |r m| ≤ L * wt (site m) / 2) (a : M) (Z : Finset M) (b : M) (hb : b ∈ Z)
    (ha : a ∉ Z) :
    ∑ m ∈ Z, r m - ∑ m ∈ insert a (Z.erase b), r m ≤ L * (wt (site a) + wt (site b)) / 2 ∧
      (site b = site a →
        ∑ m ∈ Z, r m - ∑ m ∈ insert a (Z.erase b), r m ≤ L * wt (site a)) := by
  have ha' : a ∉ Z.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  have e : ∑ m ∈ Z, r m - ∑ m ∈ insert a (Z.erase b), r m = r b - r a := by
    rw [Finset.sum_insert ha', Finset.sum_erase_eq_sub hb]
    ring
  have h1 := (abs_le.mp (hr b)).2
  have h2 := (abs_le.mp (hr a)).1
  rw [e]
  refine ⟨by linarith, fun hs => ?_⟩
  rw [hs] at h1
  linarith

end Exchange


/-! ## `prop:structural-intersection-risk` (1), (2) on the commuting-DAG model -/

section StructInter

variable {M Site K n : Type*} [Fintype K] [DecidableEq M] [DecidableEq Site] [Fintype n]
  [Fintype M] [Fintype Site]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}

open Classical in
/-- `L(a)`: the legal completions containing the root move `a`. -/
noncomputable def retained (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ) (D : ℕ) (a : M) :
    Finset (Finset M) :=
  Finset.univ.filter fun Y => a ∈ Y ∧ Legal site c Bcap D Y

lemma mem_retained {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ} {a : M}
    {Y : Finset M} : Y ∈ retained site c Bcap D a ↔ a ∈ Y ∧ Legal site c Bcap D Y := by
  unfold retained
  simp

/-- The additive feature `φ(Z) = ∑_{m ∈ Z} g_m` of a move set. -/
def feat (g : M → n → ℝ) (Z : Finset M) : n → ℝ := ∑ m ∈ Z, g m

open Classical in
/-- Moves on sites not used by `P`. -/
noncomputable def unusedMoves (site : M → Site) (P : Finset M) : Finset M :=
  Finset.univ.filter fun m => site m ∈ unusedSites site P

/-- The swap `Z ↦ (Z \ {b}) ∪ {a}` lands in `L(a)` at contrast `g_b - g_a`
(`NewST.capacity_swap_legal`). -/
lemma swap_retained {site : M → Site} {c : M → K → ℝ} {Bcap : K → ℝ} {D : ℕ}
    (g : M → n → ℝ) {a : M} {Z : Finset M} (hZ : Legal site c Bcap D Z) (haZ : a ∉ Z) {b : M}
    (hb : b ∈ Z) (hsite : ∀ m ∈ Z, m ≠ b → site m ≠ site a) {U : K → ℝ}
    (hU : ∀ k, ∑ m ∈ Z, c m k ≤ U k) (hswap : ∀ k, U k + c a k - c b k ≤ Bcap k) :
    insert a (Z.erase b) ∈ retained site c Bcap D a ∧
      feat g Z - feat g (insert a (Z.erase b)) = g b - g a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    capacity_swap_legal (n := n) site c Bcap D Z a b U hZ.1 hZ.2.1 hb haZ hsite hU hswap
  refine ⟨mem_retained.mpr ⟨h4, h1, h2, h3⟩, ?_⟩
  unfold feat
  rw [h5 g]
  abel

open Classical in
/-- **`prop:structural-intersection-risk` (1) for the commuting-DAG model.**  `P` is an
absent-site cell for the root move `a` (no move of `P` on the site of `a`), `θ` has the
posterior law under `ν`, and payoffs are `φ(Z)ᵀθ` with additive features.  The exchange set
is the set of eligible swaps `E_U(P)` for a validated absent-site envelope `Uabs`; the
exchange maps are the swaps `z ↦ (z \ {e_j}) ∪ {a}` with contrast rows `g_{e_j} - g_a`;
and `p_wrong` is the union bound over the feasible future wrong variants `β`
(`wrongVariants`), each charged `P((g_β - g_a)ᵀθ > ε)` if its swap test passes for the
validated envelope `Uβ β` and the total mass (`1`) otherwise.  For every subset `S` of the
exchange rows the failure probability of the cell is at most
`p_wrong + min{q_QP(G_S, ε), P(G_S θ > ε 1)}`.  The contract `hmem`, `hcon`, `hpw` of
`NewV13e.exchange_intersection_bound` is derived from `NewST.capacity_swap_legal`. -/
theorem commuting_exchange_intersection (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ)
    (D : ℕ) (g : M → n → ℝ) (hc : ∀ m k, 0 ≤ c m k) (θ : Ω → n → ℝ) (a : M) (P : Finset M)
    (hPs : ∀ b ∈ P, site b ≠ site a) (hLa : (retained site c Bcap D a).Nonempty)
    (Uabs : K → ℝ)
    (hUabs : ValidEnv site c Bcap D P ((unusedSites site P).erase (site a)) Uabs)
    (Uβ : M → K → ℝ)
    (hUβ : ∀ β, site β = site a →
      ValidEnv site c Bcap D (insert β P) ((unusedSites site P).erase (site a)) (Uβ β))
    {ε : ℝ} (hε : 0 ≤ ε) (S : Finset {b // b ∈ eligible c Bcap a P Uabs}) :
    ν {ω | ∃ Z, Legal site c Bcap D Z ∧ P ⊆ Z ∧
        ε < feat g Z ⬝ᵥ θ ω -
          (retained site c Bcap D a).sup' hLa (fun Y => feat g Y ⬝ᵥ θ ω)} ≤
      ∑ β ∈ wrongVariants site c Bcap D a P,
          (if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then ν {ω | ε < (g β - g a) ⬝ᵥ θ ω}
            else ν Set.univ) +
        min (NewV13e.qQP ν S (fun j ω => (g j.1 - g a) ⬝ᵥ θ ω) ε)
          (ν {ω | ∀ j ∈ S, ε < (g j.1 - g a) ⬝ᵥ θ ω}) := by
  set La := retained site c Bcap D a with hLadef
  set Lmain : Set (Finset M) :=
    {Z | Legal site c Bcap D Z ∧ P ⊆ Z ∧ ∀ m ∈ Z, site m = site a → m = a} with hLmain
  set Lw : Set (Finset M) :=
    {Z | Legal site c Bcap D Z ∧ P ⊆ Z ∧ ∃ β ∈ Z, site β = site a ∧ β ≠ a} with hLw
  have hnotLa : ∀ Z, Legal site c Bcap D Z → Z ∉ La → a ∉ Z := fun Z hZ hn haZ =>
    hn (mem_retained.mpr ⟨haZ, hZ⟩)
  -- the exchange contract on the absent-site completions
  have hswapmain : ∀ (j : {b // b ∈ eligible c Bcap a P Uabs}), ∀ Z ∈ Lmain, Z ∉ La →
      insert a (Z.erase j.1) ∈ La ∧
        feat g Z - feat g (insert a (Z.erase j.1)) = g j.1 - g a := by
    rintro ⟨b, hb⟩ Z ⟨hZ, hPZ, hno⟩ hZLa
    have haZ := hnotLa Z hZ hZLa
    have hnos : ∀ m ∈ Z, site m ≠ site a := fun m hm hs => haZ (hno m hm hs ▸ hm)
    obtain ⟨hbP, hbok⟩ := Finset.mem_filter.mp hb
    refine swap_retained g hZ haZ (hPZ hbP) (fun m hm _ => hnos m hm) (hUabs Z hZ hPZ ?_) hbok
    intro m hm
    exact Finset.mem_erase.mpr ⟨hnos m (Finset.mem_sdiff.mp hm).1, site_mem_unused hZ hPZ hm⟩
  -- the wrong-variant union bound
  have hpw : ν {ω | ∃ z ∈ Lw, ε < feat g z ⬝ᵥ θ ω - La.sup' hLa (fun y => feat g y ⬝ᵥ θ ω)} ≤
      ∑ β ∈ wrongVariants site c Bcap D a P,
        (if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then ν {ω | ε < (g β - g a) ⬝ᵥ θ ω}
          else ν Set.univ) := by
    have hsub : {ω | ∃ z ∈ Lw, ε < feat g z ⬝ᵥ θ ω - La.sup' hLa (fun y => feat g y ⬝ᵥ θ ω)} ⊆
        ⋃ β ∈ wrongVariants site c Bcap D a P,
          (if ∀ k, Uβ β k + c a k - c β k ≤ Bcap k then {ω | ε < (g β - g a) ⬝ᵥ θ ω}
            else Set.univ) := by
      rintro ω ⟨Z, ⟨hZ, hPZ, β, hβZ, hβs, hβa⟩, hgap⟩
      obtain ⟨hβW, hsub, hsites⟩ := mem_wrongVariants hc hZ hPZ hPs hβZ hβs hβa
      have haZ : a ∉ Z := fun haZ =>
        hβa (hZ.2.1 (Finset.mem_coe.mpr hβZ) (Finset.mem_coe.mpr haZ) hβs)
      refine Set.mem_iUnion₂.mpr ⟨β, hβW, ?_⟩
      split_ifs with hok
      · obtain ⟨hmem, hcon⟩ := swap_retained g hZ haZ hβZ
          (fun m hm hmb hms => hmb (hZ.2.1 (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hβZ)
            (hms.trans hβs.symm))) (hUβ β hβs Z hZ hsub hsites) hok
        have hy := Finset.le_sup' (fun y => feat g y ⬝ᵥ θ ω) hmem
        have hΔ : (g β - g a) ⬝ᵥ θ ω =
            feat g Z ⬝ᵥ θ ω - feat g (insert a (Z.erase β)) ⬝ᵥ θ ω := by
          rw [← hcon, sub_dotProduct]
        show ε < (g β - g a) ⬝ᵥ θ ω
        rw [hΔ]
        linarith
      · exact Set.mem_univ _
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine Finset.sum_le_sum fun β _ => ?_
    split_ifs <;> exact le_rfl
  have main := NewV13e.exchange_intersection_bound (ν := ν) θ (feat g) La hLa Lmain Lw
    (fun j => g j.1 - g a) (fun j Z => insert a (Z.erase j.1))
    (fun j z hz hzn => (hswapmain j z hz hzn).1) (fun j z hz hzn => (hswapmain j z hz hzn).2)
    hε hpw S
  refine (measure_mono ?_).trans main
  rintro ω ⟨Z, hZ, hPZ, hgap⟩
  refine ⟨Z, ?_, hgap⟩
  by_cases hex : ∃ β ∈ Z, site β = site a ∧ β ≠ a
  · exact Or.inr ⟨hZ, hPZ, hex⟩
  · refine Or.inl ⟨hZ, hPZ, fun m hm hs => ?_⟩
    by_contra hma
    exact hex ⟨m, hm, hs, hma⟩

/-- A uniform per-move bound gives the completion-bonus bound `s̄ = q ū`. -/
lemma sbar_uniform (site : M → Site) (P : Finset M) (D : ℕ) (u : M → ℝ) (ubar : ℝ)
    (hu : ∀ m, site m ∈ unusedSites site P → u m ≤ ubar) (R : Finset M)
    (hR : R.card = D - P.card) (hRs : ∀ m ∈ R, site m ∈ unusedSites site P) :
    ∑ m ∈ R, u m ≤ ((D - P.card : ℕ) : ℝ) * ubar := by
  have := Finset.sum_le_sum fun m (hm : m ∈ R) => hu m (hRs m hm)
  rw [Finset.sum_const, hR, nsmul_eq_mul] at this
  exact this

/-- **`prop:structural-intersection-risk` (2) for the commuting-DAG model.**  `c_P` is the
accumulated prefix feature `∑_{m ∈ P} g_m`; `u m` is a deterministic bound on the bonus
`g_mᵀθ` of a single move on an unvisited site, `s̄` dominates the sum of `u` over every set
of `q = D - |P|` moves on distinct unvisited sites (e.g. `q ū`, `sbar_uniform`), and the
slack failure probability is the per-move union bound
`α_sl = ∑_{m unvisited} P(g_mᵀθ > u_m)`.  For materialised retained witnesses `W ⊆ L(a)`
the cell risk is at most `α_sl + min{q_QP(G_W, ε - s̄), P(G_W θ > (ε - s̄) 1)}`.  The
hypotheses `hB`, `hα` of `NewV13e.witness_intersection_bound` are constructed here. -/
theorem commuting_witness_intersection (site : M → Site) (c : M → K → ℝ) (Bcap : K → ℝ)
    (D : ℕ) (g : M → n → ℝ) (θ : Ω → n → ℝ) (a : M) (P : Finset M)
    (hLa : (retained site c Bcap D a).Nonempty) (u : M → ℝ) (sbar : ℝ)
    (hsbar : ∀ R : Finset M, R.card = D - P.card → Set.InjOn site (R : Set M) →
      (∀ m ∈ R, site m ∈ unusedSites site P) → ∑ m ∈ R, u m ≤ sbar)
    (W : Finset (Finset M)) (hW : W ⊆ retained site c Bcap D a) (ε : ℝ) :
    ν {ω | ∃ Z, Legal site c Bcap D Z ∧ P ⊆ Z ∧
        ε < feat g Z ⬝ᵥ θ ω -
          (retained site c Bcap D a).sup' hLa (fun Y => feat g Y ⬝ᵥ θ ω)} ≤
      ∑ m ∈ unusedMoves site P, ν {ω | u m < g m ⬝ᵥ θ ω} +
        min (NewV13e.qQP ν W (fun Y ω => (feat g P - feat g Y) ⬝ᵥ θ ω) (ε - sbar))
          (ν {ω | ∀ Y ∈ W, ε - sbar < (feat g P - feat g Y) ⬝ᵥ θ ω}) := by
  classical
  set B : Set Ω := {ω | ∀ m ∈ unusedMoves site P, g m ⬝ᵥ θ ω ≤ u m} with hBdef
  have hα : ν Bᶜ ≤ ∑ m ∈ unusedMoves site P, ν {ω | u m < g m ⬝ᵥ θ ω} := by
    refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
    intro ω hω
    have hω' : ¬ ∀ m ∈ unusedMoves site P, g m ⬝ᵥ θ ω ≤ u m := hω
    push Not at hω'
    obtain ⟨m, hm, hlt⟩ := hω'
    exact Set.mem_iUnion₂.mpr ⟨m, hm, hlt⟩
  have hB : ∀ ω ∈ B, ∀ z ∈ {Z | Legal site c Bcap D Z ∧ P ⊆ Z},
      feat g z ⬝ᵥ θ ω ≤ feat g P ⬝ᵥ θ ω + sbar := by
    rintro ω hω Z ⟨hZ, hPZ⟩
    have hsplit : feat g Z = feat g P + ∑ m ∈ Z \ P, g m := by
      unfold feat
      rw [add_comm]
      exact (Finset.sum_sdiff hPZ).symm
    have hR : (Z \ P).card = D - P.card := by
      have := Finset.card_sdiff_add_card_eq_card hPZ
      have := hZ.1
      omega
    have hRs : ∀ m ∈ Z \ P, site m ∈ unusedSites site P := fun m hm =>
      site_mem_unused hZ hPZ hm
    have h1 : (∑ m ∈ Z \ P, g m) ⬝ᵥ θ ω ≤ ∑ m ∈ Z \ P, u m := by
      rw [sum_dotProduct]
      exact Finset.sum_le_sum fun m hm =>
        hω m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRs m hm⟩)
    have h2 := hsbar (Z \ P) hR (hZ.2.1.mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1)) hRs
    rw [hsplit, add_dotProduct]
    linarith
  have main := NewV13e.witness_intersection_bound (ν := ν) θ (feat g)
    (retained site c Bcap D a) hLa {Z | Legal site c Bcap D Z ∧ P ⊆ Z} (feat g P) sbar B hB hα
    W hW ε
  refine (measure_mono ?_).trans main
  rintro ω ⟨Z, hZ, hPZ, hgap⟩
  exact ⟨Z, ⟨hZ, hPZ⟩, hgap⟩

end StructInter

/-! ## `thm:lipschitz-impossibility` -/

section LipschitzA

/-- **`thm:lipschitz-impossibility` (a) as one probability statement, `eq:lipschitz-prop`.**
`μ^*(z) = φ(z)ᵀθ + b(z)` with `b` `L`-Lipschitz.  `Obs t ω` are the observed terminals at
time `t`, `ord ω y` the discovery index of `y`, and the anytime-valid interval of the
`k`-th discovered terminal fails with probability at most `δ_k = (δ/2)/((k+1)(k+2))`
(discovery-order spending, `k ≥ 0` here); the safe parameter sets `E t ω` fail with
probability at most `δ/2`.  `Hs t ω v y` dominates
`sup_{θ' ∈ E, φ' ∈ Φ̂(v)} (φ' - φ(y))ᵀθ'`.  Then with probability at least `1 - δ`,
simultaneously for all times and all nodes `v` (centre `c_v`, metric radius `r_d(v)`),
`sup_{z ∈ Z^*(v)} μ^*(z) ≤ min_{y ∈ O_t} (u(y) + Hs(v, y) + L (d(c_v, y) + r_d(v)))`.
Assembles `NewST.lipschitz_propagation` and `NewST.lipschitz_error_budget`. -/
theorem lipschitz_propagation_whp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Zt n Vn : Type*} [PseudoMetricSpace Zt] [Fintype n] (φ : Zt → n → ℝ) (θ : n → ℝ)
    (b : Zt → ℝ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hLip : ∀ z y, |b z - b y| ≤ L * dist z y)
    (Obs : ℕ → Ω → Finset Zt) (ord : Ω → Zt → ℕ) (u : ℕ → Ω → Zt → ℝ)
    (E : ℕ → Ω → Set (n → ℝ))
    (hCI : ∀ k : ℕ, P {ω | ∃ t, ∃ y ∈ Obs t ω, ord ω y = k ∧ u t ω y < φ y ⬝ᵥ θ + b y} ≤
      ENNReal.ofReal (δ / 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))))
    (hPar : P {ω | ∃ t, θ ∉ E t ω} ≤ ENNReal.ofReal (δ / 2))
    (Zv : Vn → Set Zt) (cv : Vn → Zt) (rd : Vn → ℝ)
    (hrd : ∀ v, ∀ z ∈ Zv v, dist z (cv v) ≤ rd v)
    (Φhat : Vn → Set (n → ℝ)) (hΦ : ∀ v, ∀ z ∈ Zv v, φ z ∈ Φhat v)
    (Hs : ℕ → Ω → Vn → Zt → ℝ)
    (hH : ∀ t ω v, ∀ y ∈ Obs t ω, ∀ θ' ∈ E t ω, ∀ φ' ∈ Φhat v,
      (φ' - φ y) ⬝ᵥ θ' ≤ Hs t ω v y) :
    P {ω | ¬ ∀ (t : ℕ) (v : Vn) (hne : (Obs t ω).Nonempty), ∀ z ∈ Zv v,
        φ z ⬝ᵥ θ + b z ≤
          (Obs t ω).inf' hne (fun y => u t ω y + Hs t ω v y + L * (dist (cv v) y + rd v))} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans (lipschitz_error_budget P hδ
    (fun k => {ω | ∃ t, ∃ y ∈ Obs t ω, ord ω y = k ∧ u t ω y < φ y ⬝ᵥ θ + b y})
    {ω | ∃ t, θ ∉ E t ω} hCI hPar)
  intro ω hω
  by_contra hnot
  apply hω
  intro t v hne z hz
  have hθ : θ ∈ E t ω := by
    by_contra hθ
    exact hnot (Or.inr ⟨t, hθ⟩)
  refine lipschitz_propagation φ θ b hL (Zv v) (Obs t ω) hne (fun z _ y _ => hLip z y)
    (u t ω) (fun y hy => ?_) (cv v) (rd v) (hrd v) (Hs t ω v)
    (fun y hy z hz => hH t ω v y hy θ hθ (φ z) (hΦ v z hz)) z hz
  by_contra hlt
  exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨ord ω y, t, y, hy, rfl, not_le.mp hlt⟩))

end LipschitzA

section Spike

open JointRootCert.NewGrow

/-- Queries of a certification procedure: expand a node, measure a terminal, or stop and
return a root action. -/
inductive LQ (Node Tm Ans : Type*) : Type _
  | expand (v : Node)
  | measure (z : Tm)
  | stop (a : Ans)

/-- Stop queries. -/
def LQ.isStop {Node Tm Ans : Type*} : LQ Node Tm Ans → Prop
  | LQ.stop _ => True
  | _ => False

variable {N : ℕ} {Node Z0 Ans R : Type*}

/-- Payoffs `μ^*(z) = lin(z) + b(z)` of an instance with residual `b` on the `N` candidate
outside leaves (terminals are `Z0 ⊕ Fin N`; `lin` is the linear part `φ(z)ᵀθ^*`). -/
def spikeMu (lin : Z0 ⊕ Fin N → ℝ) (b : Fin N → ℝ) : Z0 ⊕ Fin N → ℝ
  | Sum.inl z => lin (Sum.inl z)
  | Sum.inr i => lin (Sum.inr i) + b i

/-- The single-spike residual: `s j` on leaf `j`, zero elsewhere. -/
def spikeRes (s : Fin N → ℝ) (j : Fin N) : Fin N → ℝ := fun i => if i = j then s j else 0

/-- A candidate leaf can be measured only after it has been discovered (its parent
expanded). -/
def sLegal (parent : Fin N → Node) (past : List (LQ Node (Z0 ⊕ Fin N) Ans)) :
    Z0 ⊕ Fin N → Prop
  | Sum.inr j => LQ.expand (parent j) ∈ past
  | Sum.inl _ => True

open Classical in
/-- The oracle of the instance with payoffs `μ`.  `base` is the instance-independent part
(replies to expansions, to stops and to illegal measurements: no reply carries a residual
bound for an undiscovered leaf); `meas past z m` is the (noisy) reply to a legal
measurement of a terminal with mean `m`. -/
noncomputable def spikeOracle (parent : Fin N → Node)
    (base : List (LQ Node (Z0 ⊕ Fin N) Ans) → LQ Node (Z0 ⊕ Fin N) Ans → R)
    (meas : List (LQ Node (Z0 ⊕ Fin N) Ans) → Z0 ⊕ Fin N → ℝ → R) (μ : Z0 ⊕ Fin N → ℝ) :
    List (LQ Node (Z0 ⊕ Fin N) Ans) → LQ Node (Z0 ⊕ Fin N) Ans → R :=
  fun past q =>
    match q with
    | LQ.measure z => if sLegal parent past z then meas past z (μ z) else base past q
    | _ => base past q

/-- The spike instance `j` and the zero-residual base instance can reply differently only
after leaf `j` has been discovered: `K_{ω_j} = 0` with structural boundary `{j}`. -/
lemma spikeOracle_diff (parent : Fin N → Node)
    (base : List (LQ Node (Z0 ⊕ Fin N) Ans) → LQ Node (Z0 ⊕ Fin N) Ans → R)
    (meas : List (LQ Node (Z0 ⊕ Fin N) Ans) → Z0 ⊕ Fin N → ℝ → R) (lin : Z0 ⊕ Fin N → ℝ)
    (s : Fin N → ℝ) (j : Fin N) (past : List (LQ Node (Z0 ⊕ Fin N) Ans))
    (q : LQ Node (Z0 ⊕ Fin N) Ans)
    (h : spikeOracle parent base meas (spikeMu lin (spikeRes s j)) past q ≠
      spikeOracle parent base meas (spikeMu lin 0) past q) :
    ∃ b ∈ past, b = LQ.expand (parent j) := by
  classical
  rcases q with v | z | a
  · exact absurd rfl h
  · by_cases hl : sLegal parent past z
    · rcases z with z | i
      · exact absurd rfl h
      · by_cases hij : i = j
        · subst hij
          exact ⟨_, hl, rfl⟩
        · refine absurd ?_ h
          have e : spikeMu lin (spikeRes s j) (Sum.inr i : Z0 ⊕ Fin N) =
              spikeMu lin 0 (Sum.inr i) := by
            simp [spikeMu, spikeRes, hij]
          simp only [spikeOracle, e]
    · exact absurd (by simp only [spikeOracle, hl, ↓reduceIte]) h
  · exact absurd rfl h

/-- **Exact coupling for the spike family.**  For any algorithm, if leaf `j` is not
discovered before stopping on the base instance, the spike instance `j` and the base
instance produce the same issued queries (in particular the same output).  This is the
coupling hypothesis `hcoup` of `NewST.spike_discovery_lower_bound`, derived from
`NewGrow.issued_transfer` and `NewGrow.hit_transfer`. -/
theorem spike_coupling (parent : Fin N → Node)
    (base : List (LQ Node (Z0 ⊕ Fin N) Ans) → LQ Node (Z0 ⊕ Fin N) Ans → R)
    (meas : List (LQ Node (Z0 ⊕ Fin N) Ans) → Z0 ⊕ Fin N → ℝ → R) (lin : Z0 ⊕ Fin N → ℝ)
    (s : Fin N → ℝ) (j : Fin N) (alg : List R → LQ Node (Z0 ⊕ Fin N) Ans)
    (hno : ¬ Issued LQ.isStop (spikeOracle parent base meas (spikeMu lin 0)) alg
      (LQ.expand (parent j))) (q : LQ Node (Z0 ⊕ Fin N) Ans) :
    Issued LQ.isStop (spikeOracle parent base meas (spikeMu lin (spikeRes s j))) alg q ↔
      Issued LQ.isStop (spikeOracle parent base meas (spikeMu lin 0)) alg q := by
  have hdiff : ∀ past q,
      spikeOracle parent base meas (spikeMu lin (spikeRes s j)) past q ≠
        spikeOracle parent base meas (spikeMu lin 0) past q →
      LQ.isStop q ∨ ∃ b ∈ past, b = LQ.expand (parent j) := fun past q hne =>
    Or.inr (spikeOracle_diff parent base meas lin s j past q hne)
  have hdiff' : ∀ past q,
      spikeOracle parent base meas (spikeMu lin 0) past q ≠
        spikeOracle parent base meas (spikeMu lin (spikeRes s j)) past q →
      LQ.isStop q ∨ ∃ b ∈ past, b = LQ.expand (parent j) := fun past q hne =>
    hdiff past q (Ne.symm hne)
  constructor
  · exact issued_transfer _ _ alg LQ.isStop (fun b => b = LQ.expand (parent j)) hdiff
      (fun b hb => by subst hb; exact hno)
  · refine issued_transfer _ _ alg LQ.isStop (fun b => b = LQ.expand (parent j)) hdiff'
      (fun b hb hI => hno ?_)
    obtain ⟨b', hb', hI'⟩ := hit_transfer _ _ alg LQ.isStop
      (fun b => b = LQ.expand (parent j)) hdiff ⟨b, hb, hI⟩
    subst hb'
    exact hI'

/-- `a` is an `ε`-optimal root action for the payoffs `μ` (`S a` is the terminal set of
`a`): every terminal is beaten up to `ε` by a terminal of `a`.  For finite terminal sets
this is `V^* - V(a) ≤ ε`. -/
def EpsOpt {Tm : Type*} (S : Ans → Set Tm) (μ : Tm → ℝ) (ε : ℝ) (a : Ans) : Prop :=
  ∀ z, ∃ y ∈ S a, μ z ≤ μ y + ε

open Classical in
/-- The action returned by the run (if it stops). -/
noncomputable def outAns {Q : Type*} (O : List (LQ Node Q Ans) → LQ Node Q Ans → R)
    (alg : List R → LQ Node Q Ans) : Option Ans :=
  if h : ∃ a, Issued LQ.isStop O alg (LQ.stop a) then some (Classical.choose h) else none

lemma outAns_eq_some_iff {Q : Type*} (O : List (LQ Node Q Ans) → LQ Node Q Ans → R)
    (alg : List R → LQ Node Q Ans) (a : Ans) :
    outAns O alg = some a ↔ Issued LQ.isStop O alg (LQ.stop a) := by
  classical
  unfold outAns
  constructor
  · intro h
    split at h
    · rename_i hex
      have := Classical.choose_spec hex
      rwa [Option.some.inj h] at this
    · exact absurd h (by simp)
  · intro ha
    have hex : ∃ a, Issued LQ.isStop O alg (LQ.stop a) := ⟨a, ha⟩
    simp only [hex, ↓reduceDIte]
    have := issued_unique LQ.isStop O alg (Classical.choose_spec hex) ha trivial trivial
    injection this with h
    rw [h]

lemma outAns_congr {Q : Type*} (O O' : List (LQ Node Q Ans) → LQ Node Q Ans → R)
    (alg : List R → LQ Node Q Ans)
    (h : ∀ a, Issued LQ.isStop O alg (LQ.stop a) ↔ Issued LQ.isStop O' alg (LQ.stop a)) :
    outAns O alg = outAns O' alg := by
  classical
  rcases hO : outAns O' alg with _ | a
  · rcases hO2 : outAns O alg with _ | a
    · rfl
    · have := (outAns_eq_some_iff O' alg a).mpr ((h a).mp ((outAns_eq_some_iff O alg a).mp hO2))
      rw [hO] at this
      exact absurd this (by simp)
  · exact (outAns_eq_some_iff O alg a).mpr ((h a).mpr ((outAns_eq_some_iff O' alg a).mp hO))

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- **`thm:lipschitz-impossibility` (b), for `δ`-correct procedures on the spike family.**
Terminals are `Z0 ⊕ Fin N`, the `N` candidate outside leaves lie outside the terminal set
of the base-optimal action `a^*` (`hleaf`), and payoffs are `lin + b` where nothing
restricts the residual `b` on an undiscovered leaf: the oracle replies of two instances
agree until a leaf on which they differ has been discovered (`spikeOracle`).  The base
instance has `b = 0` and `a^*` as its unique `ε`-optimal action (`hbase`); the alternative
`j` has a single spike `b(j) = s j` exceeding the linear gap plus `ε` (`hspike`:
`b(j) > Δ_lin + ε`).  `ω` carries the internal randomness of the procedure and the
measurement noise.  If the procedure is `δ`-correct on the base instance and on each of the
`N` alternatives (it stops with an `ε`-optimal action with probability at least `1 - δ`),
then on the base instance every leaf is discovered before stopping with probability at
least `1 - 2δ` and `E_0[N_disc] ≥ N (1 - 2δ)`.

The coupling hypothesis of `NewST.spike_discovery_lower_bound` is discharged by
`spike_coupling`. -/
theorem spike_family_lower_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (parent : Fin N → Node) (alg : Ω → List R → LQ Node (Z0 ⊕ Fin N) Ans)
    (base : Ω → List (LQ Node (Z0 ⊕ Fin N) Ans) → LQ Node (Z0 ⊕ Fin N) Ans → R)
    (meas : Ω → List (LQ Node (Z0 ⊕ Fin N) Ans) → Z0 ⊕ Fin N → ℝ → R)
    (lin : Z0 ⊕ Fin N → ℝ) (s : Fin N → ℝ) (S : Ans → Set (Z0 ⊕ Fin N)) (astar : Ans)
    {ε δ : ℝ} (hleaf : ∀ j, Sum.inr j ∉ S astar)
    (hspike : ∀ j, ∀ y ∈ S astar, lin y + ε < lin (Sum.inr j) + s j)
    (hbase : ∀ a, EpsOpt S (spikeMu lin 0) ε a → a = astar)
    (hcorr0 : P {ω | ¬ ∃ a, Issued LQ.isStop
        (spikeOracle parent (base ω) (meas ω) (spikeMu lin 0)) (alg ω) (LQ.stop a) ∧
        EpsOpt S (spikeMu lin 0) ε a} ≤ ENNReal.ofReal δ)
    (hcorrJ : ∀ j, P {ω | ¬ ∃ a, Issued LQ.isStop
        (spikeOracle parent (base ω) (meas ω) (spikeMu lin (spikeRes s j))) (alg ω)
          (LQ.stop a) ∧
        EpsOpt S (spikeMu lin (spikeRes s j)) ε a} ≤ ENNReal.ofReal δ)
    (hHm : ∀ j, MeasurableSet {ω | Issued LQ.isStop
        (spikeOracle parent (base ω) (meas ω) (spikeMu lin 0)) (alg ω)
          (LQ.expand (parent j))}) :
    (∀ j, 1 - 2 * ENNReal.ofReal δ ≤ P {ω | Issued LQ.isStop
        (spikeOracle parent (base ω) (meas ω) (spikeMu lin 0)) (alg ω)
          (LQ.expand (parent j))}) ∧
      (N : ℝ≥0∞) * (1 - 2 * ENNReal.ofReal δ) ≤
        ∫⁻ ω, ((Finset.univ.filter fun j : Fin N => Issued LQ.isStop
          (spikeOracle parent (base ω) (meas ω) (spikeMu lin 0)) (alg ω)
            (LQ.expand (parent j))).card : ℝ≥0∞) ∂P := by
  have hbad : ∀ j, ¬ EpsOpt S (spikeMu lin (spikeRes s j)) ε astar := by
    intro j hopt
    obtain ⟨y, hy, hle⟩ := hopt (Sum.inr j)
    rcases y with y | i
    · have := hspike j _ hy
      simp only [spikeMu, spikeRes, ↓reduceIte] at hle
      linarith
    · exact hleaf i hy
  have h := spike_discovery_lower_bound P (some astar) δ
    (fun ω => outAns (spikeOracle parent (base ω) (meas ω) (spikeMu lin 0)) (alg ω))
    (fun j ω => outAns (spikeOracle parent (base ω) (meas ω) (spikeMu lin (spikeRes s j)))
      (alg ω))
    (fun j => {ω | Issued LQ.isStop
      (spikeOracle parent (base ω) (meas ω) (spikeMu lin 0)) (alg ω) (LQ.expand (parent j))})
    hHm
    (fun j ω hω => outAns_congr _ _ _ fun a =>
      spike_coupling parent (base ω) (meas ω) lin s j (alg ω) hω (LQ.stop a))
    (by
      refine (measure_mono ?_).trans hcorr0
      rintro ω hω ⟨a, ha, hopt⟩
      rw [hbase a hopt] at ha
      exact hω ((outAns_eq_some_iff _ _ _).mpr ha))
    (fun j => by
      refine (measure_mono ?_).trans (hcorrJ j)
      rintro ω hω ⟨a, ha, hopt⟩
      have hst := (outAns_eq_some_iff _ _ _).mp hω
      have := issued_unique LQ.isStop _ (alg ω) ha hst trivial trivial
      injection this with e
      exact hbad j (e ▸ hopt))
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  refine lintegral_congr fun ω => ?_
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by
    rw [Set.indicator_apply]
    rfl

end Spike


/-! ## `thm:observable-completeness-v12` (a)(iii): the wrapper and its certificate -/

section Wrapper

/-- Along a run whose potential never increases and strictly decreases at every
non-measurement step, all steps are eventually measurements. -/
lemma eventually_meas (pot : ℕ → ℕ) (meas : ℕ → Prop) (h1 : ∀ t, pot (t + 1) ≤ pot t)
    (h2 : ∀ t, ¬ meas t → pot (t + 1) < pot t) : ∃ T0, ∀ t, T0 ≤ t → meas t := by
  have anti : Antitone pot := antitone_nat_of_succ_le h1
  have key : ∀ k t0, pot t0 = k → ∃ T0, ∀ t, T0 ≤ t → meas t := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t0 ht0
      by_cases hall : ∀ t, t0 ≤ t → meas t
      · exact ⟨t0, hall⟩
      · push Not at hall
        obtain ⟨t, ht, hnm⟩ := hall
        refine ih (pot (t + 1)) ?_ (t + 1) rfl
        have := h2 t hnm
        have := anti ht
        omega
  exact key _ 0 rfl

variable {n X Nd A : Type*} [Fintype n] [DecidableEq n]

/-- The data of a run of the information-floor wrapper of
`thm:observable-completeness-v12` (a), indexed by checkpoints `t`: stored precision matrix
`V_t`, estimate `m_t`, radius `β_t`, materialised terminals `T_t`, candidate root action
`a_t`, empirical leader `y_t`, the active outside nodes of the candidate (materialised
terminals `OT_t` and frontier nodes `OF_t`), their upper bounds (`UB`: the certificate
bound of a materialised outside terminal, `UE`: an optional symbolic bound as in
`prop:v12-composition`, `UF`: the bound of a frontier node), the active challenger `v_t`,
the post-override measurement proposal `x_prop`, the rate maximiser `x_max`, and the number
`pot` of vertices of `G^*` not yet expanded. -/
structure InfoFloorRun (n X Nd A : Type*) where
  /-- stored precision matrix `V_t` -/
  V : ℕ → Matrix n n ℝ
  /-- estimate `m_t` -/
  m : ℕ → n → ℝ
  /-- confidence radius `β_t` -/
  β : ℕ → ℝ
  /-- materialised terminals `T_t` -/
  T : ℕ → Finset X
  /-- candidate root action `a_t` -/
  act : ℕ → A
  /-- empirical-best materialised terminal `y_t` -/
  y : ℕ → X
  /-- active outside materialised terminals -/
  OT : ℕ → Finset X
  /-- active outside frontier nodes -/
  OF : ℕ → Finset Nd
  /-- certificate bound of a materialised outside terminal -/
  UB : ℕ → X → ℝ
  /-- optional symbolic bound of a materialised outside terminal -/
  UE : ℕ → X → EReal
  /-- bound of a frontier node -/
  UF : ℕ → Nd → EReal
  /-- active challenger -/
  ch : ℕ → X ⊕ Nd
  /-- post-override measurement proposal -/
  xprop : ℕ → X
  /-- maximiser of the information rate over `T_t` -/
  xmax : ℕ → X
  /-- number of unexpanded vertices of `G^*` -/
  pot : ℕ → ℕ

namespace InfoFloorRun

variable (R : InfoFloorRun n X Nd A) (φ : X → n → ℝ) (cost : X → ℝ) (ϑ cmax ε : ℝ)

/-- The stored-update information rate `J_t(x) = (1/c_x) log(1 + φ_xᵀ V_t⁻¹ φ_x)`. -/
noncomputable def J (t : ℕ) (x : X) : ℝ := (1 / cost x) * Real.log (1 + qinv (R.V t) (φ x))

/-- The floor `τ_t = (ϑ/c_max) log(1 + ε²/(4β_t²))`. -/
noncomputable def tau (t : ℕ) : ℝ := ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * R.β t ^ 2))

/-- The empirical-leader singleton bound
`(φ_z - φ_{y_t})ᵀ m_t + β_t ‖φ_z - φ_{y_t}‖_{V_t⁻¹}`. -/
noncomputable def sing (t : ℕ) (z : X) : ℝ :=
  (φ z - φ (R.y t)) ⬝ᵥ R.m t + R.β t * Real.sqrt (qinv (R.V t) (φ z - φ (R.y t)))

/-- The bound actually used for a materialised outside terminal: the certificate bound
capped by the singleton bound, composed with the optional symbolic bound
(`Ũ = min(min(U, singleton), U_E)`). -/
noncomputable def Utilde (t : ℕ) (z : X) : EReal :=
  min ((min (R.UB t z) (R.sing φ t z) : ℝ) : EReal) (R.UE t z)

/-- The checkpoint is certified: every active outside node has bound at most `ε`; the
wrapper then stops and returns `a_t`. -/
def Certified (t : ℕ) : Prop :=
  (∀ z ∈ R.OT t, R.Utilde φ t z ≤ (ε : EReal)) ∧ ∀ v ∈ R.OF t, R.UF t v ≤ (ε : EReal)

open Classical in
/-- The terminal measured at a measurement step: the proposal if it passes the test,
otherwise the rate maximiser. -/
noncomputable def sel (t : ℕ) : X :=
  if R.tau ϑ cmax ε t ≤ R.J φ cost t (R.xprop t) then R.xprop t else R.xmax t

/-- **The procedure of `thm:observable-completeness-v12` (a).**  At every uncertified
checkpoint: `y_t` is an empirical-best materialised terminal; the active challenger is an
active outside node whose bound exceeds `ε`; the proposal is a materialised terminal and
`x_max` maximises `J_t` over `T_t`; and the step is, in this order,
1. measure the proposal if `J_t(x_prop) ≥ τ_t`;
2. otherwise measure `x_max` if `J_t(x_max) ≥ τ_t`;
3. otherwise (every `x ∈ T_t` has `J_t(x) < τ_t`) expand the active challenger, which is
   specified only when it is a frontier node; an expansion leaves `V_t` unchanged and
   removes one vertex from the unexpanded part of the finite graph.
A measurement of `x` updates `V_{t+1} = V_t + φ_x φ_xᵀ` and expands nothing. -/
structure Wrapper : Prop where
  outside_sub : ∀ t, R.OT t ⊆ R.T t
  leader : ∀ t, ¬ R.Certified φ ε t →
    R.y t ∈ R.T t ∧ ∀ z ∈ R.T t, φ z ⬝ᵥ R.m t ≤ φ (R.y t) ⬝ᵥ R.m t
  challenger : ∀ t, ¬ R.Certified φ ε t →
    Sum.elim (fun z => z ∈ R.OT t ∧ (ε : EReal) < R.Utilde φ t z)
      (fun v => v ∈ R.OF t ∧ (ε : EReal) < R.UF t v) (R.ch t)
  prop_mem : ∀ t, ¬ R.Certified φ ε t → R.xprop t ∈ R.T t
  xmax_spec : ∀ t, ¬ R.Certified φ ε t →
    R.xmax t ∈ R.T t ∧ ∀ x ∈ R.T t, R.J φ cost t x ≤ R.J φ cost t (R.xmax t)
  step : ∀ t, ¬ R.Certified φ ε t →
    (R.tau ϑ cmax ε t ≤ R.J φ cost t (R.xprop t) ∧
      R.V (t + 1) = R.V t + vecMulVec (φ (R.xprop t)) (φ (R.xprop t)) ∧
      R.pot (t + 1) ≤ R.pot t) ∨
    (R.J φ cost t (R.xprop t) < R.tau ϑ cmax ε t ∧
      R.tau ϑ cmax ε t ≤ R.J φ cost t (R.xmax t) ∧
      R.V (t + 1) = R.V t + vecMulVec (φ (R.xmax t)) (φ (R.xmax t)) ∧
      R.pot (t + 1) ≤ R.pot t) ∨
    (R.J φ cost t (R.xprop t) < R.tau ϑ cmax ε t ∧
      R.J φ cost t (R.xmax t) < R.tau ϑ cmax ε t ∧
      ∀ v, R.ch t = Sum.inr v → R.V (t + 1) = R.V t ∧ R.pot (t + 1) < R.pot t)

variable {R φ cost ϑ cmax ε}

/-- **`thm:observable-completeness-v12` (a)(i) inside the procedure.**  If no query passes
(`J_t(x_max) < τ_t`), the active challenger is a frontier node: the forced-expansion
fallback is always a legal step.  From `NewST.composition_complete`. -/
theorem challenger_is_frontier (W : R.Wrapper φ cost ϑ cmax ε) {lam : ℝ} {t : ℕ}
    (hV : Coercive (R.V t) lam) (hlam : 0 < lam) (hc0 : ∀ x, 0 < cost x)
    (hcmax : ∀ x, cost x ≤ cmax) (hβ : 0 < R.β t) (hε : 0 < ε) (hϑ1 : ϑ ≤ 1)
    (hunc : ¬ R.Certified φ ε t) (hall : R.J φ cost t (R.xmax t) < R.tau ϑ cmax ε t) :
    ∃ v, R.ch t = Sum.inr v := by
  rcases hch : R.ch t with z | v
  · exfalso
    have hc := W.challenger t hunc
    rw [hch] at hc
    obtain ⟨hzO, hact⟩ : z ∈ R.OT t ∧ (ε : EReal) < R.Utilde φ t z := hc
    obtain ⟨hy, hbest⟩ := W.leader t hunc
    have hzT := W.outside_sub t hzO
    obtain ⟨x, hxT, hx⟩ := composition_complete hV hlam (R.T t) φ (R.m t) cost
      (fun x _ => hc0 x) (fun x _ => hcmax x) hβ hε hϑ1 hy hzT (hbest z hzT)
      (UB := min (R.UB t z) (R.sing φ t z)) (R.UE t z) (min_le_right _ _) hact
    have h1 : R.tau ϑ cmax ε t < R.J φ cost t x := hx
    have h2 := (W.xmax_spec t hunc).2 x hxT
    linarith
  · exact ⟨v, rfl⟩

lemma sel_of_pass {t : ℕ} (h : R.tau ϑ cmax ε t ≤ R.J φ cost t (R.xprop t)) :
    R.sel φ cost ϑ cmax ε t = R.xprop t := by
  unfold sel
  simp only [h, ↓reduceIte]

lemma sel_of_fail {t : ℕ} (h : R.J φ cost t (R.xprop t) < R.tau ϑ cmax ε t) :
    R.sel φ cost ϑ cmax ε t = R.xmax t := by
  have h' := not_le.mpr h
  unfold sel
  simp only [h', ↓reduceIte]

/-- One step of the wrapper, in the form used by the termination argument: either a
measurement of `sel t` that passed the test, or an expansion. -/
lemma step_cases (W : R.Wrapper φ cost ϑ cmax ε) {lam : ℝ} {t : ℕ}
    (hV : Coercive (R.V t) lam) (hlam : 0 < lam) (hc0 : ∀ x, 0 < cost x)
    (hcmax : ∀ x, cost x ≤ cmax) (hβ : 0 < R.β t) (hε : 0 < ε) (hϑ1 : ϑ ≤ 1)
    (hunc : ¬ R.Certified φ ε t) :
    (R.tau ϑ cmax ε t ≤ R.J φ cost t (R.sel φ cost ϑ cmax ε t) ∧
      R.V (t + 1) = R.V t + vecMulVec (φ (R.sel φ cost ϑ cmax ε t))
        (φ (R.sel φ cost ϑ cmax ε t)) ∧ R.pot (t + 1) ≤ R.pot t) ∨
    (¬ R.tau ϑ cmax ε t ≤ R.J φ cost t (R.sel φ cost ϑ cmax ε t) ∧
      R.V (t + 1) = R.V t ∧ R.pot (t + 1) < R.pot t) := by
  rcases W.step t hunc with ⟨h1, hVs, hp⟩ | ⟨h1, h2, hVs, hp⟩ | ⟨h1, h2, h3⟩
  · left
    rw [sel_of_pass h1]
    exact ⟨h1, hVs, hp⟩
  · left
    rw [sel_of_fail h1]
    exact ⟨h2, hVs, hp⟩
  · right
    obtain ⟨v, hv⟩ := challenger_is_frontier W hV hlam hc0 hcmax hβ hε hϑ1 hunc h2
    rw [sel_of_fail h1]
    exact ⟨not_le.mpr h2, h3 v hv⟩

/-- The stored precision matrix stays coercive along the uncertified part of a run. -/
lemma coercive_of_uncertified (W : R.Wrapper φ cost ϑ cmax ε) {lam : ℝ}
    (hV0 : Coercive (R.V 0) lam) (hlam : 0 < lam) (hc0 : ∀ x, 0 < cost x)
    (hcmax : ∀ x, cost x ≤ cmax) (hβ0 : ∀ t, 0 < R.β t) (hε : 0 < ε) (hϑ1 : ϑ ≤ 1) :
    ∀ t, (∀ s < t, ¬ R.Certified φ ε s) → Coercive (R.V t) lam := by
  intro t
  induction t with
  | zero => exact fun _ => hV0
  | succ t ih =>
    intro hunc
    have hVt := ih fun s hs => hunc s (Nat.lt_succ_of_lt hs)
    rcases step_cases W hVt hlam hc0 hcmax (hβ0 t) hε hϑ1 (hunc t (Nat.lt_succ_self t)) with
      ⟨_, hVs, _⟩ | ⟨_, hVs, _⟩
    · rw [hVs]
      exact hVt.rank_one _
    · rw [hVs]
      exact hVt

/-- **`thm:observable-completeness-v12` (a)(iii), finite termination of the procedure.**
For a finite graph (finitely many terminals; `pot` counts the unexpanded vertices), costs
`c_x ∈ [c_min, c_max]` with `c_min > 0`, `ϑ ∈ (0, 1]`, `ε > 0` and `β_t² ≤ C_β log(t + 2)`,
every run of the wrapper reaches a certified checkpoint.  Composes
`challenger_is_frontier` (the fallback is always legal) with
`NewST.info_floor_terminates`; the feature bound is derived from finiteness. -/
theorem terminates [Fintype X] [Nonempty n] (W : R.Wrapper φ cost ϑ cmax ε) {lam : ℝ}
    (hV0 : Coercive (R.V 0) lam) (hlam : 0 < lam) {cmin Cβ : ℝ} (hcmin : 0 < cmin)
    (hcost : ∀ x, cmin ≤ cost x) (hcmax : ∀ x, cost x ≤ cmax) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hε : 0 < ε) (hCβ : 0 < Cβ) (hβ0 : ∀ t, 0 < R.β t)
    (hβ : ∀ t : ℕ, R.β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2)) :
    ∃ t, R.Certified φ ε t := by
  by_contra hno
  push Not at hno
  have hc0 : ∀ x, 0 < cost x := fun x => hcmin.trans_le (hcost x)
  have hcmax0 : 0 < cmax := (hc0 (R.y 0)).trans_le (hcmax _)
  have hVc : ∀ t, Coercive (R.V t) lam := fun t =>
    coercive_of_uncertified W hV0 hlam hc0 hcmax hβ0 hε hϑ1 t fun s _ => hno s
  have hstep := fun t => step_cases W (hVc t) hlam hc0 hcmax (hβ0 t) hε hϑ1 (hno t)
  have hfin : ∃ T0, ∀ t, T0 ≤ t →
      R.tau ϑ cmax ε t ≤ R.J φ cost t (R.sel φ cost ϑ cmax ε t) := by
    refine eventually_meas R.pot _ (fun t => ?_) (fun t hnm => ?_)
    · rcases hstep t with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
      · exact hp
      · exact hp.le
    · rcases hstep t with ⟨hm, _, _⟩ | ⟨_, _, hp⟩
      · exact absurd hm hnm
      · exact hp
  have hL : ∀ t, φ (R.sel φ cost ϑ cmax ε t) ⬝ᵥ φ (R.sel φ cost ϑ cmax ε t) ≤
      Real.sqrt (∑ x, φ x ⬝ᵥ φ x) ^ 2 := by
    intro t
    have hnn : ∀ x, 0 ≤ φ x ⬝ᵥ φ x := fun x =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => hnn x)]
    exact Finset.single_le_sum (f := fun x => φ x ⬝ᵥ φ x) (fun x _ => hnn x)
      (Finset.mem_univ _)
  exact info_floor_terminates hV0 hlam (fun t => φ (R.sel φ cost ϑ cmax ε t))
    (fun t => R.tau ϑ cmax ε t ≤ R.J φ cost t (R.sel φ cost ϑ cmax ε t))
    (fun t hm => by
      rcases hstep t with ⟨_, hVs, _⟩ | ⟨hnm, _, _⟩
      · exact hVs
      · exact absurd hm hnm)
    hfin
    (fun t hnm => by
      rcases hstep t with ⟨hm, _, _⟩ | ⟨_, hVs, _⟩
      · exact absurd hm hnm
      · exact hVs)
    hL hcmin hcmax0 hϑ hε hCβ R.β hβ0 hβ (fun t => cost (R.sel φ cost ϑ cmax ε t))
    (fun t => hcost _) (fun t hm => hm)

/-- The coverage event at checkpoint `t`: `θ^*` lies in the confidence ellipsoid
`Θ_t = {θ : ‖θ - m_t‖_{V_t} ≤ β_t}`, in support form. -/
def Cover (R : InfoFloorRun n X Nd A) (θ : n → ℝ) (t : ℕ) : Prop :=
  ∀ g : n → ℝ, g ⬝ᵥ (θ - R.m t) ≤ R.β t * Real.sqrt (qinv (R.V t) g)

/-- The true regret `V^* - V(a)` of a root action, for zero-residual linear terminals
`μ(z) = φ_zᵀθ^*` and terminal sets `S a`. -/
noncomputable def regret [Fintype X] [Nonempty X] (φ : X → n → ℝ) (θ : n → ℝ)
    (S : A → Finset X) (hS : ∀ a, (S a).Nonempty) (a : A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z => φ z ⬝ᵥ θ) -
    (S a).sup' (hS a) (fun y => φ y ⬝ᵥ θ)

/-- Structural soundness of the certificate at checkpoint `t` (the content of
`thm:growing-cancellation` / `thm:growing-separation` on the coverage event): every
terminal of `G^*` is in the candidate's set, is an active outside materialised terminal,
or lies below an active outside frontier node (`Zof v`); the leader belongs to the
candidate; and each supplied bound dominates the regret contribution of its node. -/
structure SoundAt [Fintype X] (R : InfoFloorRun n X Nd A) (φ : X → n → ℝ) (θ : n → ℝ)
    (S : A → Finset X) (hS : ∀ a, (S a).Nonempty) (Zof : Nd → Set X) (t : ℕ) : Prop where
  cover : ∀ z : X, z ∈ S (R.act t) ∨ z ∈ R.OT t ∨ ∃ v ∈ R.OF t, z ∈ Zof v
  leader_in : R.y t ∈ S (R.act t)
  UB_sound : ∀ z ∈ R.OT t,
    φ z ⬝ᵥ θ - (S (R.act t)).sup' (hS _) (fun y => φ y ⬝ᵥ θ) ≤ R.UB t z
  UE_sound : ∀ z ∈ R.OT t,
    ((φ z ⬝ᵥ θ - (S (R.act t)).sup' (hS _) (fun y => φ y ⬝ᵥ θ) : ℝ) : EReal) ≤ R.UE t z
  UF_sound : ∀ v ∈ R.OF t, ∀ z ∈ Zof v,
    ((φ z ⬝ᵥ θ - (S (R.act t)).sup' (hS _) (fun y => φ y ⬝ᵥ θ) : ℝ) : EReal) ≤ R.UF t v

/-- **`thm:observable-completeness-v12` (a)(iii), validity of the returned certificate.**
At a certified checkpoint, on the coverage event `θ^* ∈ Θ_t`, the returned action `a_t` is
`ε`-optimal.  The empirical-leader singleton cap is proved sound here (it "preserves exact
soundness"), and the cap and the optional symbolic bound are composed with
`NewST.composition_sound`. -/
theorem certified_valid [Fintype X] [Nonempty X] {θ : n → ℝ} {S : A → Finset X}
    {hS : ∀ a, (S a).Nonempty} {Zof : Nd → Set X} {t : ℕ} (hε : 0 ≤ ε)
    (hcov : R.Cover θ t) (hs : R.SoundAt φ θ S hS Zof t) (hcert : R.Certified φ ε t) :
    regret φ θ S hS (R.act t) ≤ ε := by
  unfold regret
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le _ _ fun z _ => ?_
  rcases hs.cover z with h | h | ⟨v, hv, hz⟩
  · have := Finset.le_sup' (fun y => φ y ⬝ᵥ θ) h
    linarith
  · have h1 := hs.UB_sound z h
    have hy := Finset.le_sup' (fun y => φ y ⬝ᵥ θ) hs.leader_in
    have hc := hcov (φ z - φ (R.y t))
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct] at hc
    have hsing : φ z ⬝ᵥ θ - (S (R.act t)).sup' (hS _) (fun y => φ y ⬝ᵥ θ) ≤ R.sing φ t z := by
      unfold sing
      rw [sub_dotProduct]
      linarith
    have h3 : ((φ z ⬝ᵥ θ - (S (R.act t)).sup' (hS _) (fun y => φ y ⬝ᵥ θ) : ℝ) : EReal) ≤
        R.Utilde φ t z :=
      composition_sound (EReal.coe_le_coe_iff.mpr (le_min h1 hsing)) (hs.UE_sound z h)
    have h4 := EReal.coe_le_coe_iff.mp (h3.trans (hcert.1 z h))
    linarith
  · have h4 := EReal.coe_le_coe_iff.mp ((hs.UF_sound v hv z hz).trans (hcert.2 v hv))
    linarith

/-- **`thm:observable-completeness-v12` (a)(iii): every trajectory terminates in finite
time with a valid `ε`-certificate.**  The run has a first certified checkpoint `t` (where
the wrapper stops and returns `a_t`), and whenever `θ^* ∈ Θ_t` and the certificate is
structurally sound there, `a_t` is `ε`-optimal. -/
theorem terminates_valid [Fintype X] [Nonempty X] [Nonempty n]
    (W : R.Wrapper φ cost ϑ cmax ε) {lam : ℝ} (hV0 : Coercive (R.V 0) lam) (hlam : 0 < lam)
    {cmin Cβ : ℝ} (hcmin : 0 < cmin) (hcost : ∀ x, cmin ≤ cost x)
    (hcmax : ∀ x, cost x ≤ cmax) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hε : 0 < ε) (hCβ : 0 < Cβ)
    (hβ0 : ∀ t, 0 < R.β t) (hβ : ∀ t : ℕ, R.β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2))
    (θ : n → ℝ) (S : A → Finset X) (hS : ∀ a, (S a).Nonempty) (Zof : Nd → Set X) :
    ∃ t, R.Certified φ ε t ∧ (∀ s < t, ¬ R.Certified φ ε s) ∧
      (R.Cover θ t → R.SoundAt φ θ S hS Zof t → regret φ θ S hS (R.act t) ≤ ε) := by
  classical
  have hex := terminates W hV0 hlam hcmin hcost hcmax hϑ hϑ1 hε hCβ hβ0 hβ
  exact ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs,
    fun hcov hs => certified_valid hε.le hcov hs (Nat.find_spec hex)⟩

end InfoFloorRun

/-- **`thm:observable-completeness-v12` (a)(iii), anytime coverage `≥ 1 - δ`.**  For a
random run of the wrapper (`ω` carries the measurement noise), if the confidence sets are
anytime-valid (`P(∃ t, θ^* ∉ Θ_t) ≤ δ`) and the certificate is structurally sound on the
coverage event, then with probability at least `1 - δ` the run stops at a finite
checkpoint and returns an `ε`-optimal action. -/
theorem info_floor_delta_correct {n X Nd A : Type*} [Fintype n] [DecidableEq n] [Fintype X]
    [Nonempty X] [Nonempty n] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω → InfoFloorRun n X Nd A) (φ : X → n → ℝ) (cost : X → ℝ) {ϑ cmax ε : ℝ}
    (W : ∀ ω, (R ω).Wrapper φ cost ϑ cmax ε) {lam : ℝ}
    (hV0 : ∀ ω, Coercive ((R ω).V 0) lam) (hlam : 0 < lam) {cmin Cβ : ℝ} (hcmin : 0 < cmin)
    (hcost : ∀ x, cmin ≤ cost x) (hcmax : ∀ x, cost x ≤ cmax) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hε : 0 < ε) (hCβ : 0 < Cβ) (hβ0 : ∀ ω t, 0 < (R ω).β t)
    (hβ : ∀ ω (t : ℕ), (R ω).β t ^ 2 ≤ Cβ * Real.log ((t : ℝ) + 2))
    (θ : n → ℝ) (S : A → Finset X) (hS : ∀ a, (S a).Nonempty) (Zof : Nd → Set X)
    (hsound : ∀ ω t, (R ω).Cover θ t → (R ω).SoundAt φ θ S hS Zof t) {δ : ℝ}
    (hcov : P {ω | ∃ t, ¬ (R ω).Cover θ t} ≤ ENNReal.ofReal δ) :
    P {ω | ¬ ∃ t, (R ω).Certified φ ε t ∧ (∀ s < t, ¬ (R ω).Certified φ ε s) ∧
        InfoFloorRun.regret φ θ S hS ((R ω).act t) ≤ ε} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans hcov
  intro ω hω
  by_contra hall
  have hall' : ∀ t, (R ω).Cover θ t := fun t => by
    by_contra h
    exact hall ⟨t, h⟩
  obtain ⟨t, hc, hfirst, hval⟩ := InfoFloorRun.terminates_valid (W ω) (hV0 ω) hlam hcmin hcost
    hcmax hϑ hϑ1 hε hCβ (hβ0 ω) (hβ ω) θ S hS Zof
  exact hω ⟨t, hc, hfirst, hval (hall' t) (hsound ω t (hall' t))⟩

end Wrapper

end JointRootCert.CloseST
