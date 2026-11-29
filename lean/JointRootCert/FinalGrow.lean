/-
Final pass (audit round 3, section 5.2 "Medium" items 5, 6 and "Easy" items 8, 9) for the
growing-DAG appendix.  Builds on `JointRootCert.CloseGrow` (and through it `NewGrow`).

* `thm:growing-finite-sample`, `thm:growing-separation`, Algorithm Growing CD-Joint **as
  printed**: the transition system `PStep` (guards `PRule1`, `PRule2`, `PMeas`, child-path
  expansion `ChildPath`), the bridging lemma `PMeas.toMeasConfig`, and the transferred
  theorems `printedCDJoint_cost`, `printedCDJoint_anytime_sound`,
  `printedCDJoint_rule2_pruning`, `printedCDJoint_prune_gap`.
* A genuine run with one expansion and one measurement before certification:
  `exRun_GStep`, `exRun_PStep`, with the cost theorems instantiated on it
  (`exRun_cost`, `exRun_cost_printed`).
* `thm:joint-lower-bound`(b) as one theorem on the address-box family of `CloseGrow`:
  `joint_lower_bound_addressBox`.
* `thm:discovery-lower-bound`(b): soundness of the policy on arbitrary private means
  (`certAlg_sound_evidence`, `certAlg_sound_gap`, `certAlg_sound_regret`), and the depth-`D`
  binary-tree object `treeGraph` on which parts (a) and (b) are one theorem
  (`main_growing_tree`).
-/
import JointRootCert.CloseGrow

namespace JointRootCert.FinalGrow

open Finset JointRootCert.NewGrow JointRootCert.CloseGrow
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Algorithm Growing CD-Joint as printed (`alg:growing-cd-joint`)

**What differs from `CloseGrow.GStep`.**  Rule 1 is the printed one: it fires iff
`T_t(b_t) = ∅`, or the active dual mean exceeds `ε/2` while some `u ∈ F_t(b_t)` has optimistic
value larger than the best terminal *mean* `max_{y ∈ T_t(b_t)} φ(y)ᵀ m_t`; it then expands the
best inside frontier node along its optimistic child path until a new terminal enters
`T_t(b_t)` (several expansions in one loop iteration, `ChildPath`).

**Choices that the pseudo-code leaves open** (as in `CloseGrow`): no cooldown (eager
safeguard, as `thm:growing-finite-sample` assumes); Rule 2 has no expansion budget (with an
exhausted budget the bound is false, audit section 5.4, item 10); the optimistic root `b_t`
is a root reaching a sink of maximal optimistic value (`GData.Optimistic`); the terminal
`y_t^opt ∈ T_t(b_t)` of the safeguarded contrast is a maximiser of the optimistic value over
`T_t(b_t)`; ties are resolved arbitrarily (transition relation).
-/

section Printed

open Matrix

variable {V A : Type*} [Fintype V] {G : Implicit V A}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The printed trigger of the `ε/2` safeguard: the active dual mean exceeds `ε/2` and some
inside frontier node of `b` has optimistic value above the best inside terminal mean. -/
def SafeguardTrigger (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (b : A)
    (vt : V) : Prop :=
  D.ε / 2 < D.gdual P k pst b vt ⬝ᵥ D.mhat k ∧
    ∃ u ∈ P.Fa b, ∀ y ∈ P.Ta b, D.φ y ⬝ᵥ D.mhat k < D.OV k u

/-- The guard of the **printed Rule 1**: `T_t(b_t) = ∅`, or the printed safeguard trigger;
`u0` is the best inside frontier node (the start of the child path). -/
structure PRule1 (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (b : A)
    (yopt u0 : V) : Prop where
  table : D.DualTable P k pst
  notCert : ∀ a, ¬ D.Certified P k pst a
  opt : D.Optimistic P k b yopt
  best : u0 ∈ P.Fa b ∧ ∀ u ∈ P.Fa b, D.OV k u ≤ D.OV k u0
  trigger : ¬ (P.Ta b).Nonempty ∨
    ∃ vt, D.Active P k pst b vt ∧ SafeguardTrigger D P k pst b vt

/-- **Expansion along the optimistic child path** from the frontier node `u` "until a new
terminal enters `T_t(b_t)`": expand `u`; if `T(b)` gained a terminal, stop; otherwise continue
from a frontier child of `u` of maximal optimistic value. -/
inductive ChildPath (D : GData G n) (k : ℕ) (b : A) : Prefix G → V → Prefix G → Prop
  | last {P : Prefix G} {u : V} (hu : P.sink u) (hnt : u ∉ G.term)
      (hnew : ¬ (P.expand u hu hnt).Ta b ⊆ P.Ta b) :
      ChildPath D k b P u (P.expand u hu hnt)
  | step {P P' : Prefix G} {u c : V} (hu : P.sink u) (hnt : u ∉ G.term)
      (hno : (P.expand u hu hnt).Ta b ⊆ P.Ta b)
      (hc : G.edge u c ∧ (P.expand u hu hnt).sink c ∧ c ∉ G.term)
      (hbest : ∀ w, G.edge u w → (P.expand u hu hnt).sink w → w ∉ G.term →
        D.OV k w ≤ D.OV k c)
      (hrest : ChildPath D k b (P.expand u hu hnt) c P') :
      ChildPath D k b P u P'

/-- A child-path expansion keeps the witnesses of every root and ends with a new terminal in
`T(b)`. -/
theorem ChildPath.new_terminal {D : GData G n} {k : ℕ} {b : A} {P P' : Prefix G} {u : V}
    (h : ChildPath D k b P u P') :
    (∀ a, P.Ta a ⊆ P'.Ta a) ∧ ¬ P'.Ta b ⊆ P.Ta b := by
  induction h with
  | last hu hnt hnew => exact ⟨fun a => Prefix.Ta_expand _ hu hnt a, hnew⟩
  | step hu hnt hno hc hbest hrest ih =>
    refine ⟨fun a => (Prefix.Ta_expand _ hu hnt a).trans (ih.1 a), fun hsub => ih.2 ?_⟩
    exact hsub.trans (Prefix.Ta_expand _ hu hnt b)

/-- The guard of the **printed Rule 2** (no expansion budget): the printed Rule 1 does not
fire, the active challenger is a frontier node and `s_opt(v_t) > η w_stat(v_t)`. -/
structure PRule2 (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (b : A)
    (yopt vt : V) : Prop where
  table : D.DualTable P k pst
  notCert : ∀ a, ¬ D.Certified P k pst a
  opt : D.Optimistic P k b yopt
  inside : (P.Ta b).Nonempty
  active : D.Active P k pst b vt
  rule1_off : ¬ SafeguardTrigger D P k pst b vt
  frontier : vt ∉ G.term
  trigger : D.η * D.wstat P k pst b vt < D.sopt k vt

/-- The guard of the **printed Rule 3**: the loop continues, the printed Rules 1 and 2 do not
fire, `ysafe` is the optimistic inside terminal of `b` used by the safeguarded contrast, and
the query `x_k` maximises the CD score of that contrast over `T_t`. -/
structure PMeas (D : GData G n) (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (b : A)
    (yopt ysafe vt : V) : Prop where
  table : D.DualTable P k pst
  notCert : ∀ a, ¬ D.Certified P k pst a
  opt : D.Optimistic P k b yopt
  inside : (P.Ta b).Nonempty
  safe : ysafe ∈ P.Ta b ∧ ∀ y ∈ P.Ta b, D.OV k y ≤ D.OV k ysafe
  active : D.Active P k pst b vt
  rule1_off : ¬ SafeguardTrigger D P k pst b vt
  rule2_off : ¬ (vt ∉ G.term ∧ D.η * D.wstat P k pst b vt < D.sopt k vt)
  query_mem : D.x k ∈ P.T
  query_max : ∀ y ∈ P.T,
    cdScore (D.Vm k) D.φ D.cost (D.contrast P k pst b ysafe vt) y ≤
      cdScore (D.Vm k) D.φ D.cost (D.contrast P k pst b ysafe vt) (D.x k)

/-- **One loop iteration of the printed Algorithm Growing CD-Joint** that does not return. -/
inductive PStep (D : GData G n) : GSt G → GSt G → Prop
  | rule1 {P P' : Prefix G} {k : ℕ} {pst : A → V → V → ℝ} {b : A} {yopt u0 : V}
      (h : PRule1 D P k pst b yopt u0) (hp : ChildPath D k b P u0 P') :
      PStep D ⟨P, k⟩ ⟨P', k⟩
  | rule2 {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ} {b : A} {yopt vt : V}
      (h : PRule2 D P k pst b yopt vt) :
      PStep D ⟨P, k⟩ ⟨P.expand vt (Prefix.sink_of_mem_O h.active.1) h.frontier, k⟩
  | rule3 {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ} {b : A} {yopt ysafe vt : V}
      (h : PMeas D P k pst b yopt ysafe vt) :
      PStep D ⟨P, k⟩ ⟨P, k + 1⟩

/-- Every measurement of a run of the printed algorithm is a printed Rule-3 step. -/
theorem PStep.meas_invariant {D : GData G n} {s0 s : GSt G}
    (h : Relation.ReflTransGen (PStep D) s0 s) :
    s0.k ≤ s.k ∧ ∀ k, s0.k ≤ k → k < s.k → ∃ P pst b yopt ysafe vt,
      Relation.ReflTransGen (PStep D) s0 ⟨P, k⟩ ∧ PMeas D P k pst b yopt ysafe vt := by
  induction h with
  | refl => exact ⟨le_rfl, fun k h1 h2 => absurd h2 (not_lt.mpr h1)⟩
  | tail hab hbc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases hbc with
    | rule1 h hp => exact ⟨ih1, ih2⟩
    | rule2 h => exact ⟨ih1, ih2⟩
    | @rule3 P k pst b yopt ysafe vt h =>
      refine ⟨Nat.le_succ_of_le ih1, fun k' h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact ih2 k' h1 h3
      · subst h3
        exact ⟨P, pst, b, yopt, ysafe, vt, hab, h⟩

/-- **Bridging lemma: a printed measurement step is a measurement step of `CloseGrow.GStep`.**
Residual ceilings `ξ̄ ≥ 0`, terminal anchors exact with zero slack, `β_k ≥ 0`.  At a printed
Rule-3 configuration, if the active dual mean is at most `ε/2` the safeguard is inactive and
`MeasConfig` holds with the optimistic sink `yopt`.  Otherwise the printed Rule 1 being off
forces every frontier node of `b_t` to have optimistic value at most the best terminal mean
of `T_t(b_t)`, hence at most the optimistic value of that terminal; since a global optimistic
maximiser is reached from `b_t`, the optimistic inside terminal `ysafe` is a global optimistic
maximiser, and `MeasConfig` holds with `y^opt = ysafe`.  In both cases the contrast is the
printed one. -/
theorem PMeas.toMeasConfig {D : GData G n} {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ}
    {b : A} {yopt ysafe vt : V} (h : PMeas D P k pst b yopt ysafe vt)
    (hξ : ∀ v, 0 ≤ D.ξ v)
    (hterm : ∀ k z, z ∈ G.term → D.xopt k z = D.φ z ∧ D.sopt k z = 0) (hβ : 0 ≤ D.β k) :
    ∃ y, D.MeasConfig P k pst b y vt ∧
      D.contrast P k pst b y vt = D.contrast P k pst b ysafe vt := by
  by_cases hc : D.gdual P k pst b vt ⬝ᵥ D.mhat k ≤ D.ε / 2
  · have e : ∀ y, D.contrast P k pst b y vt = D.gdual P k pst b vt := fun y => by
      rw [GData.contrast, ifp hc]
    refine ⟨yopt, ⟨h.table, h.notCert, h.opt, h.inside, h.active,
      fun hh => absurd hc (not_le.mpr hh.2), h.rule2_off, h.query_mem, ?_⟩, ?_⟩
    · have hq := h.query_max
      rw [e ysafe] at hq
      rw [e yopt]
      exact hq
    · rw [e yopt, e ysafe]
  · have hys : P.sink ysafe ∧ ysafe ∈ G.term ∧ P.reach b ysafe := by
      simpa [Prefix.Ta] using h.safe.1
    have key : ∀ v, P.sink v → D.OV k v ≤ D.OV k ysafe := by
      intro v hv
      refine (h.opt.2.2 v hv).trans ?_
      by_cases ht : yopt ∈ G.term
      · refine h.safe.2 yopt ?_
        simp only [Prefix.Ta, mem_filter, mem_univ, true_and]
        exact ⟨h.opt.1, ht, h.opt.2.1⟩
      · have hF : yopt ∈ P.Fa b := by
          simp only [Prefix.Fa, mem_filter, mem_univ, true_and]
          exact ⟨h.opt.1, ht, h.opt.2.1⟩
        by_contra hlt
        refine h.rule1_off ⟨not_le.mp hc, yopt, hF, fun y hy => ?_⟩
        have hy' : y ∈ G.term := by
          have : P.sink y ∧ y ∈ G.term ∧ P.reach b y := by simpa [Prefix.Ta] using hy
          exact this.2.1
        have h1 := h.safe.2 y hy
        have h2 : D.φ y ⬝ᵥ D.mhat k ≤ D.OV k y := by
          unfold GData.OV
          rw [(hterm k y hy').1, (hterm k y hy').2]
          linarith [mul_nonneg hβ (Real.sqrt_nonneg (qinv (D.Vm k) (D.φ y))), hξ y]
        linarith [not_le.mp hlt]
    exact ⟨ysafe, ⟨h.table, h.notCert, ⟨hys.1, hys.2.2, key⟩, h.inside, h.active,
      fun hh => hh.1 hys.2.1, h.rule2_off, h.query_mem, h.query_max⟩, rfl⟩

/-- A printed measurement step is a Rule-3 step of `CloseGrow.GStep` (same states). -/
theorem PMeas.gstep {D : GData G n} {P : Prefix G} {k : ℕ} {pst : A → V → V → ℝ}
    {b : A} {yopt ysafe vt : V} (h : PMeas D P k pst b yopt ysafe vt)
    (hξ : ∀ v, 0 ≤ D.ξ v)
    (hterm : ∀ k z, z ∈ G.term → D.xopt k z = D.φ z ∧ D.sopt k z = 0) (hβ : 0 ≤ D.β k) :
    GStep D ⟨P, k⟩ ⟨P, k + 1⟩ := by
  obtain ⟨y, hy, -⟩ := h.toMeasConfig hξ hterm hβ
  exact GStep.rule3 hy

/-- **Theorem `thm:growing-finite-sample`(a) for runs of the printed Algorithm Growing
CD-Joint** (printed Rule 1: mean-threshold trigger and child-path expansion; no cooldown; no
expansion budget in Rule 2, which is the corrected hypothesis of audit item 10).  Same model
and same bound as `CloseGrow.growingCDJoint_cost`:
`∑_{t<τ} c_{x_t} ≤ 4 (κ_T+1)² (1+η)² c_max (1 + L²/λ) B² / ε² · log (det V_τ / λ^d)`
for every run of `PStep` from a state with no measurement to a state with `τ` measurements,
when on every printed measurement step the active outside anchor lies in the `κ_T`-scaled
symmetric hull of the materialised terminals.  The per-step conditions of
`NewGrow.growing_cost` are derived from the printed rules through `PMeas.toMeasConfig` and
`MeasConfig.hD`, `.hcase`, `.hdict`. -/
theorem printedCDJoint_cost (D : GData G n) (hlam : 0 < D.lam) {cmax Lsq B κT : ℝ}
    (hcost : ∀ x, 0 < D.cost x ∧ D.cost x ≤ cmax) (hcmax : 0 < cmax)
    (hφ : ∀ x, D.φ x ⬝ᵥ D.φ x ≤ Lsq) (hLsq : 0 ≤ Lsq) (hε : 0 < D.ε) (hB : 0 < B)
    (hκ : 0 ≤ κT) (hη : 0 ≤ D.η) (hξ : ∀ v, D.ξ v = 0)
    (hterm : ∀ k z, z ∈ G.term → D.xopt k z = D.φ z ∧ D.sopt k z = 0)
    {s0 s : GSt G} (hrun : Relation.ReflTransGen (PStep D) s0 s) (h0 : s0.k = 0)
    (hβ : ∀ t < s.k, 0 < D.β t ∧ D.β t ≤ B)
    (hhull : ∀ P k pst b yopt ysafe vt, k < s.k →
      Relation.ReflTransGen (PStep D) s0 ⟨P, k⟩ → PMeas D P k pst b yopt ysafe vt →
      ∃ α : V → ℝ, D.xopt k vt = ∑ y ∈ P.T, α y • D.φ y ∧ ∑ y ∈ P.T, |α y| ≤ κT) :
    ∑ t ∈ range s.k, D.cost (D.x t) ≤
      4 * (κT + 1) ^ 2 * (1 + D.η) ^ 2 * cmax * (1 + Lsq / D.lam) * B ^ 2 / D.ε ^ 2 *
        Real.log ((design D.lam D.φ D.x s.k).det / D.lam ^ Fintype.card n) := by
  have hinv := (PStep.meas_invariant hrun).2
  have hstep : ∀ t, t < s.k → ∃ (T : Finset V) (g : n → ℝ) (so : ℝ),
      (D.ε < g ⬝ᵥ D.mhat t + D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) g) + so) ∧
      ((g ⬝ᵥ D.mhat t ≤ D.ε / 2 ∧
          so ≤ D.η * (D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) g))) ∨
        ∃ fz fy : n → ℝ, g = fz - fy ∧
          fz ⬝ᵥ D.mhat t + D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) fz) + so ≤
            fy ⬝ᵥ D.mhat t + D.β t * Real.sqrt (qinv (design D.lam D.φ D.x t) fy)) ∧
      (∃ α q : V → ℝ, g = ∑ y ∈ T, α y • D.φ y - ∑ y ∈ T, q y • D.φ y ∧
        ∑ y ∈ T, |α y| ≤ κT ∧ (∀ y, 0 ≤ q y) ∧ ∑ y ∈ T, q y = 1) ∧
      D.x t ∈ T ∧
      ∀ y ∈ T, cdScore (design D.lam D.φ D.x t) D.φ D.cost g y ≤
        cdScore (design D.lam D.φ D.x t) D.φ D.cost g (D.x t) := by
    intro t ht
    obtain ⟨P, pst, b, yopt, ysafe, vt, hreach, hP⟩ := hinv t (by omega) ht
    obtain ⟨y, hcfg, -⟩ := hP.toMeasConfig (fun v => (hξ v).ge) hterm (hβ t ht).1.le
    exact ⟨P.T, D.contrast P t pst b y vt, D.sopt t vt, hcfg.hD hξ,
      hcfg.hcase hξ hterm (hβ t ht).1.le hη,
      hcfg.hdict (hhull P t pst b yopt ysafe vt ht hreach hP), hcfg.query_mem,
      hcfg.query_max⟩
  choose! T g so h1 h2 h3 h4 h5 using hstep
  exact growing_cost hlam D.φ D.cost hcost hcmax hφ hLsq hε hB hκ hη s.k D.x T g D.mhat D.β so
    hβ h1 h2 h3 h4 h5

open MeasureTheory in
/-- **Theorem `thm:growing-separation`(a) for runs of the printed algorithm.**  Same model
and statement as `CloseGrow.growingCDJoint_anytime_sound`, with the run a run of `PStep`:
with probability at least `1 - δ`, every run of the printed algorithm reaching a state at
which it returns a certified root action `â` (`R̂_τ^grow(â) ≤ ε`) has `r*(â) ≤ ε` on the full
implicit DAG, with no dependence on `|Z*|`. -/
theorem printedCDJoint_anytime_sound {Ω : Type*} {m0 : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) {σ lam δ ξmax B ε : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hδ : 0 < δ) (hB : 0 ≤ B) (hξm : 0 ≤ ξmax) (hε : 0 ≤ ε)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (φ : V → n → ℝ) (Φ : V → Set (n → ℝ)) (ξ δs μ : V → ℝ) (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ 2) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ z, |δs z| ≤ ξmax)
    (hsound : ∀ v, ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    {η : ℕ → Ω → ℝ} (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μP (ℱ s) (η s) σ)
    (D : Ω → GData G n)
    (hDφ : ∀ ω, (D ω).φ = φ) (hDΦ : ∀ ω, (D ω).Φ = Φ) (hDξ : ∀ ω, (D ω).ξ = ξ)
    (hDlam : ∀ ω, (D ω).lam = lam) (hDε : ∀ ω, (D ω).ε = ε)
    (hpred : ∀ s, Measurable[ℱ s] (fun ω => φ ((D ω).x s)))
    (hm : ∀ ω t, (D ω).mhat t =
      (ridgeDesign lam (fun s : Fin t => φ ((D ω).x s)))⁻¹ *ᵥ
        (∑ s : Fin t, (φ ((D ω).x s) ⬝ᵥ θs + δs ((D ω).x s) + η s ω) • φ ((D ω).x s)))
    (hβ : ∀ ω t, (D ω).β t = Real.sqrt lam * B + σ * Real.sqrt (2 * Real.log (1 / δ) +
      Real.log ((ridgeDesign lam (fun s : Fin t => φ ((D ω).x s))).det /
        lam ^ Fintype.card n)) + ξmax * Real.sqrt t)
    (hslack : ∀ ω k v, ∀ x' ∈ Φ v, (x' - (D ω).xopt k v) ⬝ᵥ (D ω).mhat k +
      (D ω).β k * Real.sqrt (qinv ((D ω).Vm k) (x' - (D ω).xopt k v)) ≤ (D ω).sopt k v)
    (s0 : GSt G) :
    μP {ω | ∃ (s : GSt G) (pst : A → V → V → ℝ) (a : A) (hZ : G.Zall.Nonempty)
        (hS : (G.Sstar a).Nonempty),
        Relation.ReflTransGen (PStep (D ω)) s0 s ∧ (D ω).DualTable s.P s.k pst ∧
        (D ω).Certified s.P s.k pst a ∧ ε < trueRegret G μ a hZ hS} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (growing_anytime_sound (feat := fun s ω => φ ((D ω).x s)) ℱ hσ hlam hδ hB hξm
      (fun s ω => δs ((D ω).x s)) θs hθ (fun s ω => hδs _) hpred hη hsub G hroot φ δs μ hμ)
  rintro ω ⟨s, pst, a, hZ, hS, -, htab, hcert, hlt⟩
  have hgc := (D ω).certified_growCert s.P s.k pst a htab hcert
    (fun v x' hx' => hslack ω s.k v x' (by rw [hDΦ ω] at hx'; exact hx'))
  have hV : (D ω).Vm s.k = ridgeDesign lam (fun t : Fin s.k => φ ((D ω).x t)) := by
    unfold GData.Vm
    rw [hDφ ω, hDlam ω]
    exact design_eq_ridgeDesign lam φ (D ω).x s.k
  rw [hDφ ω, hDΦ ω, hDξ ω, hDε ω, hV, hm ω s.k, hβ ω s.k] at hgc
  exact ⟨s.k, s.P, Φ, ξ, a, ε, hZ, hS, fun v _ z hz => hsound v z hz, hε, hgc, hlt⟩

/-- **Theorem `thm:growing-separation`(b) for the printed algorithm: pruning guarantee.**
Whenever the printed Rule 2 fires (and expands the active challenger `v_t` of the optimistic
root `b`), `D̂(v_t, T(b)) > ε`; so an outside node `v` with `D̂_t^grow(v, T_t(b)) ≤ ε` is
never the node expanded by Rule 2. -/
theorem printedCDJoint_rule2_pruning {D : GData G n} {P : Prefix G} {k : ℕ}
    {pst : A → V → V → ℝ} {b : A} {yopt vt : V} (h : PRule2 D P k pst b yopt vt) :
    D.ε < D.Dhat P k pst b vt ∧ ∀ v, D.Dhat P k pst b v ≤ D.ε → v ≠ vt := by
  have hgt := GData.dhat_gt_of_active (h.notCert b) h.inside h.active
  refine ⟨hgt, ?_⟩
  rintro v hv rfl
  linarith

/-- **Theorem `thm:growing-finite-sample`(b) for the printed algorithm** (with `ε ≥ 0`): under
the gap condition `eq:growing-prune-gap`, `D̂_t^grow(v, T_t(a*)) ≤ ε` for the dual table of
the algorithm (`CloseGrow.growingCDJoint_prune_gap`), and the printed Rule 2 never selects `v`
as the active challenger of `a*` at this state. -/
theorem printedCDJoint_prune_gap (D : GData G n) (hlam : 0 < D.lam) (hξ : ∀ v, D.ξ v = 0)
    (P : Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (htab : D.DualTable P k pst)
    (θs : n → ℝ)
    (hcov : Real.sqrt ((D.mhat k - θs) ⬝ᵥ D.Vm k *ᵥ (D.mhat k - θs)) ≤ D.β k)
    (astar : A) (ystar v : V) (hy : ystar ∈ P.Ta astar) (hv : v ∈ P.O astar)
    (hanchor : D.xopt k v ∈ D.Φ v) {Vstar Δenv δin : ℝ} (hε : 0 ≤ D.ε)
    (hΔ : ∀ x ∈ D.Φ v, x ⬝ᵥ θs ≤ Vstar - Δenv) (hin : D.φ ystar ⬝ᵥ θs = Vstar - δin)
    (hgap : 2 * D.β k * Real.sqrt (qinv (D.Vm k) (D.xopt k v - D.φ ystar)) + D.sopt k v ≤
      Δenv - δin - D.ε) :
    D.Dhat P k pst astar v ≤ D.ε ∧
    ∀ yopt vt, PRule2 D P k pst astar yopt vt → v ≠ vt := by
  have hD := (growingCDJoint_prune_gap D hlam hξ P k pst htab θs hcov astar ystar v hy hv
    hanchor hε hΔ hin hgap).1
  exact ⟨hD, fun yopt vt h => (printedCDJoint_rule2_pruning h).2 v hD⟩

end Printed

/-! ## A genuine run of Growing CD-Joint: one expansion, one measurement, then a certificate

Two root actions `a₁ = inl true`, `a₂ = inl false`, each with one terminal child (`inr true`
with feature `1`, `inr false` with feature `0`); dimension one, `λ = 1`, unit costs,
`ε = 1/2`, `η = 1`, `β ≡ 1`, `m_0 = 0`, `m_1 = 1`, anchors exact, slacks zero.  From the
initial prefix (nothing expanded): Rule 1 fires (`T(b) = ∅`) and expands `a₁`; then no rule
expands (the active challenger is the unexpanded `a₂`, whose anchor has zero slack), nobody is
certified (`D̂ = 1 > 1/2`), and Rule 3 measures the terminal of `a₁`; after the measurement
`D̂ ≤ 0 ≤ ε` and `a₁` is certified.  The same run is a run of the printed algorithm.
-/

section Instance

open Matrix

/-- The point mass at `y0` (as a function, with the decidability instance used by
`CloseGrow.GData.feas_single`). -/
def pointMass {V : Type*} (y0 : V) : V → ℝ := fun y => if y = y0 then 1 else 0

/-- Vertices of the example: `inl a` is the node of root action `a`, `inr a` its terminal. -/
abbrev ExV : Type := Bool ⊕ Bool

/-- The implicit DAG of the example. -/
def exG : Implicit ExV Bool where
  edge u w := ∃ a, u = Sum.inl a ∧ w = Sum.inr a
  act a := Sum.inl a
  term := Set.range Sum.inr

/-- Features: `1` on the side of `a₁`, `0` on the side of `a₂`. -/
def exφ : ExV → Fin 1 → ℝ := fun v _ => if Sum.elim id id v = true then 1 else 0

/-- The data of the example. -/
def exD : GData exG (Fin 1) where
  φ := exφ
  Φ v := {exφ v}
  ξ _ := 0
  lam := 1
  cost _ := 1
  ε := 1 / 2
  η := 1
  x _ := Sum.inr true
  mhat k := fun _ => if k = 0 then 0 else 1
  β _ := 1
  xopt _ := exφ
  sopt _ _ := 0

/-- The initial prefix: the two root actions, nothing expanded. -/
def exP0 : Prefix exG where
  Vt := Set.range Sum.inl
  X := ∅
  X_sub := Set.empty_subset _
  X_nonterm := fun v hv => (Set.notMem_empty v hv).elim
  act_mem := fun a => ⟨a, rfl⟩
  expose := fun v hv => (Set.notMem_empty v hv).elim

lemma exP0_sink (a : Bool) : exP0.sink (Sum.inl a) := ⟨⟨a, rfl⟩, fun h => Set.notMem_empty _ h⟩

lemma ex_nt (a : Bool) : (Sum.inl a : ExV) ∉ exG.term := by
  rintro ⟨b, hb⟩
  exact Sum.inr_ne_inl hb

/-- The prefix after expanding `a₁`. -/
def exP1 : Prefix exG := exP0.expand (Sum.inl true) (exP0_sink true) (ex_nt true)

lemma exP1_sink (v : ExV) : exP1.sink v ↔ v = Sum.inl false ∨ v = Sum.inr true := by
  constructor
  · rintro ⟨hV, hX⟩
    rcases hV with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩
    · cases a
      · exact Or.inl rfl
      · exact (hX (Or.inl rfl)).elim
    · cases ha
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inl ⟨false, rfl⟩, ?_⟩
      rintro (h | h)
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact Set.notMem_empty _ h
    · refine ⟨Or.inr ⟨true, rfl, rfl⟩, ?_⟩
      rintro (h | h)
      · exact Sum.inr_ne_inl h
      · exact Set.notMem_empty _ h

lemma exP1_Et {u w : ExV} (h : exP1.Et u w) : u = Sum.inl true ∧ w = Sum.inr true := by
  obtain ⟨hX, a, rfl, rfl⟩ := h
  rcases hX with h | h
  · cases h
    exact ⟨rfl, rfl⟩
  · exact (Set.notMem_empty _ h).elim

lemma exP1_reach {a : Bool} {v : ExV} (h : exP1.reach a v) :
    v = Sum.inl a ∨ (a = true ∧ v = Sum.inr true) := by
  unfold Prefix.reach at h
  induction h with
  | refl => exact Or.inl rfl
  | tail hab hbc ih =>
    obtain ⟨hb, hc⟩ := exP1_Et hbc
    rcases ih with h | ⟨-, h⟩
    · rw [hb] at h
      cases h
      exact Or.inr ⟨rfl, hc⟩
    · rw [hb] at h
      cases h

lemma exP1_reach_true : exP1.reach true (Sum.inr true) :=
  Relation.ReflTransGen.single ⟨Or.inl rfl, true, rfl, rfl⟩

lemma exP1_Ta (a : Bool) (y : ExV) : y ∈ exP1.Ta a ↔ a = true ∧ y = Sum.inr true := by
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hs, ht, hr⟩
    obtain ⟨b, rfl⟩ := ht
    rcases exP1_reach hr with h | h
    · exact (Sum.inr_ne_inl h).elim
    · exact h
  · rintro ⟨rfl, rfl⟩
    exact ⟨(exP1_sink _).mpr (Or.inr rfl), ⟨true, rfl⟩, exP1_reach_true⟩

lemma ex_mem : (Sum.inr true : ExV) ∈ exP1.Ta true := (exP1_Ta _ _).mpr ⟨rfl, rfl⟩

lemma exP1_Ta_true : exP1.Ta true = {Sum.inr true} := by
  ext y
  rw [exP1_Ta]
  simp

lemma exP1_Ta_false : ¬ (exP1.Ta false).Nonempty := by
  rintro ⟨y, hy⟩
  exact absurd ((exP1_Ta _ _).mp hy).1 (by decide)

lemma exP1_O (v : ExV) : v ∈ exP1.O true ↔ v = Sum.inl false := by
  simp only [Prefix.O, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hs, hr⟩
    rcases (exP1_sink v).mp hs with h | h
    · exact h
    · exact (hr (h ▸ exP1_reach_true)).elim
  · rintro rfl
    refine ⟨(exP1_sink _).mpr (Or.inl rfl), fun hr => ?_⟩
    rcases exP1_reach hr with h | ⟨-, h⟩
    · exact absurd (Sum.inl.inj h) (by decide)
    · exact Sum.inl_ne_inr h

lemma exP1_T (y : ExV) : y ∈ exP1.T ↔ y = Sum.inr true := by
  simp only [Prefix.T, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hs, ht⟩
    rcases (exP1_sink y).mp hs with h | h
    · obtain ⟨b, hb⟩ := ht
      rw [h] at hb
      exact (Sum.inr_ne_inl hb).elim
    · exact h
  · rintro rfl
    exact ⟨(exP1_sink _).mpr (Or.inr rfl), ⟨true, rfl⟩⟩

lemma exP0_Ta (a : Bool) : ¬ (exP0.Ta a).Nonempty := by
  rintro ⟨y, hy⟩
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and] at hy
  obtain ⟨⟨⟨c, rfl⟩, -⟩, ⟨b, hb⟩, -⟩ := hy
  exact Sum.inr_ne_inl hb

lemma exξ (v : ExV) : exD.ξ v = 0 := rfl

lemma exVm0 : exD.Vm 0 = 1 := by simp [GData.Vm, exD, design]

lemma exOV0 (v : ExV) : exD.OV 0 v = if Sum.elim id id v = true then 1 else 0 := by
  have h : exD.OV 0 v = Real.sqrt (qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (exφ v)) := by
    unfold GData.OV
    rw [exVm0]
    simp [exD, dotProduct]
  rw [h]
  have e : exφ v = fun _ => (if Sum.elim id id v = true then (1 : ℝ) else 0) := rfl
  rw [e, qinv_one_fin1]
  split_ifs <;> simp

lemma exOV0_le (v : ExV) : exD.OV 0 v ≤ 1 := by
  rw [exOV0]
  split_ifs <;> norm_num

lemma exOV0_one (v : ExV) (h : Sum.elim id id v = true) : exD.OV 0 v = 1 := by
  rw [exOV0, ifp h]

/-- The dual table of the example: the point mass at the terminal of `a₁`. -/
def exPst : Bool → ExV → ExV → ℝ := fun _ _ => pointMass (Sum.inr true)

lemma ex_feas (v : ExV) : Feas exP1 true (exPst true v) := GData.feas_single ex_mem

lemma ex_mix (q : ExV → ℝ) (hq : Feas exP1 true q) :
    exD.mix exP1 true q = exφ (Sum.inr true) := by
  have h1 : q (Sum.inr true) = 1 := by
    have := hq.2
    rw [exP1_Ta_true, sum_singleton] at this
    exact this
  unfold GData.mix
  rw [exP1_Ta_true, sum_singleton, h1, one_smul]
  rfl

lemma ex_table (k : ℕ) : exD.DualTable exP1 k exPst := by
  intro a v hv hT
  obtain ⟨y, hy⟩ := hT
  obtain rfl : a = true := ((exP1_Ta a y).mp hy).1
  refine ⟨ex_feas v, fun q hq => le_of_eq ?_⟩
  rw [GData.obj_real exξ, GData.obj_real exξ, ex_mix _ (ex_feas v), ex_mix q hq]

lemma exDhat (k : ℕ) : exD.Dhat exP1 k exPst true (Sum.inl false) =
    -(exD.mhat k 0) + exD.β k * Real.sqrt (qinv (exD.Vm k) (fun _ => -1)) := by
  have hg : exD.xopt k (Sum.inl false) - exφ (Sum.inr true) = fun _ => (-1 : ℝ) := by
    funext i
    simp [exD, exφ]
  have hs : exD.sopt k (Sum.inl false) = 0 := rfl
  unfold GData.Dhat
  rw [GData.obj_real exξ, ex_mix _ (ex_feas (Sum.inl false)), hg, hs, add_zero]
  congr 1
  simp [dotProduct]

lemma exDhat0 : exD.Dhat exP1 0 exPst true (Sum.inl false) = 1 := by
  rw [exDhat, exVm0, qinv_one_fin1]
  simp [exD]

lemma exDhat1 : exD.Dhat exP1 1 exPst true (Sum.inl false) ≤ 0 := by
  rw [exDhat]
  have hq : qinv (exD.Vm 1) (fun _ => (-1 : ℝ)) ≤ 1 := by
    have h := (design_coercive (1 : ℝ) exφ (fun _ => (Sum.inr true : ExV)) 1).qinv_le one_pos
      (fun _ => (-1 : ℝ))
    have e : (fun _ : Fin 1 => (-1 : ℝ)) ⬝ᵥ (fun _ => (-1 : ℝ)) / 1 = 1 := by
      simp [dotProduct]
    rw [e] at h
    exact h
  have hs := Real.sqrt_le_one.mpr hq
  have hm : exD.mhat 1 0 = 1 := by simp [exD]
  have hb : exD.β 1 = 1 := rfl
  rw [hm, hb]
  linarith

lemma ex_notCert0 (a : Bool) : ¬ exD.Certified exP1 0 exPst a := by
  rintro ⟨hT, hD⟩
  cases a
  · exact exP1_Ta_false hT
  · have h := hD _ ((exP1_O _).mpr rfl)
    have hε : exD.ε = 1 / 2 := rfl
    rw [exDhat0, hε] at h
    norm_num at h

lemma ex_cert1 : exD.Certified exP1 1 exPst true := by
  refine ⟨⟨_, ex_mem⟩, fun v hv => ?_⟩
  rw [(exP1_O v).mp hv]
  have hε : exD.ε = 1 / 2 := rfl
  rw [hε]
  linarith [exDhat1]

lemma ex_rule1 : exD.Rule1 exP0 0 exPst true (Sum.inl true) where
  table := fun a v _ hT => (exP0_Ta a hT).elim
  notCert := fun a h => exP0_Ta a h.1
  opt := ⟨exP0_sink true, Relation.ReflTransGen.refl,
    fun v _ => (exOV0_le v).trans_eq (exOV0_one _ rfl).symm⟩
  frontier := ex_nt true
  trigger := Or.inl (exP0_Ta true)

lemma ex_wstat_nonneg : 0 ≤ exD.wstat exP1 0 exPst true (Sum.inl false) := by
  unfold GData.wstat
  have hb : exD.β 0 = 1 := rfl
  rw [hb, one_mul]
  exact Real.sqrt_nonneg _

lemma ex_rule2_off : ¬ ((Sum.inl false : ExV) ∉ exG.term ∧
    exD.η * exD.wstat exP1 0 exPst true (Sum.inl false) < exD.sopt 0 (Sum.inl false)) := by
  rintro ⟨-, h2⟩
  have e1 : exD.η = 1 := rfl
  have e2 : exD.sopt 0 (Sum.inl false) = 0 := rfl
  rw [e1, e2] at h2
  linarith [ex_wstat_nonneg]

lemma ex_meas : exD.MeasConfig exP1 0 exPst true (Sum.inr true) (Sum.inl false) where
  table := ex_table 0
  notCert := ex_notCert0
  opt := ⟨(exP1_sink _).mpr (Or.inr rfl), exP1_reach_true,
    fun v _ => (exOV0_le v).trans_eq (exOV0_one _ rfl).symm⟩
  inside := ⟨_, ex_mem⟩
  active := ⟨(exP1_O _).mpr rfl, fun v hv => by rw [(exP1_O v).mp hv]⟩
  rule1_off := fun h => h.1 ⟨true, rfl⟩
  rule2_off := ex_rule2_off
  query_mem := (exP1_T _).mpr rfl
  query_max := fun y hy => by
    rw [(exP1_T y).mp hy]
    exact le_rfl

/-- **A genuine run of Algorithm Growing CD-Joint (`CloseGrow.GStep`)** with one expansion
(Rule 1, `T(b) = ∅`) and one measurement (Rule 3) before certification: no root is certified
at the initial state nor before the measurement, and `a₁` is certified (with a valid dual
table) after it.  In particular `GData.MeasConfig` is satisfiable. -/
theorem exRun_GStep :
    GStep exD ⟨exP0, 0⟩ ⟨exP1, 0⟩ ∧ GStep exD ⟨exP1, 0⟩ ⟨exP1, 1⟩ ∧
    Relation.ReflTransGen (GStep exD) ⟨exP0, 0⟩ ⟨exP1, 1⟩ ∧
    exD.Rule1 exP0 0 exPst true (Sum.inl true) ∧
    exD.MeasConfig exP1 0 exPst true (Sum.inr true) (Sum.inl false) ∧
    (∀ a, ¬ exD.Certified exP0 0 exPst a) ∧ (∀ a, ¬ exD.Certified exP1 0 exPst a) ∧
    exD.DualTable exP1 1 exPst ∧ exD.Certified exP1 1 exPst true := by
  have s1 : GStep exD ⟨exP0, 0⟩ ⟨exP1, 0⟩ := GStep.rule1 ex_rule1
  have s2 : GStep exD ⟨exP1, 0⟩ ⟨exP1, 1⟩ := GStep.rule3 ex_meas
  exact ⟨s1, s2, (Relation.ReflTransGen.single s1).tail s2, ex_rule1, ex_meas,
    ex_rule1.notCert, ex_notCert0, ex_table 1, ex_cert1⟩

/-- The hull hypothesis of `thm:growing-finite-sample`(a) holds on the example with
`κ_T = 1` at every state whose materialised terminals contain the queried terminal. -/
lemma ex_hull (P : Prefix exG) (k : ℕ) (vt : ExV) (hx : (Sum.inr true : ExV) ∈ P.T) :
    ∃ α : ExV → ℝ, exD.xopt k vt = ∑ y ∈ P.T, α y • exD.φ y ∧ ∑ y ∈ P.T, |α y| ≤ 1 := by
  refine ⟨fun y => if y = Sum.inr true then exφ vt 0 else 0, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem _ hx (fun y _ hne => by simp [hne])]
    funext i
    simp [exD, exφ]
  · rw [Finset.sum_eq_single_of_mem _ hx (fun y _ hne => by simp [hne])]
    rcases vt with (_ | _) | (_ | _) <;> simp [exφ]

lemma ex_hφ (x : ExV) : exD.φ x ⬝ᵥ exD.φ x ≤ 1 := by
  rcases x with (_ | _) | (_ | _) <;> simp [exD, exφ, dotProduct]

/-- **`CloseGrow.growingCDJoint_cost` with every hypothesis discharged** on the run
`exRun_GStep` (`λ = c_max = L² = B = κ_T = 1`): the hypotheses of the cost theorem are
jointly satisfiable on a run that contains a measurement step. -/
theorem exRun_cost :
    ∑ t ∈ range 1, exD.cost (exD.x t) ≤
      4 * ((1 : ℝ) + 1) ^ 2 * (1 + exD.η) ^ 2 * 1 * (1 + 1 / exD.lam) * 1 ^ 2 / exD.ε ^ 2 *
        Real.log ((design exD.lam exD.φ exD.x 1).det / exD.lam ^ Fintype.card (Fin 1)) :=
  growingCDJoint_cost exD (show (0 : ℝ) < 1 from one_pos) (cmax := 1) (Lsq := 1) (B := 1)
    (κT := 1) (fun x => ⟨show (0 : ℝ) < 1 from one_pos, show (1 : ℝ) ≤ 1 from le_rfl⟩) one_pos
    ex_hφ zero_le_one (show (0 : ℝ) < 1 / 2 by norm_num) one_pos zero_le_one
    (show (0 : ℝ) ≤ 1 from zero_le_one) exξ (fun k z _ => ⟨rfl, rfl⟩)
    (s0 := ⟨exP0, 0⟩) (s := ⟨exP1, 1⟩) exRun_GStep.2.2.1 rfl
    (fun t _ => ⟨show (0 : ℝ) < 1 from one_pos, show (1 : ℝ) ≤ 1 from le_rfl⟩)
    (fun P k pst b yopt vt _ _ hcfg => ex_hull P k vt hcfg.query_mem)

lemma ex_prule1 : PRule1 exD exP0 0 exPst true (Sum.inl true) (Sum.inl true) where
  table := fun a v _ hT => (exP0_Ta a hT).elim
  notCert := fun a h => exP0_Ta a h.1
  opt := ⟨exP0_sink true, Relation.ReflTransGen.refl,
    fun v _ => (exOV0_le v).trans_eq (exOV0_one _ rfl).symm⟩
  best := ⟨by
    simp only [Prefix.Fa, mem_filter, mem_univ, true_and]
    exact ⟨exP0_sink true, ex_nt true, Relation.ReflTransGen.refl⟩,
    fun u _ => (exOV0_le u).trans_eq (exOV0_one _ rfl).symm⟩
  trigger := Or.inl (exP0_Ta true)

lemma ex_childPath : ChildPath exD 0 true exP0 (Sum.inl true) exP1 :=
  ChildPath.last (exP0_sink true) (ex_nt true) (fun hsub => exP0_Ta true ⟨_, hsub ex_mem⟩)

lemma ex_pmeas : PMeas exD exP1 0 exPst true (Sum.inr true) (Sum.inr true) (Sum.inl false) where
  table := ex_table 0
  notCert := ex_notCert0
  opt := ⟨(exP1_sink _).mpr (Or.inr rfl), exP1_reach_true,
    fun v _ => (exOV0_le v).trans_eq (exOV0_one _ rfl).symm⟩
  inside := ⟨_, ex_mem⟩
  safe := ⟨ex_mem, fun y _ => (exOV0_le y).trans_eq (exOV0_one _ rfl).symm⟩
  active := ⟨(exP1_O _).mpr rfl, fun v hv => by rw [(exP1_O v).mp hv]⟩
  rule1_off := fun h => by
    have h1 := h.1
    have hm : exD.mhat 0 = 0 := by
      funext i
      simp [exD]
    have hε : exD.ε = 1 / 2 := rfl
    rw [hm, dotProduct_zero, hε] at h1
    norm_num at h1
  rule2_off := ex_rule2_off
  query_mem := (exP1_T _).mpr rfl
  query_max := fun y hy => by
    rw [(exP1_T y).mp hy]
    exact le_rfl

/-- **The same run is a run of the printed algorithm** (`PStep`): the printed Rule 1
(`T(b) = ∅`, child path of length one ending with a new terminal) and a printed Rule-3
measurement, then certification. -/
theorem exRun_PStep :
    PStep exD ⟨exP0, 0⟩ ⟨exP1, 0⟩ ∧ PStep exD ⟨exP1, 0⟩ ⟨exP1, 1⟩ ∧
    Relation.ReflTransGen (PStep exD) ⟨exP0, 0⟩ ⟨exP1, 1⟩ ∧
    PRule1 exD exP0 0 exPst true (Sum.inl true) (Sum.inl true) ∧
    ChildPath exD 0 true exP0 (Sum.inl true) exP1 ∧
    PMeas exD exP1 0 exPst true (Sum.inr true) (Sum.inr true) (Sum.inl false) ∧
    (∀ a, ¬ exD.Certified exP0 0 exPst a) ∧ (∀ a, ¬ exD.Certified exP1 0 exPst a) ∧
    exD.DualTable exP1 1 exPst ∧ exD.Certified exP1 1 exPst true := by
  have s1 : PStep exD ⟨exP0, 0⟩ ⟨exP1, 0⟩ := PStep.rule1 ex_prule1 ex_childPath
  have s2 : PStep exD ⟨exP1, 0⟩ ⟨exP1, 1⟩ := PStep.rule3 ex_pmeas
  exact ⟨s1, s2, (Relation.ReflTransGen.single s1).tail s2, ex_prule1, ex_childPath, ex_pmeas,
    ex_prule1.notCert, ex_notCert0, ex_table 1, ex_cert1⟩

/-- **`printedCDJoint_cost` with every hypothesis discharged** on the run `exRun_PStep`. -/
theorem exRun_cost_printed :
    ∑ t ∈ range 1, exD.cost (exD.x t) ≤
      4 * ((1 : ℝ) + 1) ^ 2 * (1 + exD.η) ^ 2 * 1 * (1 + 1 / exD.lam) * 1 ^ 2 / exD.ε ^ 2 *
        Real.log ((design exD.lam exD.φ exD.x 1).det / exD.lam ^ Fintype.card (Fin 1)) :=
  printedCDJoint_cost exD (show (0 : ℝ) < 1 from one_pos) (cmax := 1) (Lsq := 1) (B := 1)
    (κT := 1) (fun x => ⟨show (0 : ℝ) < 1 from one_pos, show (1 : ℝ) ≤ 1 from le_rfl⟩) one_pos
    ex_hφ zero_le_one (show (0 : ℝ) < 1 / 2 by norm_num) one_pos zero_le_one
    (show (0 : ℝ) ≤ 1 from zero_le_one) exξ (fun k z _ => ⟨rfl, rfl⟩)
    (s0 := ⟨exP0, 0⟩) (s := ⟨exP1, 1⟩) exRun_PStep.2.2.1 rfl
    (fun t _ => ⟨show (0 : ℝ) < 1 from one_pos, show (1 : ℝ) ≤ 1 from le_rfl⟩)
    (fun P k pst b yopt ysafe vt _ _ hcfg => ex_hull P k vt hcfg.query_mem)

end Instance

/-! ## `thm:joint-lower-bound`(b): lower and upper bound on one address-box family -/

section AddressBoxFinal

open MeasureTheory ProbabilityTheory

/-- Every box expanded by the interleaved policy is the decoded box: on every oracle (every
sample point) the policy makes at most one expansion. -/
lemma abAlg_expand_unique {d : ℕ} (O : List (ABQ d) → ABQ d → ℝ) (n : ℕ) (i : Fin d → Bool)
    (h : Issued ABQ.isStop O (abAlg d n) (ABQ.expand i)) : i = abHat O n := by
  obtain ⟨hM, hE, hR, hS, hns⟩ := abAlg_schedule O n
  obtain ⟨m, hm, hnsm⟩ := h
  have hm2 : m ≤ n * d + 2 := by
    by_contra hlt
    exact hnsm (n * d + 2) (by omega) (by rw [hS]; exact trivial)
  rcases Nat.lt_or_ge m (n * d) with h | h
  · rw [hM m h] at hm
    exact absurd hm (by simp)
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [← h', hE] at hm
      exact (ABQ.expand.inj hm).symm
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h') with h'' | h''
      · rw [← h'', hR] at hm
        exact absurd hm (by simp)
      · have : m = n * d + 2 := by omega
        rw [this, hS] at hm
        exact absurd hm (by simp)

/-- The interleaved policy measures only in the first `n d` rounds. -/
lemma abAlg_meas_only {d : ℕ} (O : List (ABQ d) → ABQ d → ℝ) (n t : ℕ)
    (h : ABQ.isMeas (queryAt O (abAlg d n) t)) : t < n * d := by
  by_contra hlt
  have hl := (run_length O (abAlg d n) t).1
  have hq : queryAt O (abAlg d n) t = abAlg d n (run O (abAlg d n) t).2 := rfl
  rw [hq, abAlg_eq, difn (by rw [hl]; exact hlt)] at h
  split_ifs at h <;> exact h

/-- The per-bit sample size of the interleaved policy, `max(1, ⌈8σ² log(2d/δ)⌉)`. -/
def abN (d : ℕ) (v δ : ℝ) : ℕ := max 1 ⌈8 * v * Real.log (2 * d / δ)⌉₊

/-- **Theorem `thm:joint-lower-bound`(b), both bounds on one family.**  The family is the
noisy address-box family of `CloseGrow` with `M = 2^d` boxes and i.i.d. `N(0, σ²)` measurement
noise (`v = σ²`): the all-zero instances `abOracle ξ j 0` (address `j`) and the instances with
address `i` and box `i` flipped.  `δ`-correctness means: output `stop false` (the all-zero
answer) with probability `≥ 1 - δ` on every all-zero instance and `≤ δ` on every flipped
instance.

* **Lower bound.**  Every `δ`-correct discovery-first policy (every expansion is issued before
  any measurement) expands at least `2^d (1 - 2δ)` boxes in expectation on every all-zero
  instance (`NewGrow.address_box_discovery_first`, whose hypotheses `haddr`, `hflip` are
  discharged by `CloseGrow.addressBox_family`).
* **Upper bound.**  The interleaved policy `abAlg` with `n = abN d σ² δ` samples per address
  bit is `δ`-correct in the same sense on the same family, makes at most one expansion on
  every sample point (the decoded box), measures only in the first `n d` rounds, and
  `n d ≤ d (2 + 8σ² log(2d/δ)) = O(d log(d/δ))`.

So interleaving is exponentially cheaper in expansions than discovery-first. -/
theorem joint_lower_bound_addressBox {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P) {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ alg : Ω → List ℝ → ABQ d,
      (∀ j ω i,
        Issued ABQ.isStop (abOracle (fun t => ξ t ω) j (fun _ => false)) (alg ω)
          (ABQ.expand i) →
        Issued (fun q => ABQ.isStop q ∨ ABQ.isMeas q)
          (abOracle (fun t => ξ t ω) j (fun _ => false)) (alg ω) (ABQ.expand i)) →
      (∀ i, P {ω | ¬ Issued ABQ.isStop (abOracle (fun t => ξ t ω) i (fun _ => false)) (alg ω)
        (ABQ.stop false)} ≤ ENNReal.ofReal δ) →
      (∀ i, P {ω | Issued ABQ.isStop
        (abOracle (fun t => ξ t ω) i (fun i' => decide (i' = i))) (alg ω)
        (ABQ.stop false)} ≤ ENNReal.ofReal δ) →
      ∀ j, (2 : ℝ) ^ d * (1 - 2 * δ) ≤
        ∑ i, (P {ω | Issued ABQ.isStop (abOracle (fun t => ξ t ω) j (fun _ => false))
          (alg ω) (ABQ.expand i)}).toReal) ∧
    (∀ i, P {ω | ¬ Issued ABQ.isStop (abOracle (fun t => ξ t ω) i (fun _ => false))
      (abAlg d (abN d v δ)) (ABQ.stop false)} ≤ ENNReal.ofReal δ) ∧
    (∀ i, P {ω | Issued ABQ.isStop
      (abOracle (fun t => ξ t ω) i (fun i' => decide (i' = i))) (abAlg d (abN d v δ))
      (ABQ.stop false)} ≤ ENNReal.ofReal δ) ∧
    (∀ (O : List (ABQ d) → ABQ d → ℝ) (i : Fin d → Bool),
      Issued ABQ.isStop O (abAlg d (abN d v δ)) (ABQ.expand i) → i = abHat O (abN d v δ)) ∧
    (∀ (O : List (ABQ d) → ABQ d → ℝ) (t : ℕ),
      ABQ.isMeas (queryAt O (abAlg d (abN d v δ)) t) → t < abN d v δ * d) ∧
    ((d * abN d v δ : ℕ) : ℝ) ≤ d * (2 + 8 * v * Real.log (2 * d / δ)) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hb := address_budget hd hvpos hδ hδ1
  have hn : 1 ≤ abN d v δ := le_max_left _ _
  have key : ∀ (j : Fin d → Bool) (box : (Fin d → Bool) → Bool),
      P.real {ω | ¬ (Issued ABQ.isStop (abOracle (fun t => ξ t ω) j box) (abAlg d (abN d v δ))
          (ABQ.stop (box j)) ∧
        queryAt (abOracle (fun t => ξ t ω) j box) (abAlg d (abN d v δ)) (abN d v δ * d) =
          ABQ.expand j ∧
        ∀ i, Issued ABQ.isStop (abOracle (fun t => ξ t ω) j box) (abAlg d (abN d v δ))
          (ABQ.expand i) → i = j)} ≤ δ :=
    fun j box => address_box_interleaved P ξ hv hind hlaw hn hb.1 j box
  refine ⟨?_, ?_, ?_, fun O i h => abAlg_expand_unique O _ i h,
    fun O t h => abAlg_meas_only O _ t h, hb.2⟩
  · intro alg hfirst hcorr hcorr' j
    have h := address_box_discovery_first P ABQ.isStop ABQ.isMeas ABQ.expand
      (fun i ω => abOracle (fun t => ξ t ω) i (fun _ => false))
      (fun i ω => abOracle (fun t => ξ t ω) i (fun i' => decide (i' = i))) alg (ABQ.stop false)
      (fun i j ω past q hq => (addressBox_family _).1 i j past q hq)
      (fun i ω past q hne => (addressBox_family _).2 i past q hne)
      hfirst hδ.le hcorr hcorr' j
    have hc : (Fintype.card (Fin d → Bool) : ℝ) = 2 ^ d := by simp
    rw [hc] at h
    exact h
  · intro i
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans
      (key i (fun _ => false))
    intro ω hω hgood
    exact hω hgood.1
  · intro i
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans
      (key i (fun i' => decide (i' = i)))
    intro ω hω hgood
    have := issued_unique ABQ.isStop _ _ hω hgood.1 trivial trivial
    simp at this

end AddressBoxFinal

/-! ## `thm:discovery-lower-bound`(b): soundness of the policy on arbitrary private means -/

section PlantedSound

open MeasureTheory ProbabilityTheory

variable {N : ℕ} {Node R : Type*}

/-- If the policy issues the certifying stop `stop z_in`, its test `ub - lb ≤ ε` passed. -/
lemma certAlg_stop_zin_test (O : List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (a1 a2 : Node) (val : R → ℝ) (n : ℕ) (r ε : ℝ)
    (h : Issued Query.isStop O (certAlg a1 a2 val n r ε) (Query.stop PTerm.zin)) :
    (avgAt val n (run O (certAlg a1 a2 val n r ε) (2 + 2 * n)).2 (2 + n) + r) -
      (avgAt val n (run O (certAlg a1 a2 val n r ε) (2 + 2 * n)).2 2 - r) ≤ ε := by
  by_contra htest
  obtain ⟨-, -, -, -, hns, -⟩ := certAlg_schedule O a1 a2 val n r ε
  have hq : queryAt O (certAlg a1 a2 val n r ε) (2 + 2 * n) = Query.stop PTerm.zout := by
    rw [certAlg_query, certAlg_eq]
    rw [(run_length O _ _).1, ifn (by omega), ifn (by omega), ifn (by omega),
      ifn (by omega), ifn htest]
  have h2 : Issued Query.isStop O (certAlg a1 a2 val n r ε) (Query.stop PTerm.zout) :=
    ⟨2 + 2 * n, hq, hns⟩
  have h3 := issued_unique Query.isStop O _ h h2 trivial trivial
  cases h3

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Theorem `thm:discovery-lower-bound`(b), `δ`-soundness of the certification policy on
instances with arbitrary private means.**  The oracle is the planted oracle of an instance
with *any* terminal means `μ` (i.i.d. `N(0, σ²)` measurement noise, `v = σ²`), the radius is
any `r ≥ 0` with `4 exp(-n r² / (2σ²)) ≤ δ`.  The probability that the policy issues the
certifying stop `stop z_in` while its evidence is not a valid `ε`-certificate (valid upper
bound on `μ(z_out)`, valid lower bound on `μ(z_in)`, `ub - lb ≤ ε`) is at most `δ`.  This is
`NewGrow.planted_two_arm` applied with the tolerance `max(ε, μ(z_out) + 4r - μ(z_in))`, for
which its gap hypothesis always holds; the test `ub - lb ≤ ε` is read off the transcript
(`certAlg_stop_zin_test`). -/
theorem certAlg_sound_evidence (P : Measure Ω) [IsProbabilityMeasure P] (parent : Fin N → Node)
    (a1 a2 : Node) (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ} (hn : 1 ≤ n) {r ε δ : ℝ} (hr : 0 ≤ r)
    (hδ : 4 * Real.exp (-(n * r ^ 2 / (2 * v))) ≤ δ) (μ : PTerm N → ℝ) :
    P.real {ω | Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ)
          (certAlg a1 a2 val n r ε) (Query.stop PTerm.zin) ∧
        ¬ (μ PTerm.zout ≤ plantedUB ξ μ n r ω ∧ plantedLB ξ μ n r ω ≤ μ PTerm.zin ∧
          plantedUB ξ μ n r ω - plantedLB ξ μ n r ω ≤ ε)} ≤ δ := by
  have hindI : iIndepFun (fun i ω => μ PTerm.zin + ξ (2 + i) ω) P :=
    (hind.precomp (g := fun i : ℕ => 2 + i) (fun a b h => by simpa using h)).comp
      (fun _ x => μ PTerm.zin + x) (fun _ => measurable_const_add _)
  have hindO : iIndepFun (fun i ω => μ PTerm.zout + ξ (2 + n + i) ω) P :=
    (hind.precomp (g := fun i : ℕ => 2 + n + i) (fun a b h => by simpa using h)).comp
      (fun _ x => μ PTerm.zout + x) (fun _ => measurable_const_add _)
  have hlawI : ∀ i, HasLaw (fun ω => μ PTerm.zin + ξ (2 + i) ω)
      (gaussianReal (μ PTerm.zin) v) P := by
    intro i
    have h := gaussianReal_const_add (hlaw (2 + i)) (μ PTerm.zin)
    rwa [zero_add] at h
  have hlawO : ∀ i, HasLaw (fun ω => μ PTerm.zout + ξ (2 + n + i) ω)
      (gaussianReal (μ PTerm.zout) v) P := by
    intro i
    have h := gaussianReal_const_add (hlaw (2 + n + i)) (μ PTerm.zout)
    rwa [zero_add] at h
  have hgap : μ PTerm.zout + 4 * r ≤
      μ PTerm.zin + max ε (μ PTerm.zout + 4 * r - μ PTerm.zin) := by
    linarith [le_max_right ε (μ PTerm.zout + 4 * r - μ PTerm.zin)]
  have key := planted_two_arm (P := P) hv hindI hlawI hindO hlawO hn hr hgap hδ
  refine (measureReal_mono (fun ω hω => ?_)).trans key
  intro hgood
  refine hω.2 ⟨hgood.1, hgood.2.1, ?_⟩
  have htest := certAlg_stop_zin_test _ a1 a2 val n r ε hω.1
  obtain ⟨e1, e2⟩ := certAlg_avgs a1 a2 val n r ε parent (base ω) (meas ω) μ
    (fun k => ξ k ω) (hval ω)
  rw [e1, e2] at htest
  exact htest

/-- **`δ`-soundness, gap form.**  On an instance whose private means have a wrong gap
(`μ(z_out) - μ(z_in) > ε`), the policy issues the certifying stop with probability at most
`δ`. -/
theorem certAlg_sound_gap (P : Measure Ω) [IsProbabilityMeasure P] (parent : Fin N → Node)
    (a1 a2 : Node) (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ} (hn : 1 ≤ n) {r ε δ : ℝ} (hr : 0 ≤ r)
    (hδ : 4 * Real.exp (-(n * r ^ 2 / (2 * v))) ≤ δ) (μ : PTerm N → ℝ)
    (hwrong : ε < μ PTerm.zout - μ PTerm.zin) :
    P.real {ω | Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ)
          (certAlg a1 a2 val n r ε) (Query.stop PTerm.zin)} ≤ δ := by
  refine (measureReal_mono (fun ω hω => ?_)).trans
    (certAlg_sound_evidence P parent a1 a2 base meas val ξ hv hind hlaw hval hn hr hδ μ
      (ε := ε))
  refine ⟨hω, ?_⟩
  rintro ⟨hub, hlb, hcert⟩
  linarith

/-- **`δ`-soundness, regret form.**  `G` is a planted-family DAG as in
`CloseGrow.planted_root_certification`, with *arbitrary* terminal means `μV` (private means
`μ(z_in)`, `μ(z_out)` arbitrary, anything on `P_D`).  The probability that the policy issues
the certifying stop for `a₁` while `r*(a₁) > ε` on the full implicit DAG is at most `δ`. -/
theorem certAlg_sound_regret {V : Type*} [Fintype V] (G : Implicit V Bool)
    (zinV zoutV p : V)
    (h1 : ∀ u, G.edge (G.act true) u ↔ u = zinV ∨ u = p)
    (h2 : ∀ u, G.edge (G.act false) u ↔ u = zoutV ∨ u = p)
    (hat : G.act true ∉ G.term) (haf : G.act false ∉ G.term) (hzin : zinV ∈ G.term)
    (hleaf : ∀ u, ¬ G.edge zoutV u) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar true).Nonempty)
    (P : Measure Ω) [IsProbabilityMeasure P] (parent : Fin N → Node)
    (a1 a2 : Node) (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ} (hn : 1 ≤ n) {r ε δ : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hδ : 4 * Real.exp (-(n * r ^ 2 / (2 * v))) ≤ δ) (μ : PTerm N → ℝ)
    (μV : V → ℝ) (hVin : μV zinV = μ PTerm.zin) (hVout : μV zoutV = μ PTerm.zout) :
    P.real {ω | Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ)
          (certAlg a1 a2 val n r ε) (Query.stop PTerm.zin) ∧
        ε < trueRegret G μV true hZ hS} ≤ δ := by
  refine (measureReal_mono (fun ω hω => ?_)).trans
    (certAlg_sound_evidence P parent a1 a2 base meas val ξ hv hind hlaw hval hn hr hδ μ
      (ε := ε))
  refine ⟨hω.1, ?_⟩
  rintro ⟨hub, hlb, hcert⟩
  obtain ⟨hO, hTa⟩ := planted_outside G zinV zoutV p h1 h2 hat haf hzin
  have := two_point_certificate _ hroot true zinV zoutV hO hTa hleaf μV hε
    (hVout ▸ hub) (hVin ▸ hlb) hcert hZ hS
  linarith [hω.2]

/-- The radius `7/40` with `n ≥ (3200/49) σ² log(4/δ)` meets the confidence requirement. -/
lemma planted_radius_ok {v : NNReal} (hv : v ≠ 0) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hsize : 3200 / 49 * (v : ℝ) * Real.log (4 / δ) ≤ n) :
    4 * Real.exp (-(n * (7 / 40 : ℝ) ^ 2 / (2 * v))) ≤ δ := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  refine planted_sample_size hvpos (by norm_num) hδ ?_
  have e : 2 * (v : ℝ) * Real.log (4 / δ) / (7 / 40 : ℝ) ^ 2 =
      3200 / 49 * (v : ℝ) * Real.log (4 / δ) := by
    field_simp
    ring
  rw [e]
  exact hsize

end PlantedSound

/-! ## `thm:main-growing` / `thm:discovery-lower-bound`: one depth-`D` binary-tree family -/

section Tree

open MeasureTheory ProbabilityTheory

/-- Vertices of the depth-`D` planted DAG: the two root actions, the `2^D - 1` internal nodes
of the shared complete binary tree `P_D` (heap order: the children of `k` are `2k+1`,
`2k+2`; the root is `0`), and the terminals (`z_in`, `z_out` and the `2^D` hidden leaves). -/
abbrev TreeV (D : ℕ) : Type := Bool ⊕ (Fin (2 ^ D - 1) ⊕ PTerm (2 ^ D))

/-- An internal node of `P_D` as a vertex. -/
abbrev tNode {D : ℕ} (k : Fin (2 ^ D - 1)) : TreeV D := Sum.inr (Sum.inl k)

/-- A terminal as a vertex. -/
abbrev tTerm {D : ℕ} (z : PTerm (2 ^ D)) : TreeV D := Sum.inr (Sum.inr z)

/-- **The depth-`D` planted implicit DAG.**  `a₁ → z_in`, `a₁ → root(P_D)`, `a₂ → z_out`,
`a₂ → root(P_D)`; inside `P_D`, node `k` has children `2k+1`, `2k+2`; hidden leaf `j` (heap
index `2^D - 1 + j`) is the child of the last-level node `2^(D-1) - 1 + ⌊j/2⌋`. -/
def treeGraph (D : ℕ) : Implicit (TreeV D) Bool where
  edge u w :=
    (u = Sum.inl true ∧
      (w = tTerm PTerm.zin ∨ ∃ k : Fin (2 ^ D - 1), k.val = 0 ∧ w = tNode k)) ∨
    (u = Sum.inl false ∧
      (w = tTerm PTerm.zout ∨ ∃ k : Fin (2 ^ D - 1), k.val = 0 ∧ w = tNode k)) ∨
    (∃ k c : Fin (2 ^ D - 1), u = tNode k ∧ w = tNode c ∧
      (c.val = 2 * k.val + 1 ∨ c.val = 2 * k.val + 2)) ∨
    (∃ (k : Fin (2 ^ D - 1)) (j : Fin (2 ^ D)), u = tNode k ∧ w = tTerm (PTerm.leaf j) ∧
      k.val = 2 ^ (D - 1) - 1 + j.val / 2)
  act a := Sum.inl a
  term := Set.range tTerm

/-- Terminal means on the vertices of `treeGraph`. -/
def treeMu {D : ℕ} (μ : PTerm (2 ^ D) → ℝ) : TreeV D → ℝ
  | Sum.inr (Sum.inr z) => μ z
  | _ => 0

lemma pow_half {D : ℕ} (hD : 0 < D) : 2 ^ D = 2 * 2 ^ (D - 1) := by
  cases D with
  | zero => omega
  | succ m => simp [pow_succ, mul_comm]

/-- The root of the shared subtree `P_D`. -/
def treeRoot {D : ℕ} (hD : 0 < D) : Fin (2 ^ D - 1) :=
  ⟨0, by
    have := pow_half hD
    have hp : 0 < 2 ^ (D - 1) := by positivity
    omega⟩

/-- The internal node whose expansion exposes hidden leaf `j`. -/
def treeParentIdx {D : ℕ} (hD : 0 < D) (j : Fin (2 ^ D)) : Fin (2 ^ D - 1) :=
  ⟨2 ^ (D - 1) - 1 + j.val / 2, by
    have := pow_half hD
    have hp : 0 < 2 ^ (D - 1) := by positivity
    have := j.isLt
    omega⟩

/-- The parent of hidden leaf `j`, as a vertex. -/
def treeParent {D : ℕ} (hD : 0 < D) (j : Fin (2 ^ D)) : TreeV D := tNode (treeParentIdx hD j)

variable {D : ℕ}

lemma tree_term (z : PTerm (2 ^ D)) : tTerm z ∈ (treeGraph D).term := ⟨z, rfl⟩

lemma tree_Zall (D : ℕ) : (treeGraph D).Zall.Nonempty :=
  ⟨tTerm PTerm.zin, by simp [Implicit.Zall, tree_term]⟩

lemma tree_Sstar (D : ℕ) : ((treeGraph D).Sstar true).Nonempty := by
  refine ⟨tTerm PTerm.zin, ?_⟩
  simp only [Implicit.Sstar, Implicit.Zof, mem_filter, mem_univ, true_and]
  exact ⟨tree_term _, Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩)⟩

lemma tree_h1 (hD : 0 < D) (u : TreeV D) :
    (treeGraph D).edge (Sum.inl true) u ↔ u = tTerm PTerm.zin ∨ u = tNode (treeRoot hD) := by
  constructor
  · rintro (⟨-, h | ⟨k, hk, rfl⟩⟩ | ⟨h, -⟩ | ⟨k, c, h, -⟩ | ⟨k, j, h, -⟩)
    · exact Or.inl h
    · exact Or.inr (congrArg tNode (Fin.ext hk))
    · cases h
    · cases h
    · cases h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨_, rfl, rfl⟩⟩

lemma tree_h2 (hD : 0 < D) (u : TreeV D) :
    (treeGraph D).edge (Sum.inl false) u ↔
      u = tTerm PTerm.zout ∨ u = tNode (treeRoot hD) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | ⟨k, hk, rfl⟩⟩ | ⟨k, c, h, -⟩ | ⟨k, j, h, -⟩)
    · cases h
    · exact Or.inl h
    · exact Or.inr (congrArg tNode (Fin.ext hk))
    · cases h
    · cases h
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨_, rfl, rfl⟩⟩)

lemma tree_act_nt (a : Bool) : (Sum.inl a : TreeV D) ∉ (treeGraph D).term := by
  rintro ⟨z, hz⟩
  cases hz

lemma tree_hleaf (u : TreeV D) : ¬ (treeGraph D).edge (tTerm PTerm.zout) u := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨k, c, h, -⟩ | ⟨k, j, h, -⟩) <;> cases h

lemma tree_reach_node (hD : 0 < D) :
    ∀ (m : ℕ) (k : Fin (2 ^ D - 1)), k.val = m →
      (treeGraph D).Reach (Sum.inl true) (tNode k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr ⟨k, hk.trans h0, rfl⟩⟩)
    · have hlt : (m - 1) / 2 < 2 ^ D - 1 := by
        have := k.isLt
        omega
      refine Relation.ReflTransGen.tail (ih ((m - 1) / 2) (by omega) ⟨(m - 1) / 2, hlt⟩ rfl) ?_
      refine Or.inr (Or.inr (Or.inl ⟨⟨(m - 1) / 2, hlt⟩, k, rfl, rfl, ?_⟩))
      show k.val = 2 * ((m - 1) / 2) + 1 ∨ k.val = 2 * ((m - 1) / 2) + 2
      omega

/-- The parent of hidden leaf `j` in the DAG is `treeParent j`, and it is its only parent:
leaf `j` can be exposed only by expanding `treeParent j`. -/
lemma tree_parent (hD : 0 < D) (j : Fin (2 ^ D)) :
    (treeGraph D).edge (treeParent hD j) (tTerm (PTerm.leaf j)) ∧
    ∀ u, (treeGraph D).edge u (tTerm (PTerm.leaf j)) → u = treeParent hD j := by
  refine ⟨Or.inr (Or.inr (Or.inr ⟨treeParentIdx hD j, j, rfl, rfl, rfl⟩)), ?_⟩
  rintro u (⟨-, h | ⟨k, -, h⟩⟩ | ⟨-, h | ⟨k, -, h⟩⟩ | ⟨k, c, -, h, -⟩ | ⟨k, j', rfl, h, hk⟩)
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
    exact congrArg tNode (Fin.ext hk)

lemma tree_hroot (hD : 0 < D) :
    ∀ z ∈ (treeGraph D).term, ∃ a, (treeGraph D).Reach ((treeGraph D).act a) z := by
  rintro _ ⟨z, rfl⟩
  rcases z with _ | _ | j
  · exact ⟨true, Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  · exact ⟨false, Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  · exact ⟨true, Relation.ReflTransGen.tail (tree_reach_node hD _ (treeParentIdx hD j) rfl)
      (tree_parent hD j).1⟩

/-- Each internal node exposes at most two hidden leaves. -/
lemma tree_fibre (hD : 0 < D) (w : TreeV D) :
    (univ.filter (fun j : Fin (2 ^ D) => treeParent hD j = w)).card ≤ 2 := by
  by_cases hne : (univ.filter (fun j : Fin (2 ^ D) => treeParent hD j = w)).Nonempty
  · obtain ⟨j0, hj0⟩ := hne
    have hj0' : treeParent hD j0 = w := (mem_filter.mp hj0).2
    refine (Finset.card_le_card (fun j hj => ?_)).trans (binary_fibre (2 ^ D) (j0.val / 2))
    have hj' : treeParent hD j = w := (mem_filter.mp hj).2
    have h := Sum.inl.inj (Sum.inr.inj (hj'.trans hj0'.symm))
    have hval := congrArg Fin.val h
    change 2 ^ (D - 1) - 1 + j.val / 2 = 2 ^ (D - 1) - 1 + j0.val / 2 at hval
    simp only [mem_filter, mem_univ, true_and]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- The best terminal value of an instance on `treeGraph`. -/
lemma tree_best (μ : PTerm (2 ^ D) → ℝ) {c : ℝ} (z0 : PTerm (2 ^ D)) (h0 : μ z0 = c)
    (hle : ∀ z, μ z ≤ c) : (treeGraph D).Zall.sup' (tree_Zall D) (treeMu μ) = c := by
  apply le_antisymm
  · refine sup'_le _ _ (fun w hw => ?_)
    have hw' : w ∈ (treeGraph D).term := by simpa [Implicit.Zall] using hw
    obtain ⟨z, rfl⟩ := hw'
    exact hle z
  · rw [← h0]
    exact le_sup' (treeMu μ) (show tTerm z0 ∈ (treeGraph D).Zall by
      simp [Implicit.Zall, tree_term])

lemma tree_best0 : (treeGraph D).Zall.sup' (tree_Zall D) (treeMu mu0) = 0.80 := by
  refine tree_best mu0 PTerm.zin rfl (fun z => ?_)
  rcases z with _ | _ | j
  · show (0.80 : ℝ) ≤ 0.80
    norm_num
  · show (0.10 : ℝ) ≤ 0.80
    norm_num
  · show (0.70 : ℝ) ≤ 0.80
    norm_num

lemma tree_bestJ (j : Fin (2 ^ D)) :
    (treeGraph D).Zall.sup' (tree_Zall D) (treeMu (muJ j)) = 0.95 := by
  refine tree_best (muJ j) (PTerm.leaf j) (by simp [muJ]) (fun z => ?_)
  rcases z with _ | _ | i
  · show (0.80 : ℝ) ≤ 0.95
    norm_num
  · show (0.10 : ℝ) ≤ 0.95
    norm_num
  · show (if i = j then (0.95 : ℝ) else 0.70) ≤ 0.95
    split_ifs <;> norm_num

/-- The sample size per private terminal of the certification policy,
`max(1, ⌈(3200/49) σ² log(4/δ)⌉)`. -/
def plN (v δ : ℝ) : ℕ := max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊

/-- **Theorem `thm:main-growing` (= `thm:discovery-lower-bound`(a)+(b)) on one family: the
exponential decision--outcome discovery separation.**  The object is the depth-`D` planted
DAG `treeGraph D` (two root actions sharing a complete binary tree with `2^D` hidden leaves),
with the local oracle `NewGrow.plantedOracle (treeParent hD) base meas μ` (hidden leaf `j` is
measurable only after its tree parent `treeParent j` has been expanded; i.i.d. `N(0, σ²)`
measurement noise, `v = σ²`), and the instances `I₀ = mu0`, `I_j = muJ j` (terminal means
`treeMu μ` on the DAG).  For `0 ≤ ε < 0.075` and `0 < δ ≤ 4`:

* **structure**: `treeParent j` is the unique parent of leaf `j` in the DAG;
* **(a) best-outcome identification needs `Ω(2^D)` expansions.**  For every policy that is
  `(ε, δ)`-correct for best-terminal identification on `I₀, …, I_{2^D}` (it outputs a
  terminal whose mean is within `ε` of the best terminal mean of the DAG, with probability
  `≥ 1 - δ` on each instance), on `I₀` the expected number of discovered leaves is at least
  `2^D (1 - δ) - δ` and the expected number of distinct expanded tree nodes is at least half
  of that (`NewGrow.discovery_lower_bound`, `discovery_expected`);
* **(b) root certification needs `O(1)` expansions.**  The policy `certAlg` (expand the two
  root actions, measure `z_in`, `z_out` each `n = plN σ² δ` times) only ever issues the two
  root expansions, measurements of the private terminals and a stop, stops at round `2n + 2`,
  and on every instance of the family (`μ(z_in) = 0.80`, `μ(z_out) = 0.10`, anything on the
  leaves) with probability `≥ 1 - δ` it outputs "certify `a₁`" and `r*(a₁) ≤ ε` on the full
  DAG (`CloseGrow.planted_root_certification`); it is `δ`-sound for arbitrary private means
  (`certAlg_sound_regret`); and `2n ≤ 4 + (6400/49) σ² log(4/δ)`. -/
theorem main_growing_tree {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : ℕ} (hD : 0 < D) {R : Type*}
    (base : Ω → List (Query (TreeV D) (PTerm (2 ^ D))) → Query (TreeV D) (PTerm (2 ^ D)) → R)
    (meas : Ω → List (Query (TreeV D) (PTerm (2 ^ D))) → PTerm (2 ^ D) → ℝ → R)
    (val : R → ℝ) (ξ : ℕ → Ω → ℝ) {v : NNReal} (hv : v ≠ 0) (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 v) P)
    (hval : ∀ ω past z m, val (meas ω past z m) = m + ξ past.length ω)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 0.075) (hδ : 0 < δ) (hδ4 : δ ≤ 4) :
    (∀ j, (treeGraph D).edge (treeParent hD j) (tTerm (PTerm.leaf j)) ∧
      ∀ u, (treeGraph D).edge u (tTerm (PTerm.leaf j)) → u = treeParent hD j) ∧
    (∀ alg : Ω → List R → Query (TreeV D) (PTerm (2 ^ D)),
      P {ω | ¬ ∃ z, ω ∈ outEv (treeParent hD) alg base meas mu0 (Query.stop z) ∧
        (treeGraph D).Zall.sup' (tree_Zall D) (treeMu mu0) - ε ≤ treeMu mu0 (tTerm z)} ≤
          ENNReal.ofReal δ →
      (∀ j, P {ω | ¬ ∃ z, ω ∈ outEv (treeParent hD) alg base meas (muJ j) (Query.stop z) ∧
        (treeGraph D).Zall.sup' (tree_Zall D) (treeMu (muJ j)) - ε ≤
          treeMu (muJ j) (tTerm z)} ≤ ENNReal.ofReal δ) →
      (∀ j, MeasurableSet
        (outEv (treeParent hD) alg base meas mu0 (Query.stop (PTerm.leaf j)))) →
      (∀ j, MeasurableSet
        (outEv (treeParent hD) alg base meas mu0 (Query.expand (treeParent hD j)))) →
      ((2 ^ D : ℕ) : ℝ) * (1 - δ) - δ ≤
        ∑ j : Fin (2 ^ D),
          (P (outEv (treeParent hD) alg base meas mu0
            (Query.expand (treeParent hD j)))).toReal ∧
      ENNReal.ofReal (((2 ^ D : ℕ) : ℝ) * (1 - δ) - δ) ≤
        2 * ∫⁻ ω, (((univ.filter (fun j : Fin (2 ^ D) =>
          ω ∈ outEv (treeParent hD) alg base meas mu0
            (Query.expand (treeParent hD j)))).image (treeParent hD)).card : ENNReal) ∂P) ∧
    (∀ μ : PTerm (2 ^ D) → ℝ, μ PTerm.zin = 0.80 → μ PTerm.zout = 0.10 →
      P.real {ω | ¬ (Issued Query.isStop
          (plantedOracle (treeParent hD) (base ω) (meas ω) μ)
          (certAlg (Sum.inl true) (Sum.inl false) val (plN v δ) (7 / 40) ε)
          (Query.stop PTerm.zin) ∧
        trueRegret (treeGraph D) (treeMu μ) true (tree_Zall D) (tree_Sstar D) ≤ ε)} ≤ δ) ∧
    (∀ μ : PTerm (2 ^ D) → ℝ,
      P.real {ω | Issued Query.isStop
          (plantedOracle (treeParent hD) (base ω) (meas ω) μ)
          (certAlg (Sum.inl true) (Sum.inl false) val (plN v δ) (7 / 40) ε)
          (Query.stop PTerm.zin) ∧
        ε < trueRegret (treeGraph D) (treeMu μ) true (tree_Zall D) (tree_Sstar D)} ≤ δ) ∧
    (∀ (O : List (Query (TreeV D) (PTerm (2 ^ D))) → Query (TreeV D) (PTerm (2 ^ D)) → R)
        (k : ℕ),
      queryAt O (certAlg (Sum.inl true) (Sum.inl false) val (plN v δ) (7 / 40) ε) k ∈
        ({Query.expand (Sum.inl true), Query.expand (Sum.inl false),
          Query.measure PTerm.zin, Query.measure PTerm.zout, Query.stop PTerm.zin,
          Query.stop PTerm.zout} : Set (Query (TreeV D) (PTerm (2 ^ D))))) ∧
    (∀ (O : List (Query (TreeV D) (PTerm (2 ^ D))) → Query (TreeV D) (PTerm (2 ^ D)) → R),
      Query.isStop (queryAt O
        (certAlg (Sum.inl true) (Sum.inl false) val (plN v δ) (7 / 40) ε)
        (2 + 2 * plN v δ))) ∧
    (2 * (plN v δ : ℕ) : ℝ) ≤ 4 + 6400 / 49 * v * Real.log (4 / δ) := by
  obtain ⟨hn, hsize, hbud⟩ := planted_budget (v := (v : ℝ)) v.2 hδ hδ4
  refine ⟨tree_parent hD, ?_, ?_, ?_, ?_, ?_, hbud⟩
  · intro alg hpac0 hpacJ hmeas hmeasE
    rw [tree_best0] at hpac0
    have hpacJ' : ∀ j, P {ω | ¬ ∃ z,
        ω ∈ outEv (treeParent hD) alg base meas (muJ j) (Query.stop z) ∧
        (0.95 : ℝ) - ε ≤ muJ j z} ≤ ENNReal.ofReal δ := by
      intro j
      have h := hpacJ j
      rw [tree_bestJ] at h
      exact h
    refine ⟨discovery_lower_bound P (treeParent hD) alg base meas hε hδ.le hpac0 hpacJ' hmeas,
      ?_⟩
    convert (discovery_expected P (treeParent hD) alg base meas hε hδ.le hpac0 hpacJ' hmeas
      hmeasE (fun w => by convert tree_fibre hD w)).2
  · intro μ hin hout
    exact planted_root_certification (treeGraph D) (tTerm PTerm.zin) (tTerm PTerm.zout)
      (tNode (treeRoot hD)) (tree_h1 hD) (tree_h2 hD) (tree_act_nt true) (tree_act_nt false)
      (tree_term _) tree_hleaf (tree_hroot hD) (tree_Zall D) (tree_Sstar D) P (treeParent hD)
      (Sum.inl true) (Sum.inl false) base meas val ξ hv hind hlaw hval hn hε0 hδ hsize μ hin
      hout (treeMu μ) rfl rfl
  · intro μ
    exact certAlg_sound_regret (treeGraph D) (tTerm PTerm.zin) (tTerm PTerm.zout)
      (tNode (treeRoot hD)) (tree_h1 hD) (tree_h2 hD) (tree_act_nt true) (tree_act_nt false)
      (tree_term _) tree_hleaf (tree_hroot hD) (tree_Zall D) (tree_Sstar D) P (treeParent hD)
      (Sum.inl true) (Sum.inl false) base meas val ξ hv hind hlaw hval hn (by norm_num) hε0
      (planted_radius_ok hv hδ hsize) μ (treeMu μ) rfl rfl
  · intro O k
    rcases certAlg_no_hidden_expansion O (Sum.inl true) (Sum.inl false) val (plN v δ)
      (7 / 40) ε k with h | h | h | h | h | h <;> rw [h] <;> simp
  · intro O
    exact (certAlg_schedule O (Sum.inl true) (Sum.inl false) val (plN v δ) (7 / 40) ε).2.2.2.2.2

end Tree

end

end JointRootCert.FinalGrow
