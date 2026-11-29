/-
Decision-directed discovery in growing implicit search DAGs
(manuscript section `app:growing-dags`).

Results formalised here (labels of the manuscript):

* `thm:growing-cancellation`   — `Prefix.Zof_subset_Sstar`, `growing_cancellation_sound`,
                                  `growing_cancellation_mono` (and `interval_sound`)
* `thm:growing-conic-duality`  — `conic_dual_bound`, `conic_dual_terminal_eq`, `split_socp`,
                                  `split_socp_terminal`, `box_slack_sound`,
                                  `box_slack_collapse`, `box_slack_example`
* `thm:growing-separation`     — `growing_anytime_sound` (with `growCert_sound`,
                                  `certificate_sound`), `growing_pruning_rule`
* `thm:growing-finite-sample`  — `growing_cost` (with `grow_width`, `grow_step`),
                                  `growing_cost_const`, `growing_prune_gap`
* `thm:joint-cost-complexity`  — `width_decrease_le`, `alphaMeas_le`, `single_challenger`,
                                  `multi_challenger_counterexample`
* `thm:discovery-lower-bound`  — (a) `discovery_lower_bound`, `discovery_expected`;
                                  (b) `planted_regret_zero`, `planted_outside`,
                                  `two_point_certificate`, `planted_two_arm`
* `thm:joint-lower-bound`      — partly: `structural_boundary_hit`, `censored_hybrid_kl`
                                  (Bernoulli laws), `censored_pinsker`, `occupancy_lp_bound`,
                                  `address_box_discovery_first`
* `prop:hybrid-growing-safety` — partly: `hybrid_valid`, `innovation_le`,
                                  `hybrid_fallback_valid`
* `prop:growing-scope`         — `scope_scalar_interval`, `scope_scalar_envelope`,
                                  `minmax_counterexample`

The implicit DAG `G*` is a finite graph on canonical keys (transposition merging is the
identification of vertices with equal keys, so vertices *are* keys).  A prefix-DAG is given by
its vertex set and its set of expanded vertices; its edges are the `G*`-edges leaving expanded
vertices.
-/
import JointRootCert.Sparse
import JointRootCert.CDJoint
import JointRootCert.SelfNormalized
import JointRootCert.Coverage
import JointRootCert.BernoulliInfo
import JointRootCert.ChiSquare
import JointRootCert.Randomised

namespace JointRootCert.NewGrow

open Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## The implicit DAG and its prefix-DAGs -/

lemma rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

section PrefixModel

variable {V A : Type*} [Fintype V]

/-- A finite rooted implicit search DAG on canonical keys `V`: edges, the vertices of the root
actions, and the terminal set `Z*`. -/
structure Implicit (V A : Type*) where
  edge : V → V → Prop
  act : A → V
  term : Set V

variable (G : Implicit V A)

/-- Reachability in `G*`. -/
def Implicit.Reach (u v : V) : Prop := Relation.ReflTransGen G.edge u v

/-- `Z*(v)`: terminals reachable from `v` in `G*`. -/
def Implicit.Zof (v : V) : Finset V := univ.filter (fun z => z ∈ G.term ∧ G.Reach v z)

/-- `Z*`. -/
def Implicit.Zall : Finset V := univ.filter (fun z => z ∈ G.term)

/-- `S*(a) = Z*(a)`: the full implicit support of a root action. -/
def Implicit.Sstar (a : A) : Finset V := G.Zof (G.act a)

/-- A canonical prefix-DAG (Definition `def:growing-prefix`): a vertex set `Vt` containing the
root actions, a set `X ⊆ Vt` of expanded nonterminal vertices, each of which exposes all its
immediate children.  The edges of the prefix are the `G*`-edges out of expanded vertices. -/
structure Prefix where
  Vt : Set V
  X : Set V
  X_sub : X ⊆ Vt
  X_nonterm : ∀ v ∈ X, v ∉ G.term
  act_mem : ∀ a, G.act a ∈ Vt
  expose : ∀ v ∈ X, ∀ u, G.edge v u → u ∈ Vt

variable {G}
variable (P : Prefix G)

/-- Edges of the prefix-DAG. -/
def Prefix.Et (u v : V) : Prop := u ∈ P.X ∧ G.edge u v

/-- Reachability from a root action inside the prefix-DAG. -/
def Prefix.reach (a : A) (v : V) : Prop := Relation.ReflTransGen P.Et (G.act a) v

/-- Sinks of the prefix-DAG. -/
def Prefix.sink (v : V) : Prop := v ∈ P.Vt ∧ v ∉ P.X

/-- Materialised terminals `T_t`. -/
def Prefix.T : Finset V := univ.filter (fun v => P.sink v ∧ v ∈ G.term)

/-- Frontier nodes `F_t`. -/
def Prefix.F : Finset V := univ.filter (fun v => P.sink v ∧ v ∉ G.term)

/-- `T_t(a)`. -/
def Prefix.Ta (a : A) : Finset V := univ.filter (fun v => P.sink v ∧ v ∈ G.term ∧ P.reach a v)

/-- `F_t(a)`. -/
def Prefix.Fa (a : A) : Finset V := univ.filter (fun v => P.sink v ∧ v ∉ G.term ∧ P.reach a v)

/-- The outside sinks `(T_t \ T_t(a)) ∪ (F_t \ F_t(a))`. -/
def Prefix.O (a : A) : Finset V := univ.filter (fun v => P.sink v ∧ ¬ P.reach a v)

lemma Prefix.O_eq (a : A) : P.O a = (P.T \ P.Ta a) ∪ (P.F \ P.Fa a) := by
  ext v
  simp only [Prefix.O, Prefix.T, Prefix.Ta, Prefix.F, Prefix.Fa, mem_filter, mem_univ, true_and,
    mem_union, mem_sdiff]
  tauto

lemma Prefix.Et_sub {u v : V} (h : P.Et u v) : G.edge u v := h.2

lemma Prefix.reach_sub {a : A} {v : V} (h : P.reach a v) : G.Reach (G.act a) v :=
  rtg_mono (fun _ _ h => h.2) h

/-- **First claim of Theorem `thm:growing-cancellation`(a).**  Every vertex reachable from `a`
in the prefix has `Z*(v) ⊆ S*(a)`, whatever lies below it. -/
theorem Prefix.Zof_subset_Sstar {a : A} {v : V} (h : P.reach a v) : G.Zof v ⊆ G.Sstar a := by
  intro z hz
  simp only [Implicit.Sstar, Implicit.Zof, mem_filter, mem_univ, true_and] at hz ⊢
  exact ⟨hz.1, (P.reach_sub h).trans hz.2⟩

lemma Prefix.Ta_subset_Sstar (a : A) : P.Ta a ⊆ G.Sstar a := by
  intro y hy
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and] at hy
  simp only [Implicit.Sstar, Implicit.Zof, mem_filter, mem_univ, true_and]
  exact ⟨hy.2.1, P.reach_sub hy.2.2⟩

/-- Along a `G*`-path from a prefix vertex to a terminal there is a sink of the prefix,
reached inside the prefix. -/
lemma Prefix.exists_sink {u z : V} (h : G.Reach u z) (hz : z ∈ G.term) (hu : u ∈ P.Vt) :
    ∃ v, P.sink v ∧ Relation.ReflTransGen P.Et u v ∧ G.Reach v z := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨z, ⟨hu, fun hX => P.X_nonterm z hX hz⟩, Relation.ReflTransGen.refl,
      Relation.ReflTransGen.refl⟩
  | head huw hwz ih =>
    rename_i u w
    by_cases hX : u ∈ P.X
    · obtain ⟨v, hv, hr, hvz⟩ := ih (P.expose u hX w huw)
      exact ⟨v, hv, Relation.ReflTransGen.head ⟨hX, huw⟩ hr, hvz⟩
    · exact ⟨u, ⟨hu, hX⟩, Relation.ReflTransGen.refl, Relation.ReflTransGen.head huw hwz⟩

/-- **Shared-subtree cancellation.**  Every terminal of `G*` either lies in `S*(a)` or lies
below an *outside* sink of the prefix. -/
theorem Prefix.inside_or_outside (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z) (a : A)
    {z : V} (hz : z ∈ G.term) : z ∈ G.Sstar a ∨ ∃ v ∈ P.O a, z ∈ G.Zof v := by
  by_cases hin : z ∈ G.Sstar a
  · exact Or.inl hin
  · right
    obtain ⟨a', ha'⟩ := hroot z hz
    obtain ⟨v, hv, hr, hvz⟩ := P.exists_sink ha' hz (P.act_mem a')
    refine ⟨v, ?_, ?_⟩
    · simp only [Prefix.O, mem_filter, mem_univ, true_and]
      refine ⟨hv, fun hav => hin (P.Zof_subset_Sstar hav ?_)⟩
      simp only [Implicit.Zof, mem_filter, mem_univ, true_and]
      exact ⟨hz, hvz⟩
    · simp only [Implicit.Zof, mem_filter, mem_univ, true_and]
      exact ⟨hz, hvz⟩

/-- True regret `r*(a) = max_{z ∈ Z*} μ*(z) - max_{y ∈ S*(a)} μ*(y)`. -/
def trueRegret (G : Implicit V A) (μ : V → ℝ) (a : A) (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty) : ℝ :=
  G.Zall.sup' hZ μ - (G.Sstar a).sup' hS μ

/-- **Interval form of outside-restricted soundness.**  If `ub v` bounds every terminal below
an outside sink `v`, and `lb y` is a valid lower bound at each materialised inside terminal,
then `r*(a) ≤ [max_{v outside} ub v - max_{y ∈ T_t(a)} lb y]_+`: any `R ≥ 0` dominating all
the differences dominates the regret.  No feature model is used. -/
theorem interval_sound (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z) (μ ub lb : V → ℝ)
    (a : A) (hub : ∀ v ∈ P.O a, ∀ z ∈ G.Zof v, μ z ≤ ub v) (hlb : ∀ y ∈ P.Ta a, lb y ≤ μ y)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) (hT : (P.Ta a).Nonempty) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ v ∈ P.O a, ub v - (P.Ta a).sup' hT lb ≤ R) :
    trueRegret G μ a hZ hS ≤ R := by
  unfold trueRegret
  have hin : (P.Ta a).sup' hT lb ≤ (G.Sstar a).sup' hS μ :=
    sup'_le _ _ (fun y hy => (hlb y hy).trans (le_sup' μ (P.Ta_subset_Sstar a hy)))
  rw [sub_le_iff_le_add]
  refine sup'_le _ _ (fun z hz => ?_)
  have hzt : z ∈ G.term := by simpa [Implicit.Zall] using hz
  rcases P.inside_or_outside hroot a hzt with h | ⟨v, hv, hzv⟩
  · linarith [le_sup' (s := G.Sstar a) μ h]
  · linarith [hub v hv z hzv, hR v hv]

variable {E Θp : Type*}

/-- The outside-restricted prefix-DAG worst-case regret `R_t^grow(a)` of `eq:growing-regret`,
as an extended real: `+∞` if `T_t(a) = ∅`, and otherwise the positive part of
`sup_{θ ∈ Θ} (max_{v outside} sup_{φ ∈ Φ̂(v)} (φᵀθ + ξ̄(v)) - max_{y ∈ T_t(a)} (φ(y)ᵀθ - ξ̄(y)))`.
The pairing `ev θ φ` stands for `φᵀθ`. -/
def growRegret (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E)
    (ξ : V → ℝ) (a : A) : EReal :=
  if h : (P.Ta a).Nonempty then
    max 0 (⨆ θ ∈ Θ, ⨆ v ∈ P.O a, ⨆ f ∈ Φ v,
      ((ev θ f + ξ v - (P.Ta a).sup' h (fun y => ev θ (φ y) - ξ y) : ℝ) : EReal))
  else ⊤

lemma growRegret_pos (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E)
    (ξ : V → ℝ) (a : A) (h : (P.Ta a).Nonempty) :
    growRegret P ev Θ φ Φ ξ a = max 0 (⨆ θ ∈ Θ, ⨆ v ∈ P.O a, ⨆ f ∈ Φ v,
      ((ev θ f + ξ v - (P.Ta a).sup' h (fun y => ev θ (φ y) - ξ y) : ℝ) : EReal)) := by
  unfold growRegret
  split_ifs
  rfl

lemma growRegret_neg (P : Prefix G) (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E)
    (ξ : V → ℝ) (a : A) (h : ¬ (P.Ta a).Nonempty) : growRegret P ev Θ φ Φ ξ a = ⊤ := by
  unfold growRegret
  split_ifs
  rfl

/-- **Theorem `thm:growing-cancellation`(a): soundness with shared-subtree cancellation.**
With `μ*(z) = φ(z)ᵀθ* + δ*(z)`, `θ* ∈ Θ_t`, and sound envelopes on the sinks of the prefix
(`φ(z) ∈ Φ̂(v)` and `|δ*(z)| ≤ ξ̄(v)` for `z ∈ Z*(v)`), the true regret on the full implicit
DAG satisfies `r*(a) ≤ R_t^grow(a)`. -/
theorem growing_cancellation_sound (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E) (ξ : V → ℝ)
    (θs : Θp) (hθ : θs ∈ Θ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = ev θs (φ z) + δs z)
    (hsound : ∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) :
    (trueRegret G μ a hZ hS : EReal) ≤ growRegret P ev Θ φ Φ ξ a := by
  unfold growRegret
  split_ifs with hT
  swap
  · exact le_top
  obtain ⟨z, hz, hzmax⟩ := exists_mem_eq_sup' hZ μ
  have hzt : z ∈ G.term := by simpa [Implicit.Zall] using hz
  have hin : (P.Ta a).sup' hT (fun y => ev θs (φ y) - ξ y) ≤ (G.Sstar a).sup' hS μ := by
    refine sup'_le _ _ (fun y hy => ?_)
    have hy' : P.sink y ∧ y ∈ G.term ∧ P.reach a y := by
      simpa [Prefix.Ta] using hy
    have hyy : y ∈ G.Zof y := by
      simp only [Implicit.Zof, mem_filter, mem_univ, true_and]
      exact ⟨hy'.2.1, Relation.ReflTransGen.refl⟩
    have h1 := (hsound y hy'.1 y hyy).2
    have h2 := le_sup' (s := G.Sstar a) μ (P.Ta_subset_Sstar a hy)
    rw [hμ y] at h2
    linarith [(abs_le.mp h1).1]
  unfold trueRegret
  rw [hzmax]
  rcases P.inside_or_outside hroot a hzt with h | ⟨v, hv, hzv⟩
  · refine le_max_of_le_left ?_
    have := le_sup' (s := G.Sstar a) μ h
    exact_mod_cast (by linarith : μ z - (G.Sstar a).sup' hS μ ≤ 0)
  · refine le_max_of_le_right ?_
    have hvs : P.sink v := by
      have : P.sink v ∧ ¬ P.reach a v := by simpa [Prefix.O] using hv
      exact this.1
    obtain ⟨hφ, hδ⟩ := hsound v hvs z hzv
    refine le_iSup₂_of_le θs hθ (le_iSup₂_of_le v hv (le_iSup₂_of_le (φ z) hφ ?_))
    rw [EReal.coe_le_coe_iff, hμ z]
    linarith [(abs_le.mp hδ).2]

/-- Expanding a frontier node `v`: it becomes expanded and all its children are exposed
(children whose key already exists are merged, i.e. they simply are the existing vertex). -/
def Prefix.expand (v : V) (hv : P.sink v) (hnt : v ∉ G.term) : Prefix G where
  Vt := P.Vt ∪ {u | G.edge v u}
  X := insert v P.X
  X_sub := by
    intro u hu
    rcases hu with rfl | hu
    · exact Or.inl hv.1
    · exact Or.inl (P.X_sub hu)
  X_nonterm := by
    intro u hu
    rcases hu with rfl | hu
    · exact hnt
    · exact P.X_nonterm u hu
  act_mem := fun a => Or.inl (P.act_mem a)
  expose := by
    intro u hu w huw
    rcases hu with rfl | hu
    · exact Or.inr huw
    · exact Or.inl (P.expose u hu w huw)

lemma Prefix.reach_expand {v : V} (hv : P.sink v) (hnt : v ∉ G.term) {a : A} {w : V}
    (h : P.reach a w) : (P.expand v hv hnt).reach a w :=
  rtg_mono (fun _ _ h => ⟨Or.inr h.1, h.2⟩) h

lemma Prefix.Ta_expand {v : V} (hv : P.sink v) (hnt : v ∉ G.term) (a : A) :
    P.Ta a ⊆ (P.expand v hv hnt).Ta a := by
  intro y hy
  simp only [Prefix.Ta, mem_filter, mem_univ, true_and] at hy ⊢
  refine ⟨⟨Or.inl hy.1.1, ?_⟩, hy.2.1, P.reach_expand hv hnt hy.2.2⟩
  rintro (rfl | h)
  · exact hnt hy.2.1
  · exact hy.1.2 h

/-- An outside sink of the expanded prefix is an old outside sink, or a new child of the
expanded node, which was then itself an outside sink. -/
lemma Prefix.O_expand {v : V} (hv : P.sink v) (hnt : v ∉ G.term) (a : A) {w : V}
    (hw : w ∈ (P.expand v hv hnt).O a) :
    w ∈ P.O a ∨ (w ∉ P.Vt ∧ G.edge v w ∧ v ∈ P.O a) := by
  simp only [Prefix.O, mem_filter, mem_univ, true_and] at hw ⊢
  obtain ⟨⟨hwV, hwX⟩, hnr⟩ := hw
  have hwX' : w ∉ P.X := fun h => hwX (Or.inr h)
  have hnr' : ¬ P.reach a w := fun h => hnr (P.reach_expand hv hnt h)
  by_cases hwVt : w ∈ P.Vt
  · exact Or.inl ⟨⟨hwVt, hwX'⟩, hnr'⟩
  · have hvw : G.edge v w := by
      rcases hwV with h | h
      · exact absurd h hwVt
      · exact h
    refine Or.inr ⟨hwVt, hvw, hv, fun hav => hnr ?_⟩
    exact Relation.ReflTransGen.tail (P.reach_expand hv hnt hav) ⟨Or.inl rfl, hvw⟩

/-- **Theorem `thm:growing-cancellation`(b): monotone tightening under canonical expansion.**
Expanding a frontier node `v` whose new children have nested envelopes (`Φ̂(u) ⊆ Φ̂(v)`,
`ξ̄(u) ≤ ξ̄(v)`), with `Θ_t` fixed, does not increase `R^grow(a)` for any root action. -/
theorem growing_cancellation_mono (ev : Θp → E → ℝ) (Θ : Set Θp) (φ : V → E) (Φ : V → Set E)
    (ξ : V → ℝ) {v : V} (hv : P.sink v) (hnt : v ∉ G.term)
    (hnest : ∀ u, G.edge v u → u ∉ P.Vt → Φ u ⊆ Φ v ∧ ξ u ≤ ξ v) (a : A) :
    growRegret (P.expand v hv hnt) ev Θ φ Φ ξ a ≤ growRegret P ev Θ φ Φ ξ a := by
  by_cases hT : (P.Ta a).Nonempty
  swap
  · rw [growRegret_neg _ _ _ _ _ _ _ hT]
    exact le_top
  have hT' : ((P.expand v hv hnt).Ta a).Nonempty := hT.mono (P.Ta_expand hv hnt a)
  rw [growRegret_pos _ _ _ _ _ _ _ hT, growRegret_pos _ _ _ _ _ _ _ hT']
  refine max_le_max le_rfl ?_
  refine iSup₂_le (fun θ hθ => iSup₂_le (fun w hw => iSup₂_le (fun f hf => ?_)))
  have hin : (P.Ta a).sup' hT (fun y => ev θ (φ y) - ξ y) ≤
      ((P.expand v hv hnt).Ta a).sup' hT' (fun y => ev θ (φ y) - ξ y) :=
    sup'_mono _ (P.Ta_expand hv hnt a) hT
  rcases P.O_expand hv hnt a hw with h | ⟨hwV, hvw, hvO⟩
  · refine le_iSup₂_of_le θ hθ (le_iSup₂_of_le w h (le_iSup₂_of_le f hf ?_))
    rw [EReal.coe_le_coe_iff]
    linarith
  · obtain ⟨hΦ, hξ⟩ := hnest w hvw hwV
    refine le_iSup₂_of_le θ hθ (le_iSup₂_of_le v hvO (le_iSup₂_of_le f (hΦ hf) ?_))
    rw [EReal.coe_le_coe_iff]
    linarith

end PrefixModel

/-! ## Conic split-envelope duality and sparsity (`thm:growing-conic-duality`) -/

section Conic

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The inside mixture feature `φ_p = ∑_y p_y φ(y)` (`ι` indexes `T_t(a)`). -/
def mixF (f : ι → E) (p : ι → ℝ) : E := ∑ y, p y • f y

/-- The dual objective of `eq:growing-exact-dual` at an envelope point `x` and mixture `p`:
`(x - φ_p)ᵀ m + β ‖Lᵀ(x - φ_p)‖ + ξ̄(v) + ∑_y p_y ξ̄(y)`. -/
def gObj (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E) (β ξv : ℝ) (x : E) (p : ι → ℝ) : ℝ :=
  ⟪x - mixF f p, m⟫ + β * ‖LinearMap.adjoint L (x - mixF f p)‖ + ξv + ∑ y, p y * ξ y

lemma dualObj_eq_gObj (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E) (β ξv : ℝ) (x : E)
    {p : ι → ℝ} (hp : p ∈ simplex ι) :
    dualObj (fun y => ⟪x - f y, m⟫ + ξv + ξ y) (fun y => LinearMap.adjoint L (x - f y)) β p =
      gObj f ξ m L β ξv x p := by
  have h1 : ∑ y, p y * (⟪x - f y, m⟫ + ξv + ξ y) =
      ⟪x - mixF f p, m⟫ + ξv + ∑ y, p y * ξ y := by
    simp only [mixF, inner_sub_left, sum_inner, real_inner_smul_left, mul_add, mul_sub,
      sum_add_distrib, sum_sub_distrib]
    rw [← sum_mul, ← sum_mul, hp.2]
    ring
  have h2 : ∑ y, p y • LinearMap.adjoint L (x - f y) = LinearMap.adjoint L (x - mixF f p) := by
    simp only [mixF, map_sub, map_sum, map_smul, smul_sub, sum_sub_distrib]
    rw [← sum_smul, hp.2, one_smul]
  rw [dualObj, gObj, h1, h2]
  ring

lemma continuous_gObj (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E) (β ξv : ℝ) :
    Continuous (fun q : (ι → ℝ) × E => gObj f ξ m L β ξv q.2 q.1) := by
  have hA : Continuous (LinearMap.adjoint L) := LinearMap.continuous_of_finiteDimensional _
  have h1 : Continuous (fun q : (ι → ℝ) × E => q.2 - mixF f q.1) := by
    unfold mixF
    fun_prop
  have h2 : Continuous (fun q : (ι → ℝ) × E => ∑ y, q.1 y * ξ y) := by fun_prop
  exact (((h1.inner continuous_const).add (continuous_const.mul (hA.comp h1).norm)).add
    continuous_const).add h2

/-- The inner minimum `min_{y ∈ T_t(a)} [(x - φ(y))ᵀθ + ξ̄(v) + ξ̄(y)]`. -/
def primalMin [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (ξv : ℝ) (θ x : E) : ℝ :=
  univ.inf' univ_nonempty (fun y => ⟪x - f y, θ⟫ + ξv + ξ y)

/-- The exact worst-case advantage `D_t^grow(v, T_t(a))` of an outside sink with envelope
`Φ` over the inside terminals: `sup_{θ ∈ Θ_t} sup_{x ∈ Φ} min_y [...]`. -/
def Dgrow [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E) (β ξv : ℝ)
    (Φ : Set E) : ℝ :=
  sSup ((fun q : E × E => primalMin f ξ ξv q.1 q.2) '' (ellipsoid m L β ×ˢ Φ))

/-- The inner supremum of the dual objective over the envelope. -/
def dualSup (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E) (β ξv : ℝ) (Φ : Set E)
    (p : ι → ℝ) : ℝ :=
  sSup ((fun x => gObj f ξ m L β ξv x p) '' Φ)

variable {f : ι → E} {ξ : ι → ℝ} {m : E} {L : F →ₗ[ℝ] E} {β ξv : ℝ} {Φ : Set E}

lemma primalMin_le_gObj [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E)
    (β ξv : ℝ) {θ : E} (hθ : θ ∈ ellipsoid m L β) (x : E) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    primalMin f ξ ξv θ x ≤ gObj f ξ m L β ξv x p := by
  obtain ⟨u, hu, rfl⟩ := hθ
  have hu' : ‖u‖ ≤ β := by simpa using hu
  obtain ⟨y, hy⟩ := weak_duality (fun y => ⟪x - f y, m⟫ + ξv + ξ y)
    (fun y => LinearMap.adjoint L (x - f y)) hu' hp
  rw [dualObj_eq_gObj f ξ m L β ξv x hp] at hy
  refine le_trans (inf'_le _ (mem_univ y)) ?_
  have : ⟪x - f y, m + L u⟫ = ⟪x - f y, m⟫ + ⟪LinearMap.adjoint L (x - f y), u⟫ := by
    rw [LinearMap.adjoint_inner_left, inner_add_right]
  linarith

lemma gObj_le_dualSup (hΦ : IsCompact Φ) {x : E} (hx : x ∈ Φ) (p : ι → ℝ) :
    gObj f ξ m L β ξv x p ≤ dualSup f ξ m L β ξv Φ p := by
  have hc : Continuous (fun x => gObj f ξ m L β ξv x p) :=
    (continuous_gObj f ξ m L β ξv).comp (f := fun x : E => (p, x)) (by fun_prop)
  exact le_csSup (hΦ.bddAbove_image hc.continuousOn) ⟨x, hx, rfl⟩

lemma dualSup_singleton (x : E) (p : ι → ℝ) :
    dualSup f ξ m L β ξv {x} p = gObj f ξ m L β ξv x p := by
  simp [dualSup]

/-- **Weak duality, every mixture** (`eq:growing-exact-dual`): the exact worst-case advantage
is at most the dual value of any inside mixture. -/
theorem Dgrow_le_dualSup [Nonempty ι] (hβ : 0 ≤ β) (hΦ : IsCompact Φ) (hne : Φ.Nonempty)
    {p : ι → ℝ} (hp : p ∈ simplex ι) :
    Dgrow f ξ m L β ξv Φ ≤ dualSup f ξ m L β ξv Φ p := by
  unfold Dgrow
  refine csSup_le ?_ ?_
  · obtain ⟨x, hx⟩ := hne
    exact ⟨_, ⟨(m, x), ⟨⟨0, by simpa using hβ, by simp⟩, hx⟩, rfl⟩⟩
  · rintro _ ⟨⟨θ, x⟩, ⟨hθ, hx⟩, rfl⟩
    exact (primalMin_le_gObj f ξ m L β ξv hθ x hp).trans (gObj_le_dualSup hΦ hx p)

/-- **Theorem `thm:growing-conic-duality`(a), minimax dual upper bound.**  For a compact
nonempty envelope, the dual `min_{p ∈ Δ(T_t(a))} sup_{x ∈ Φ̂(v)} [...]` is attained and bounds
the exact worst-case advantage `D_t^grow(v, T_t(a))` from above. -/
theorem conic_dual_bound [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E)
    (ξv : ℝ) (hβ : 0 ≤ β) (hΦ : IsCompact Φ) (hne : Φ.Nonempty) :
    ∃ p ∈ simplex ι,
      IsLeast (dualSup f ξ m L β ξv Φ '' simplex ι) (dualSup f ξ m L β ξv Φ p) ∧
      Dgrow f ξ m L β ξv Φ ≤ dualSup f ξ m L β ξv Φ p := by
  have hcont : Continuous (fun p => sSup ((fun x => gObj f ξ m L β ξv x p) '' Φ)) :=
    hΦ.continuous_sSup (f := fun p x => gObj f ξ m L β ξv x p) (continuous_gObj f ξ m L β ξv)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨p, hp, hmin⟩ := (isCompact_simplex ι).exists_isMinOn
    ⟨_, single_mem_simplex i₀⟩ hcont.continuousOn
  refine ⟨p, hp, ⟨⟨p, hp, rfl⟩, ?_⟩, Dgrow_le_dualSup hβ hΦ hne hp⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmin hq

/-- **Theorem `thm:growing-conic-duality`(a), exactness on materialised terminals.**  When
`Φ̂(v) = {φ(v)}` the bound is an equality (Sion's minimax theorem, here `strong_duality`). -/
theorem conic_dual_terminal_eq [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E)
    (ξv : ℝ) (hβ : 0 ≤ β) (x : E) :
    ∃ p ∈ simplex ι,
      IsLeast (dualSup f ξ m L β ξv {x} '' simplex ι) (dualSup f ξ m L β ξv {x} p) ∧
      Dgrow f ξ m L β ξv {x} = dualSup f ξ m L β ξv {x} p := by
  obtain ⟨p, hp, u, hu, hmin, hall⟩ := strong_duality (fun y => ⟪x - f y, m⟫ + ξv + ξ y)
    (fun y => LinearMap.adjoint L (x - f y)) hβ
  refine ⟨p, hp, ⟨⟨p, hp, rfl⟩, ?_⟩, le_antisymm
    (Dgrow_le_dualSup hβ isCompact_singleton (Set.singleton_nonempty x) hp) ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have := hmin q hq
    rw [dualObj_eq_gObj f ξ m L β ξv x hp, dualObj_eq_gObj f ξ m L β ξv x hq] at this
    rw [dualSup_singleton, dualSup_singleton]
    exact this
  · rw [dualSup_singleton]
    have hmem : m + L u ∈ ellipsoid m L β := ⟨u, by simpa using hu, rfl⟩
    have hlow : gObj f ξ m L β ξv x p ≤ primalMin f ξ ξv (m + L u) x := by
      refine le_inf' _ _ (fun y _ => ?_)
      have h := hall y
      rw [dualObj_eq_gObj f ξ m L β ξv x hp] at h
      have : ⟪x - f y, m + L u⟫ = ⟪x - f y, m⟫ + ⟪LinearMap.adjoint L (x - f y), u⟫ := by
        rw [LinearMap.adjoint_inner_left, inner_add_right]
      linarith
    refine hlow.trans (le_csSup ?_ ⟨(m + L u, x), ⟨hmem, rfl⟩, rfl⟩)
    refine ⟨gObj f ξ m L β ξv x p, ?_⟩
    rintro _ ⟨⟨θ, x'⟩, ⟨hθ, hx'⟩, rfl⟩
    obtain rfl : x' = x := hx'
    exact primalMin_le_gObj f ξ m L β ξv hθ _ hp

/-- Splitting the dual objective at an anchor (triangle inequality). -/
lemma gObj_split (hβ : 0 ≤ β) (x xopt : E) (p : ι → ℝ) :
    gObj f ξ m L β ξv x p ≤ gObj f ξ m L β ξv xopt p +
      (⟪x - xopt, m⟫ + β * ‖LinearMap.adjoint L (x - xopt)‖) := by
  unfold gObj
  have e : x - mixF f p = (xopt - mixF f p) + (x - xopt) := by abel
  have h1 : ⟪x - mixF f p, m⟫ = ⟪xopt - mixF f p, m⟫ + ⟪x - xopt, m⟫ := by
    rw [e, inner_add_left]
  have h2 : ‖LinearMap.adjoint L (x - mixF f p)‖ ≤
      ‖LinearMap.adjoint L (xopt - mixF f p)‖ + ‖LinearMap.adjoint L (x - xopt)‖ := by
    rw [e, map_add]
    exact norm_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h2 hβ]

/-- **Theorem `thm:growing-conic-duality`(b), split-envelope bound for every mixture.** -/
theorem dualSup_le_split (hβ : 0 ≤ β) (hne : Φ.Nonempty) (xopt : E) {s : ℝ}
    (hs : ∀ x ∈ Φ, ⟪x - xopt, m⟫ + β * ‖LinearMap.adjoint L (x - xopt)‖ ≤ s) (p : ι → ℝ) :
    dualSup f ξ m L β ξv Φ p ≤ gObj f ξ m L β ξv xopt p + s := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  linarith [gObj_split (f := f) (ξ := ξ) (m := m) (L := L) (ξv := ξv) hβ x xopt p, hs x hx]

/-- **Theorem `thm:growing-conic-duality`(b) and (c): self-collapsing split-envelope SOCP
bound with dimension-only witness sparsity.**  Let `xopt` be an anchor and `s` a sound
structural slack, `s ≥ sup_{x ∈ Φ̂(v)} [(x - xopt)ᵀm + β‖Lᵀ(x - xopt)‖]`.  The convex program
`min_p [(xopt - φ_p)ᵀm + β‖Lᵀ(xopt - φ_p)‖ + ξ̄(v) + ∑ p_y ξ̄(y)]` has an optimal witness `p*`
with at most `rank(L) + 1 ≤ d + 1` nonzero entries (for arbitrary residual bounds), and
`D_t^grow ≤ D̂_t^grow =` (that minimum) `+ s`. -/
theorem split_socp [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E) (ξv : ℝ)
    (hβ : 0 ≤ β) (hΦ : IsCompact Φ) (hne : Φ.Nonempty) (xopt : E) {s : ℝ}
    (hs : ∀ x ∈ Φ, ⟪x - xopt, m⟫ + β * ‖LinearMap.adjoint L (x - xopt)‖ ≤ s) :
    ∃ p ∈ simplex ι,
      IsLeast (gObj f ξ m L β ξv xopt '' simplex ι) (gObj f ξ m L β ξv xopt p) ∧
      (univ.filter (fun y => p y ≠ 0)).card ≤ Module.finrank ℝ (LinearMap.range L) + 1 ∧
      Module.finrank ℝ (LinearMap.range L) + 1 ≤ Module.finrank ℝ E + 1 ∧
      Dgrow f ξ m L β ξv Φ ≤ gObj f ξ m L β ξv xopt p + s := by
  obtain ⟨p, hp, hmin, hcard⟩ := sparse_optimal (fun y => ⟪xopt - f y, m⟫ + ξv + ξ y)
    (fun y => LinearMap.adjoint L (xopt - f y)) hβ
    (LinearMap.range (LinearMap.adjoint L)) (fun y => LinearMap.mem_range_self _ _)
  rw [finrank_range_adjoint] at hcard
  refine ⟨p, hp, ⟨⟨p, hp, rfl⟩, ?_⟩, hcard,
    Nat.add_le_add_right (Submodule.finrank_le _) 1,
    (Dgrow_le_dualSup hβ hΦ hne hp).trans (dualSup_le_split hβ hne xopt hs p)⟩
  rintro _ ⟨q, hq, rfl⟩
  have := hmin q hq
  rwa [dualObj_eq_gObj f ξ m L β ξv xopt hp, dualObj_eq_gObj f ξ m L β ξv xopt hq] at this

/-- **Theorem `thm:growing-conic-duality`(b), terminal case.**  For a materialised terminal
(`Φ̂(v) = {φ(v)}`) the structural slack vanishes identically and `D̂_t^grow = D_t^grow`. -/
theorem split_socp_terminal [Nonempty ι] (f : ι → E) (ξ : ι → ℝ) (m : E) (L : F →ₗ[ℝ] E)
    (ξv : ℝ) (hβ : 0 ≤ β) (x : E) :
    (∀ x' ∈ ({x} : Set E), ⟪x' - x, m⟫ + β * ‖LinearMap.adjoint L (x' - x)‖ = 0) ∧
    ∃ p ∈ simplex ι,
      IsLeast (gObj f ξ m L β ξv x '' simplex ι) (gObj f ξ m L β ξv x p) ∧
      Dgrow f ξ m L β ξv {x} = gObj f ξ m L β ξv x p + 0 := by
  refine ⟨?_, ?_⟩
  · rintro x' rfl
    simp
  · obtain ⟨p, hp, hleast, heq⟩ := conic_dual_terminal_eq f ξ m L ξv hβ x
    refine ⟨p, hp, ⟨⟨p, hp, rfl⟩, ?_⟩, by rw [heq, dualSup_singleton, add_zero]⟩
    rintro _ ⟨q, hq, rfl⟩
    have := hleast.2 ⟨q, hq, rfl⟩
    rwa [dualSup_singleton, dualSup_singleton] at this

/-- **Theorem `thm:growing-conic-duality`(b), box envelopes.**  For the coordinate box
`[c - h, c + h]` (coordinates in an orthonormal basis `b`) with the mean-optimal anchor
`xopt_j = c_j + sign(m_j) h_j`, the closed form
`s_opt = ∑_j 2 h_j [β ‖Lᵀ e_j‖ - |m_j|]_+` is a sound structural slack.  In particular it is
`0` once `β ‖Lᵀ e_j‖ ≤ |m_j|` for every `j` (`box_slack_collapse`). -/
theorem box_slack_sound {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (m : E)
    (L : F →ₗ[ℝ] E) (hβ : 0 ≤ β) (c xopt : E) (h : κ → ℝ)
    (hopt : ∀ j, ⟪b j, xopt - c⟫ = Real.sign ⟪b j, m⟫ * h j)
    {x : E} (hx : ∀ j, |⟪b j, x - c⟫| ≤ h j) :
    ⟪x - xopt, m⟫ + β * ‖LinearMap.adjoint L (x - xopt)‖ ≤
      ∑ j, 2 * h j * max (β * ‖LinearMap.adjoint L (b j)‖ - |⟪b j, m⟫|) 0 := by
  have hd : ∀ j, ⟪b j, x - xopt⟫ = ⟪b j, x - c⟫ - Real.sign ⟪b j, m⟫ * h j := by
    intro j
    rw [← hopt j, ← inner_sub_right, sub_sub_sub_cancel_right]
  have hkey : ∀ j, ⟪b j, x - xopt⟫ * ⟪b j, m⟫ = -(|⟪b j, x - xopt⟫| * |⟪b j, m⟫|) ∧
      |⟪b j, x - xopt⟫| ≤ 2 * h j := by
    intro j
    have hj := abs_le.mp (hx j)
    have e := hd j
    rcases lt_trichotomy ⟪b j, m⟫ 0 with hm | hm | hm
    · rw [Real.sign_of_neg hm] at e
      have hd0 : 0 ≤ ⟪b j, x - xopt⟫ := by linarith
      rw [abs_of_nonneg hd0, abs_of_neg hm]
      exact ⟨by ring, by linarith⟩
    · rw [hm, Real.sign_zero] at e
      rw [hm]
      refine ⟨by simp, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · rw [Real.sign_of_pos hm] at e
      have hd0 : ⟪b j, x - xopt⟫ ≤ 0 := by linarith
      rw [abs_of_nonpos hd0, abs_of_pos hm]
      exact ⟨by ring, by linarith⟩
  have hip : ⟪x - xopt, m⟫ = ∑ j, ⟪b j, x - xopt⟫ * ⟪b j, m⟫ := by
    rw [← b.sum_inner_mul_inner (x - xopt) m]
    exact sum_congr rfl (fun j _ => by rw [real_inner_comm])
  have hnorm : ‖LinearMap.adjoint L (x - xopt)‖ ≤
      ∑ j, |⟪b j, x - xopt⟫| * ‖LinearMap.adjoint L (b j)‖ := by
    conv_lhs => rw [← b.sum_repr' (x - xopt)]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun j _ => ?_)))
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hterm : ∀ j, ⟪b j, x - xopt⟫ * ⟪b j, m⟫ +
      β * (|⟪b j, x - xopt⟫| * ‖LinearMap.adjoint L (b j)‖) ≤
      2 * h j * max (β * ‖LinearMap.adjoint L (b j)‖ - |⟪b j, m⟫|) 0 := by
    intro j
    obtain ⟨h1, h2⟩ := hkey j
    have e : ⟪b j, x - xopt⟫ * ⟪b j, m⟫ +
        β * (|⟪b j, x - xopt⟫| * ‖LinearMap.adjoint L (b j)‖) =
        |⟪b j, x - xopt⟫| * (β * ‖LinearMap.adjoint L (b j)‖ - |⟪b j, m⟫|) := by
      rw [h1]
      ring
    rw [e]
    rcases le_total (β * ‖LinearMap.adjoint L (b j)‖ - |⟪b j, m⟫|) 0 with ht | ht
    · rw [max_eq_right ht, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ht
    · rw [max_eq_left ht]
      exact mul_le_mul_of_nonneg_right h2 ht
  have h3 := mul_le_mul_of_nonneg_left hnorm hβ
  rw [mul_sum] at h3
  calc ⟪x - xopt, m⟫ + β * ‖LinearMap.adjoint L (x - xopt)‖
      ≤ ∑ j, ⟪b j, x - xopt⟫ * ⟪b j, m⟫ +
        ∑ j, β * (|⟪b j, x - xopt⟫| * ‖LinearMap.adjoint L (b j)‖) := by
        rw [hip]
        linarith
    _ = ∑ j, (⟪b j, x - xopt⟫ * ⟪b j, m⟫ +
          β * (|⟪b j, x - xopt⟫| * ‖LinearMap.adjoint L (b j)‖)) := by
        rw [sum_add_distrib]
    _ ≤ _ := sum_le_sum (fun j _ => hterm j)

/-- The box slack self-collapses to `0` once every coordinate sign is statistically
resolved, `β ‖Lᵀ e_j‖ ≤ |m_j|`. -/
theorem box_slack_collapse {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (m : E)
    (L : F →ₗ[ℝ] E) (β : ℝ) (h : κ → ℝ)
    (hres : ∀ j, β * ‖LinearMap.adjoint L (b j)‖ ≤ |⟪b j, m⟫|) :
    ∑ j, 2 * h j * max (β * ‖LinearMap.adjoint L (b j)‖ - |⟪b j, m⟫|) 0 = 0 := by
  refine sum_eq_zero (fun j _ => ?_)
  rw [max_eq_right (by linarith [hres j]), mul_zero]

end Conic

/-! ## Certificates, anytime soundness and pruning (`thm:growing-separation`) -/

section Certificate

variable {V A : Type*} [Fintype V] {G : Implicit V A} (P : Prefix G)
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **Pathwise soundness of a split-envelope certificate.**  `θs` and `mhat` are the true
parameter and the estimate, as linear functionals on features; `W` is a subadditive width
with `gᵀ(θ* - m) ≤ W(g)` (coverage).  If every outside sink `v` has an anchor `xopt v`, a sound
structural slack `s v`, and an inside mixture `p v` with
`(xopt - φ_p)ᵀm + W(xopt - φ_p) + ξ̄(v) + ∑ p_y ξ̄(y) + s(v) ≤ ε`
(that is `D̂_t^grow(v, T_t(a)) ≤ ε`), then `r*(a) ≤ ε` on the full implicit DAG. -/
theorem certificate_sound (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (θs mhat : M →ₗ[ℝ] ℝ) (W : M → ℝ) (hcov : ∀ g, θs g - mhat g ≤ W g)
    (hsub : ∀ g g', W (g + g') ≤ W g + W g')
    (φ : V → M) (Φ : V → Set M) (ξ δs μ : V → ℝ) (hμ : ∀ z, μ z = θs (φ z) + δs z)
    (hsound : ∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    (a : A) (xopt : V → M) (s : V → ℝ) (p : V → V → ℝ)
    (hs : ∀ v ∈ P.O a, ∀ x ∈ Φ v, mhat (x - xopt v) + W (x - xopt v) ≤ s v)
    (hp : ∀ v ∈ P.O a, (∀ y, 0 ≤ p v y) ∧ ∑ y ∈ P.Ta a, p v y = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcert : ∀ v ∈ P.O a, mhat (xopt v - ∑ y ∈ P.Ta a, p v y • φ y) +
      W (xopt v - ∑ y ∈ P.Ta a, p v y • φ y) + ξ v + ∑ y ∈ P.Ta a, p v y * ξ y + s v ≤ ε)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) :
    trueRegret G μ a hZ hS ≤ ε := by
  unfold trueRegret
  rw [sub_le_iff_le_add]
  refine sup'_le _ _ (fun z hz => ?_)
  have hzt : z ∈ G.term := by simpa [Implicit.Zall] using hz
  rcases P.inside_or_outside hroot a hzt with h | ⟨v, hv, hzv⟩
  · linarith [le_sup' (s := G.Sstar a) μ h]
  · have hvs : P.sink v := by
      have : P.sink v ∧ ¬ P.reach a v := by simpa [Prefix.O] using hv
      exact this.1
    obtain ⟨hφ, hδ⟩ := hsound v hvs z hzv
    obtain ⟨hp0, hp1⟩ := hp v hv
    have hc := hcert v hv
    obtain ⟨q, hq⟩ : ∃ q, q = ∑ y ∈ P.Ta a, p v y • φ y := ⟨_, rfl⟩
    rw [← hq] at hc
    have h1 := hcov (φ z - q)
    have e : φ z - q = (φ z - xopt v) + (xopt v - q) := by abel
    have h2 : mhat (φ z - q) = mhat (φ z - xopt v) + mhat (xopt v - q) := by
      rw [e, map_add]
    have h3 : W (φ z - q) ≤ W (φ z - xopt v) + W (xopt v - q) := by
      rw [e]
      exact hsub _ _
    have h4 := hs v hv (φ z) hφ
    have h5 : θs q = ∑ y ∈ P.Ta a, p v y * θs (φ y) := by
      rw [hq, map_sum]
      exact sum_congr rfl (fun y _ => by rw [map_smul, smul_eq_mul])
    have h6 : ∑ y ∈ P.Ta a, p v y * θs (φ y) ≤
        ∑ y ∈ P.Ta a, p v y * ((G.Sstar a).sup' hS μ + ξ y) := by
      refine sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left ?_ (hp0 y))
      have hy' : P.sink y ∧ y ∈ G.term ∧ P.reach a y := by simpa [Prefix.Ta] using hy
      have hyy : y ∈ G.Zof y := by
        simp only [Implicit.Zof, mem_filter, mem_univ, true_and]
        exact ⟨hy'.2.1, Relation.ReflTransGen.refl⟩
      have hd := (hsound y hy'.1 y hyy).2
      have hm := le_sup' (s := G.Sstar a) μ (P.Ta_subset_Sstar a hy)
      rw [hμ y] at hm
      linarith [(abs_le.mp hd).1]
    have h7 : ∑ y ∈ P.Ta a, p v y * ((G.Sstar a).sup' hS μ + ξ y) =
        (G.Sstar a).sup' hS μ + ∑ y ∈ P.Ta a, p v y * ξ y := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, hp1, one_mul]
    have h8 : θs (φ z) = θs (φ z - q) + θs q := by
      rw [map_sub]
      ring
    rw [hμ z]
    linarith [(abs_le.mp hδ).2]

end Certificate

section MatrixForm

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear functional `g ↦ gᵀθ`. -/
def dotL (θ : n → ℝ) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun g := g ⬝ᵥ θ
  map_add' a b := add_dotProduct a b θ
  map_smul' c a := by simp [smul_dotProduct]

/-- Cauchy--Schwarz between the `V⁻¹` and the `V` geometry:
`(gᵀe)² ≤ ‖g‖²_{V⁻¹} · ‖e‖²_V`. -/
lemma width_cs {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (g e : n → ℝ) : (g ⬝ᵥ e) ^ 2 ≤ qinv Vm g * (e ⬝ᵥ Vm *ᵥ e) := by
  have h := cauchy_schwarz_matrix hV.symm (hV.psd hlam) (Vm⁻¹ *ᵥ g) e
  have e1 : (Vm⁻¹ *ᵥ g) ⬝ᵥ Vm *ᵥ e = g ⬝ᵥ e := by
    rw [dotProduct_mulVec_symm hV.symm e (Vm⁻¹ *ᵥ g), hV.mul_inv_mulVec hlam, dotProduct_comm]
  rw [e1, ← hV.qinv_eq hlam] at h
  exact h

/-- On the confidence ellipsoid `‖θ̂ - θ*‖_V ≤ β`, every contrast satisfies
`|gᵀ(θ̂ - θ*)| ≤ β ‖g‖_{V⁻¹}`. -/
lemma width_le {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    {β : ℝ} {e : n → ℝ} (he : Real.sqrt (e ⬝ᵥ Vm *ᵥ e) ≤ β) (g : n → ℝ) :
    |g ⬝ᵥ e| ≤ β * Real.sqrt (qinv Vm g) := by
  have hq := hV.qinv_nonneg hlam g
  have h := width_cs hV hlam g e
  calc |g ⬝ᵥ e| = Real.sqrt ((g ⬝ᵥ e) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (qinv Vm g * (e ⬝ᵥ Vm *ᵥ e)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (qinv Vm g) * Real.sqrt (e ⬝ᵥ Vm *ᵥ e) := Real.sqrt_mul hq _
    _ ≤ Real.sqrt (qinv Vm g) * β := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    _ = β * Real.sqrt (qinv Vm g) := mul_comm _ _

variable {V A : Type*} [Fintype V] {G : Implicit V A}

/-- `R̂_t^grow(a) ≤ ε`, with its witnesses: every outside sink `v` has an anchor `xopt v`, a
sound structural slack `s v ≥ sup_{x ∈ Φ̂(v)} [(x - xopt)ᵀm + β‖x - xopt‖_{V⁻¹}]` and a dual
witness `p v ∈ Δ(T_t(a))` with
`(xopt - φ_p)ᵀm + β‖xopt - φ_p‖_{V⁻¹} + ξ̄(v) + ∑ p_y ξ̄(y) + s(v) ≤ ε`, i.e.
`D̂_t^grow(v, T_t(a)) ≤ ε` in `eq:growing-split-socp` (with `Σ_t = V_t⁻¹`). -/
def GrowCert (P : Prefix G) (φ : V → n → ℝ) (Φ : V → Set (n → ℝ)) (ξ : V → ℝ) (mhat : n → ℝ)
    (Vm : Matrix n n ℝ) (β : ℝ) (a : A) (ε : ℝ) : Prop :=
  ∃ (xopt : V → n → ℝ) (s : V → ℝ) (p : V → V → ℝ),
    (∀ v ∈ P.O a, ∀ x ∈ Φ v,
      (x - xopt v) ⬝ᵥ mhat + β * Real.sqrt (qinv Vm (x - xopt v)) ≤ s v) ∧
    (∀ v ∈ P.O a, (∀ y, 0 ≤ p v y) ∧ ∑ y ∈ P.Ta a, p v y = 1) ∧
    (∀ v ∈ P.O a, (xopt v - ∑ y ∈ P.Ta a, p v y • φ y) ⬝ᵥ mhat +
      β * Real.sqrt (qinv Vm (xopt v - ∑ y ∈ P.Ta a, p v y • φ y)) + ξ v +
      ∑ y ∈ P.Ta a, p v y * ξ y + s v ≤ ε)

/-- **Deterministic core of Theorem `thm:growing-separation`(a).**  On the event
`‖θ̂_t - θ*‖_{V_t} ≤ β_t`, a certificate `R̂_t^grow(a) ≤ ε` on any prefix-DAG with sound
envelopes implies `r*(a) ≤ ε` on the full implicit DAG. -/
theorem growCert_sound (P : Prefix G) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (θs mhat : n → ℝ) {β : ℝ}
    (hcov : Real.sqrt ((mhat - θs) ⬝ᵥ Vm *ᵥ (mhat - θs)) ≤ β)
    (φ : V → n → ℝ) (Φ : V → Set (n → ℝ)) (ξ δs μ : V → ℝ)
    (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z)
    (hsound : ∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    (a : A) {ε : ℝ} (hε : 0 ≤ ε) (hcert : GrowCert P φ Φ ξ mhat Vm β a ε)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) :
    trueRegret G μ a hZ hS ≤ ε := by
  obtain ⟨xopt, s, p, hs, hp, hc⟩ := hcert
  have hβ : 0 ≤ β := (Real.sqrt_nonneg _).trans hcov
  refine certificate_sound P hroot (dotL θs) (dotL mhat)
    (fun g => β * Real.sqrt (qinv Vm g)) ?_ ?_ φ Φ ξ δs μ hμ hsound a xopt s p hs hp hε hc hZ hS
  · intro g
    have h := width_le hV hlam hcov g
    have e : g ⬝ᵥ (mhat - θs) = g ⬝ᵥ mhat - g ⬝ᵥ θs := dotProduct_sub _ _ _
    rw [e] at h
    show g ⬝ᵥ θs - g ⬝ᵥ mhat ≤ _
    linarith [(abs_le.mp h).1]
  · intro g g'
    have := mul_le_mul_of_nonneg_left (hV.sqrt_qinv_add_le hlam g g') hβ
    linarith

open MeasureTheory

/-- **Theorem `thm:growing-separation`(a): anytime soundness independent of `|Z*|`.**
Observations `y_s = φ_{x_s}ᵀθ* + δ*(x_s) + η_s` with predictable features, `|δ*| ≤ ξ̄_max`,
`‖θ*‖ ≤ B_θ` and conditionally `σ`-sub-Gaussian noise.  With the residual-inflated radius
`β_t^rob = √λ B_θ + σ √(2 log(1/δ) + log(det V_t / λ^d)) + ξ̄_max √t`, with probability at least
`1 - δ`, simultaneously for all `t`, all prefix-DAGs with sound envelopes, all root actions
and all `ε ≥ 0`: a certificate `R̂_t^grow(a) ≤ ε` implies `r*(a) ≤ ε` on the full implicit
DAG `G*`.  Neither the radius nor the probability depends on `|Z*|`.  (The coverage statement
`P(∀ t, θ* ∈ Θ_t) ≥ 1 - δ` itself is `JointRootCert.misspec_radius_whp`.) -/
theorem growing_anytime_sound {Ω : Type*} {m0 : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (ℱ : Filtration ℕ m0) {σ lam δ ξmax B : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hδ : 0 < δ) (hB : 0 ≤ B) (hξ : 0 ≤ ξmax)
    {η : ℕ → Ω → ℝ} {feat : ℕ → Ω → n → ℝ} (bias : ℕ → Ω → ℝ) (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ 2) (hbias : ∀ s ω, |bias s ω| ≤ ξmax)
    (hfeat : ∀ s, Measurable[ℱ s] (feat s)) (hη : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hsub : ∀ s, CondSubG μP (ℱ s) (η s) σ)
    (G : Implicit V A) (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (φ : V → n → ℝ) (δs μ : V → ℝ) (hμ : ∀ z, μ z = φ z ⬝ᵥ θs + δs z) :
    μP {ω | ∃ t : ℕ, ∃ (P : Prefix G) (Φ : V → Set (n → ℝ)) (ξ : V → ℝ) (a : A) (ε : ℝ)
        (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty),
        (∀ v, P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v) ∧ 0 ≤ ε ∧
        GrowCert P φ Φ ξ
          ((ridgeDesign lam (fun s : Fin t => feat s ω))⁻¹ *ᵥ
            (∑ s : Fin t, (feat s ω ⬝ᵥ θs + bias s ω + η s ω) • feat s ω))
          (ridgeDesign lam (fun s : Fin t => feat s ω))
          (Real.sqrt lam * B + σ * Real.sqrt (2 * Real.log (1 / δ) +
            Real.log ((ridgeDesign lam (fun s : Fin t => feat s ω)).det /
              lam ^ Fintype.card n)) + ξmax * Real.sqrt t) a ε ∧
        ε < trueRegret G μ a hZ hS} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (misspec_radius_whp ℱ hσ hlam hδ hB hξ bias θs hθ hbias hfeat hη hsub)
  rintro ω ⟨t, P, Φ, ξ, a, ε, hZ, hS, hsound, hε, hcert, hlt⟩
  refine ⟨t, ?_⟩
  by_contra hcon
  exact absurd hlt (not_lt.mpr (growCert_sound P hroot (ridgeDesign_coercive lam _) hlam θs _
    (not_lt.mp hcon) φ Φ ξ δs μ hμ hsound a hε hcert hZ hS))

/-- **Theorem `thm:growing-separation`(b): pruning guarantee.**  While the optimistic root is
not certified (`R̂_t^grow(b_t) = [max_v D̂_t^grow(v)]_+ > ε`), the active challenger `v_t`
(a maximiser of `D̂_t^grow` over the outside sinks, the only node Rule 2 may expand) has
`D̂_t^grow(v_t) > ε`.  Hence an outside node with `D̂_t^grow(v) ≤ ε` is never the active
challenger and is never expanded by Rule 2. -/
theorem growing_pruning_rule {ι : Type*} (O : Finset ι) (D : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hne : O.Nonempty) (hnot : ε < max 0 (O.sup' hne D)) {vt : ι}
    (hmax : ∀ v ∈ O, D v ≤ D vt) {v : ι} (hv : D v ≤ ε) : ε < D vt ∧ v ≠ vt := by
  have h1 : ε < O.sup' hne D := by
    rcases lt_max_iff.mp hnot with h | h
    · exact absurd h (not_lt.mpr hε)
    · exact h
  have h2 : O.sup' hne D ≤ D vt := sup'_le _ _ hmax
  refine ⟨lt_of_lt_of_le h1 h2, ?_⟩
  rintro rfl
  linarith

end MatrixForm

/-! ## Observation cost and gap-dependent pruning (`thm:growing-finite-sample`) -/

section FiniteSample

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [Fintype X]

/-- **Width lemma for Growing CD-Joint.**  `s` is the structural slack of the active
challenger and `g` the contrast in use.  `hD`: the certificate value at that contrast exceeds
`ε` (the root is not certified; for the direct contrast the one-vertex mixture is feasible).
`hcase`: either the estimated advantage is at most `ε/2` and Rule 2 did not fire
(`s ≤ η · w_stat`), or the contrast is `φ_v^opt - φ(y^opt)` for an optimistic inside
terminal.  Then `‖g‖_{V⁻¹} > ε / (2 (1 + η) β)`. -/
theorem grow_width {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    {ε β η s : ℝ} (hε : 0 ≤ ε) (hβ : 0 < β) (hη : 0 ≤ η) (θ g : n → ℝ)
    (hD : ε < g ⬝ᵥ θ + β * Real.sqrt (qinv Vm g) + s)
    (hcase : (g ⬝ᵥ θ ≤ ε / 2 ∧ s ≤ η * (β * Real.sqrt (qinv Vm g))) ∨
      ∃ fz fy : n → ℝ, g = fz - fy ∧
        fz ⬝ᵥ θ + β * Real.sqrt (qinv Vm fz) + s ≤ fy ⬝ᵥ θ + β * Real.sqrt (qinv Vm fy)) :
    ε ^ 2 / (4 * (1 + η) ^ 2 * β ^ 2) < qinv Vm g := by
  have hq : 0 ≤ qinv Vm g := hV.qinv_nonneg hlam g
  have hN : 0 ≤ Real.sqrt (qinv Vm g) := Real.sqrt_nonneg _
  have hw : 0 ≤ β * Real.sqrt (qinv Vm g) := mul_nonneg hβ.le hN
  have hηw : 0 ≤ η * (β * Real.sqrt (qinv Vm g)) := mul_nonneg hη hw
  have hkey : ε < 2 * (1 + η) * (β * Real.sqrt (qinv Vm g)) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨fz, fy, rfl, hopt⟩
    · linarith
    · have htri : Real.sqrt (qinv Vm fy) ≤
          Real.sqrt (qinv Vm fz) + Real.sqrt (qinv Vm (fz - fy)) := by
        have := hV.sqrt_qinv_sub_le hlam fz (fz - fy)
        rwa [sub_sub_cancel] at this
      have h1 : (fz - fy) ⬝ᵥ θ = fz ⬝ᵥ θ - fy ⬝ᵥ θ := sub_dotProduct _ _ _
      have h2 : β * Real.sqrt (qinv Vm fy) ≤
          β * (Real.sqrt (qinv Vm fz) + Real.sqrt (qinv Vm (fz - fy))) :=
        mul_le_mul_of_nonneg_left htri hβ.le
      rw [h1] at hD
      linarith
  have h1η : 0 < 1 + η := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have hsq : Real.sqrt (qinv Vm g) ^ 2 = qinv Vm g := Real.sq_sqrt hq
  have : ε ^ 2 < (2 * (1 + η) * (β * Real.sqrt (qinv Vm g))) ^ 2 :=
    pow_lt_pow_left₀ hkey hε (by norm_num)
  calc ε ^ 2 < (2 * (1 + η) * (β * Real.sqrt (qinv Vm g))) ^ 2 := this
    _ = Real.sqrt (qinv Vm g) ^ 2 * (4 * (1 + η) ^ 2 * β ^ 2) := by ring
    _ = qinv Vm g * (4 * (1 + η) ^ 2 * β ^ 2) := by rw [hsq]

/-- **One step of the potential argument on a growing dictionary.**  The contrast is a
combination of the *materialised* features `φ(T)` with `ℓ¹` weight at most `K`, and the query
maximises the score over `T`. -/
theorem grow_step {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (φ : X → n → ℝ) (cost : X → ℝ) {cmax Lsq K : ℝ}
    (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hK : 0 < K)
    (T : Finset X) (g : n → ℝ) (a : X → ℝ) (hg : g = ∑ x ∈ T, a x • φ x)
    (ha : ∑ x ∈ T, |a x| ≤ K) (xs : X) (hxs : xs ∈ T)
    (hsel : ∀ y ∈ T, cdScore Vm φ cost g y ≤ cdScore Vm φ cost g xs) :
    cost xs * qinv Vm g / (K ^ 2 * cmax * (1 + Lsq / lam)) ≤
      qinv Vm (φ xs) / (1 + qinv Vm (φ xs)) := by
  have hQ : 0 ≤ qinv Vm g := hV.qinv_nonneg hlam g
  have hP : 0 ≤ qinv Vm (φ xs) := hV.qinv_nonneg hlam _
  have hcmax : 0 < cmax := (hcost xs).1.trans_le (hcost xs).2
  have hLsq : 0 ≤ Lsq := (dotProduct_self_nonneg' (φ xs)).trans (hφ xs)
  have hKk : 0 < 1 + Lsq / lam := by positivity
  have hWg : Vm⁻¹ *ᵥ g = ∑ x ∈ T, a x • (Vm⁻¹ *ᵥ φ x) := by
    conv_lhs => rw [hg]
    rw [mulVec_sum]
    exact sum_congr rfl (fun x _ => mulVec_smul _ _ _)
  have hQsum : qinv Vm g = ∑ x ∈ T, a x * (g ⬝ᵥ Vm⁻¹ *ᵥ φ x) := by
    unfold qinv
    rw [hWg, dotProduct_sum]
    exact sum_congr rfl (fun x _ => by rw [dotProduct_smul, smul_eq_mul])
  obtain ⟨xt, hxtT, hxt⟩ := exists_mem_eq_sup' ⟨xs, hxs⟩ (fun x => |g ⬝ᵥ Vm⁻¹ *ᵥ φ x|)
  have hmax : ∀ x ∈ T, |g ⬝ᵥ Vm⁻¹ *ᵥ φ x| ≤ |g ⬝ᵥ Vm⁻¹ *ᵥ φ xt| := fun x hx =>
    hxt ▸ le_sup' (fun x => |g ⬝ᵥ Vm⁻¹ *ᵥ φ x|) hx
  have hQle : qinv Vm g ≤ K * |g ⬝ᵥ Vm⁻¹ *ᵥ φ xt| := by
    rw [hQsum]
    calc ∑ x ∈ T, a x * (g ⬝ᵥ Vm⁻¹ *ᵥ φ x)
        ≤ ∑ x ∈ T, |a x| * |g ⬝ᵥ Vm⁻¹ *ᵥ φ xt| := sum_le_sum (fun x hx => by
          calc a x * (g ⬝ᵥ Vm⁻¹ *ᵥ φ x) ≤ |a x * (g ⬝ᵥ Vm⁻¹ *ᵥ φ x)| := le_abs_self _
            _ = |a x| * |g ⬝ᵥ Vm⁻¹ *ᵥ φ x| := abs_mul _ _
            _ ≤ |a x| * |g ⬝ᵥ Vm⁻¹ *ᵥ φ xt| :=
                mul_le_mul_of_nonneg_left (hmax x hx) (abs_nonneg _))
      _ = (∑ x ∈ T, |a x|) * |g ⬝ᵥ Vm⁻¹ *ᵥ φ xt| := by rw [sum_mul]
      _ ≤ K * |g ⬝ᵥ Vm⁻¹ *ᵥ φ xt| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hB : qinv Vm g ^ 2 ≤ K ^ 2 * (g ⬝ᵥ Vm⁻¹ *ᵥ φ xt) ^ 2 := by
    have := pow_le_pow_left₀ hQ hQle 2
    rw [mul_pow, sq_abs] at this
    exact this
  have hPt : 0 ≤ qinv Vm (φ xt) := hV.qinv_nonneg hlam _
  have hden : cost xt * (1 + qinv Vm (φ xt)) ≤ cmax * (1 + Lsq / lam) := by
    have h1 : qinv Vm (φ xt) ≤ Lsq / lam :=
      (hV.qinv_le hlam _).trans (div_le_div_of_nonneg_right (hφ xt) hlam.le)
    exact mul_le_mul (hcost xt).2 (by linarith) (by linarith) hcmax.le
  have hdenpos : 0 < cost xt * (1 + qinv Vm (φ xt)) := mul_pos (hcost xt).1 (by linarith)
  have hlow : qinv Vm g ^ 2 / (K ^ 2 * cmax * (1 + Lsq / lam)) ≤ cdScore Vm φ cost g xt := by
    unfold cdScore
    rw [div_le_div_iff₀ (by positivity) hdenpos]
    calc qinv Vm g ^ 2 * (cost xt * (1 + qinv Vm (φ xt)))
        ≤ qinv Vm g ^ 2 * (cmax * (1 + Lsq / lam)) :=
          mul_le_mul_of_nonneg_left hden (sq_nonneg _)
      _ ≤ (K ^ 2 * (g ⬝ᵥ Vm⁻¹ *ᵥ φ xt) ^ 2) * (cmax * (1 + Lsq / lam)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (g ⬝ᵥ Vm⁻¹ *ᵥ φ xt) ^ 2 * (K ^ 2 * cmax * (1 + Lsq / lam)) := by ring
  have hup : cdScore Vm φ cost g xs ≤
      qinv Vm g * qinv Vm (φ xs) / (cost xs * (1 + qinv Vm (φ xs))) := by
    unfold cdScore
    exact div_le_div_of_nonneg_right (hV.cauchy_schwarz_inv hlam g (φ xs))
      (mul_pos (hcost xs).1 (by linarith)).le
  have e : 4 * (K ^ 2 / 4 * cmax) * (1 + Lsq / lam) = K ^ 2 * cmax * (1 + Lsq / lam) := by
    ring
  have hfin := real_step hQ hP (hcost xs).1 (show 0 < K ^ 2 / 4 * cmax by positivity) hKk
    (by
      rw [e]
      exact (hlow.trans (hsel xt hxtT)).trans hup)
  rwa [e] at hfin

/-- **Theorem `thm:growing-finite-sample`(a): `|Z*|`-independent observation cost.**
Steps `t < τ` are the measurement steps of Growing CD-Joint before termination (expansions do
not change the design matrix); `T t` is the set of materialised terminals, `x t ∈ T t` the
query, `g t` the safeguarded contrast, `mhat t`, `β t ≤ B` the estimate and radius
(`B = β_{τ-1}` for a nondecreasing radius), `sopt t` the structural slack of the active
challenger.  Hypotheses per step: not certified (`hD`), Rule 2 did not fire or the safeguard
is active (`hcase`), the active anchor lies in the `κ_T`-scaled symmetric hull of `φ(T_t)`
and the contrast is anchor minus an inside mixture (`hdict`), and Rule 3 maximises the score
over `T_t` (`hsel`).  Then
`∑ c_{x_{t+1}} ≤ 4 (κ_T+1)² (1+η)² c_max (1 + L²/λ) B² / ε² · log (det V_τ / λ^d)`,
which does not involve `|Z*|` (`X` is the full terminal set, entering only through `d`). -/
theorem growing_cost {lam : ℝ} (hlam : 0 < lam) (φ : X → n → ℝ) (cost : X → ℝ)
    {cmax Lsq ε B κT η : ℝ} (hcost : ∀ x, 0 < cost x ∧ cost x ≤ cmax) (hcmax : 0 < cmax)
    (hφ : ∀ x, φ x ⬝ᵥ φ x ≤ Lsq) (hLsq : 0 ≤ Lsq) (hε : 0 < ε) (hB : 0 < B)
    (hκ : 0 ≤ κT) (hη : 0 ≤ η)
    (τ : ℕ) (x : ℕ → X) (T : ℕ → Finset X) (g mhat : ℕ → n → ℝ) (β sopt : ℕ → ℝ)
    (hβ : ∀ t < τ, 0 < β t ∧ β t ≤ B)
    (hD : ∀ t < τ, ε < g t ⬝ᵥ mhat t +
      β t * Real.sqrt (qinv (design lam φ x t) (g t)) + sopt t)
    (hcase : ∀ t < τ, (g t ⬝ᵥ mhat t ≤ ε / 2 ∧
        sopt t ≤ η * (β t * Real.sqrt (qinv (design lam φ x t) (g t)))) ∨
      ∃ fz fy : n → ℝ, g t = fz - fy ∧
        fz ⬝ᵥ mhat t + β t * Real.sqrt (qinv (design lam φ x t) fz) + sopt t ≤
          fy ⬝ᵥ mhat t + β t * Real.sqrt (qinv (design lam φ x t) fy))
    (hdict : ∀ t < τ, ∃ α q : X → ℝ,
      g t = ∑ y ∈ T t, α y • φ y - ∑ y ∈ T t, q y • φ y ∧
      ∑ y ∈ T t, |α y| ≤ κT ∧ (∀ y, 0 ≤ q y) ∧ ∑ y ∈ T t, q y = 1)
    (hx : ∀ t < τ, x t ∈ T t)
    (hsel : ∀ t < τ, ∀ y ∈ T t, cdScore (design lam φ x t) φ cost (g t) y ≤
      cdScore (design lam φ x t) φ cost (g t) (x t)) :
    ∑ t ∈ range τ, cost (x t) ≤
      4 * (κT + 1) ^ 2 * (1 + η) ^ 2 * cmax * (1 + Lsq / lam) * B ^ 2 / ε ^ 2 *
        Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) := by
  have hKk : 0 < 1 + Lsq / lam := by positivity
  have hK1 : 0 < κT + 1 := by linarith
  have h1η : 0 < 1 + η := by linarith
  set κ := ε ^ 2 / (4 * (κT + 1) ^ 2 * (1 + η) ^ 2 * cmax * (1 + Lsq / lam) * B ^ 2) with hκdef
  have hκpos : 0 < κ := by positivity
  have hstep : ∀ t ∈ range τ, cost (x t) * κ ≤
      Real.log (design lam φ x (t + 1)).det - Real.log (design lam φ x t).det := by
    intro t ht
    have ht' : t < τ := mem_range.mp ht
    obtain ⟨α, q, hga, hα, hq0, hq1⟩ := hdict t ht'
    have hVt := design_coercive lam φ x t
    have hP : 0 ≤ qinv (design lam φ x t) (φ (x t)) := hVt.qinv_nonneg hlam _
    have hβt := hβ t ht'
    have hwidth := grow_width hVt hlam hε.le hβt.1 hη (mhat t) (g t) (hD t ht') (hcase t ht')
    have hga' : g t = ∑ y ∈ T t, (α y - q y) • φ y := by
      rw [hga, ← sum_sub_distrib]
      exact sum_congr rfl (fun y _ => (sub_smul _ _ _).symm)
    have hl1 : ∑ y ∈ T t, |α y - q y| ≤ κT + 1 := by
      calc ∑ y ∈ T t, |α y - q y| ≤ ∑ y ∈ T t, (|α y| + q y) := sum_le_sum (fun y _ => by
            have := abs_sub (α y) (q y)
            rwa [abs_of_nonneg (hq0 y)] at this)
        _ = ∑ y ∈ T t, |α y| + 1 := by rw [sum_add_distrib, hq1]
        _ ≤ κT + 1 := by linarith
    have h1 := grow_step hVt hlam φ cost hcost hφ hK1 (T t) (g t) _ hga' hl1 (x t) (hx t ht')
      (hsel t ht')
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
    have h4 : κ ≤ qinv (design lam φ x t) (g t) / ((κT + 1) ^ 2 * cmax * (1 + Lsq / lam)) := by
      have h5 : ε ^ 2 / (4 * (1 + η) ^ 2 * B ^ 2) ≤ ε ^ 2 / (4 * (1 + η) ^ 2 * β t ^ 2) := by
        have hb : β t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hβt.1.le hβt.2 2
        have hbpos : 0 < 4 * (1 + η) ^ 2 * β t ^ 2 := by
          have := hβt.1
          positivity
        exact div_le_div_of_nonneg_left (by positivity) hbpos
          (mul_le_mul_of_nonneg_left hb (by positivity))
      have h6 : κ = ε ^ 2 / (4 * (1 + η) ^ 2 * B ^ 2) /
          ((κT + 1) ^ 2 * cmax * (1 + Lsq / lam)) := by
        rw [hκdef, div_div]
        congr 1
        ring
      rw [h6]
      exact div_le_div_of_nonneg_right (h5.trans hwidth.le) (by positivity)
    have h7 : cost (x t) * κ ≤ cost (x t) * qinv (design lam φ x t) (g t) /
        ((κT + 1) ^ 2 * cmax * (1 + Lsq / lam)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h4 (hcost (x t)).1.le
    rw [h3]
    exact (h7.trans h1).trans h2
  have hsum : (∑ t ∈ range τ, cost (x t)) * κ ≤
      Real.log (design lam φ x τ).det - Real.log (design lam φ x 0).det := by
    rw [sum_mul, ← sum_range_sub (fun t => Real.log (design lam φ x t).det) τ]
    exact sum_le_sum hstep
  have hlog : Real.log (design lam φ x τ).det - Real.log (design lam φ x 0).det =
      Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) := by
    rw [design_det_zero, Real.log_div (design_det_pos hlam φ x τ).ne' (by positivity)]
  rw [hlog] at hsum
  have hfin : ∑ t ∈ range τ, cost (x t) ≤
      Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) / κ :=
    (le_div_iff₀ hκpos).mpr hsum
  refine hfin.trans (le_of_eq ?_)
  rw [hκdef]
  field_simp

/-- With `κ_T = 1` and `η = 0` the constant is the finite-DAG constant `16` of
`thm:t4-finite-sample`. -/
theorem growing_cost_const : (4 : ℝ) * (1 + 1) ^ 2 * (1 + 0) ^ 2 = 16 := by norm_num

/-- **Theorem `thm:growing-finite-sample`(b): gap-dependent expansion pruning.**  On the
event `‖θ̂_t - θ*‖_{V_t} ≤ β_t` (realizable model), let `y*` be a materialised inside witness
with `φ(y*)ᵀθ* = V* - δ_in`, and `v` an outside node with anchor `xopt ∈ Φ̂(v)` and envelope
gap `Δ_env ≤ V* - sup_{x ∈ Φ̂(v)} xᵀθ*`.  If
`2 β ‖xopt - φ(y*)‖_{V⁻¹} + s_opt ≤ Δ_env - δ_in - ε` (and `ε ≥ 0`; the argument in fact
gives the bound `-ε`, so `+ ε` on the right would suffice), the certificate value at
the one-vertex mixture `δ_{y*}` is at most `ε`; hence `D̂_t^grow(v, T_t(a*)) ≤ ε` and, by
`growing_pruning_rule`, `v` is never the active challenger of Rule 2. -/
theorem growing_prune_gap {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (θs mhat : n → ℝ) {β : ℝ}
    (hcov : Real.sqrt ((mhat - θs) ⬝ᵥ Vm *ᵥ (mhat - θs)) ≤ β)
    (Φ : Set (n → ℝ)) (xopt : n → ℝ) (hxopt : xopt ∈ Φ) (φ : X → n → ℝ) (T : Finset X)
    (ystar : X) (hy : ystar ∈ T) {Vstar Δenv δin s ε : ℝ} (hε : 0 ≤ ε)
    (hΔ : ∀ x ∈ Φ, x ⬝ᵥ θs ≤ Vstar - Δenv) (hin : φ ystar ⬝ᵥ θs = Vstar - δin)
    (hgap : 2 * β * Real.sqrt (qinv Vm (xopt - φ ystar)) + s ≤ Δenv - δin - ε) :
    (xopt - φ ystar) ⬝ᵥ mhat + β * Real.sqrt (qinv Vm (xopt - φ ystar)) + s ≤ ε ∧
    ∃ p : X → ℝ, (∀ y, 0 ≤ p y) ∧ ∑ y ∈ T, p y = 1 ∧
      (xopt - ∑ y ∈ T, p y • φ y) ⬝ᵥ mhat +
        β * Real.sqrt (qinv Vm (xopt - ∑ y ∈ T, p y • φ y)) + s ≤ ε := by
  have hmain : (xopt - φ ystar) ⬝ᵥ mhat + β * Real.sqrt (qinv Vm (xopt - φ ystar)) + s ≤ ε := by
    have h := width_le hV hlam hcov (xopt - φ ystar)
    have e1 : (xopt - φ ystar) ⬝ᵥ (mhat - θs) =
        (xopt - φ ystar) ⬝ᵥ mhat - (xopt - φ ystar) ⬝ᵥ θs := dotProduct_sub _ _ _
    have e2 : (xopt - φ ystar) ⬝ᵥ θs = xopt ⬝ᵥ θs - φ ystar ⬝ᵥ θs := sub_dotProduct _ _ _
    rw [e1, e2] at h
    linarith [(abs_le.mp h).2, hΔ xopt hxopt]
  refine ⟨hmain, fun y => if y = ystar then 1 else 0, fun y => by
      show (0 : ℝ) ≤ if y = ystar then 1 else 0
      split_ifs <;> norm_num,
    by simp [hy], ?_⟩
  have e : ∑ y ∈ T, (if y = ystar then (1 : ℝ) else 0) • φ y = φ ystar := by
    simp [ite_smul, hy]
  rw [e]
  exact hmain

end FiniteSample

/-! ## Cost-normalised progress (`thm:joint-cost-complexity`) -/

section JointCost

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact rank-one update of a squared contrast width, `V⁺ = V + φ_x φ_xᵀ` (unit noise):
`‖g‖²_{V⁺⁻¹} = ‖g‖²_{V⁻¹} - (gᵀV⁻¹φ_x)² / (1 + ‖φ_x‖²_{V⁻¹})`. -/
lemma qinv_update {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    (g φx : n → ℝ) :
    qinv (Vm + vecMulVec φx φx) g =
      qinv Vm g - (g ⬝ᵥ Vm⁻¹ *ᵥ φx) ^ 2 / (1 + qinv Vm φx) := by
  have h := hV.qinv_rank_one_update hlam φx g 0
  rw [zero_smul, add_zero] at h
  rw [h, dotProduct_mulVec_symm hV.inv_symm g φx]
  ring

/-- The closed-form one-step width reduction `Δw_stat(v | x)` of a contrast `g`. -/
def dW (Vm : Matrix n n ℝ) (β : ℝ) (g φx : n → ℝ) : ℝ :=
  β * (Real.sqrt (qinv Vm g) -
    Real.sqrt (max (qinv Vm g - (g ⬝ᵥ Vm⁻¹ *ᵥ φx) ^ 2 / (1 + qinv Vm φx)) 0))

/-- `Δw_stat(v | x)` is the exact decrease of the contrast width under the stored update. -/
lemma dW_eq {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam) (β : ℝ)
    (g φx : n → ℝ) :
    dW Vm β g φx = β * Real.sqrt (qinv Vm g) -
      β * Real.sqrt (qinv (Vm + vecMulVec φx φx) g) := by
  have h0 : 0 ≤ qinv Vm g - (g ⬝ᵥ Vm⁻¹ *ᵥ φx) ^ 2 / (1 + qinv Vm φx) := by
    rw [← qinv_update hV hlam]
    exact (hV.rank_one φx).qinv_nonneg hlam g
  rw [dW, max_eq_left h0, qinv_update hV hlam]
  ring

/-- **Proposition `thm:joint-cost-complexity`, width bound.**  With
`r_x = ‖φ_x‖²_{V⁻¹} / (1 + ‖φ_x‖²_{V⁻¹})`, each contrast width decrease satisfies
`Δw_stat(v | x) ≤ w_stat(v) r_x`. -/
theorem width_decrease_le {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    {β : ℝ} (hβ : 0 ≤ β) (g φx : n → ℝ) :
    dW Vm β g φx ≤ β * Real.sqrt (qinv Vm g) * (qinv Vm φx / (1 + qinv Vm φx)) := by
  unfold dW
  have hQ := hV.qinv_nonneg hlam g
  have hw := hV.qinv_nonneg hlam φx
  have hcs := hV.cauchy_schwarz_inv hlam g φx
  generalize qinv Vm g = Q at hQ hcs ⊢
  generalize qinv Vm φx = w at hw hcs ⊢
  generalize g ⬝ᵥ Vm⁻¹ *ᵥ φx = a at hcs ⊢
  have h1w : 0 < 1 + w := by linarith
  have hr0 : 0 ≤ 1 - w / (1 + w) := by
    rw [sub_nonneg, div_le_one h1w]
    linarith
  have hr1 : 1 - w / (1 + w) ≤ 1 := by
    have := div_nonneg hw h1w.le
    linarith
  have hΔ : a ^ 2 / (1 + w) ≤ Q * (w / (1 + w)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcs h1w.le
  have hR : Q * (1 - w / (1 + w)) ^ 2 ≤ max (Q - a ^ 2 / (1 + w)) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    have h1 : Q * (1 - w / (1 + w)) ^ 2 ≤ Q * (1 - w / (1 + w)) := by
      nlinarith [mul_nonneg (mul_nonneg hQ hr0) (sub_nonneg.mpr hr1)]
    have h2 : Q * (1 - w / (1 + w)) = Q - Q * (w / (1 + w)) := by ring
    linarith
  have hs := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_mul hQ, Real.sqrt_sq hr0] at hs
  have := mul_le_mul_of_nonneg_left hs hβ
  linarith

/-- The measurement score `α_t^meas(x) = (1/c_x) ∑_{v ∈ U} d_v Δw_stat(v | x)`. -/
def alphaMeas {ι : Type*} (Vm : Matrix n n ℝ) (β : ℝ) (U : Finset ι) (d : ι → ℝ)
    (g : ι → n → ℝ) (c : ℝ) (φx : n → ℝ) : ℝ :=
  1 / c * ∑ v ∈ U, d v * dW Vm β (g v) φx

/-- The expansion score `α_t^exp(v) = d_v ρ_pred(v) (s_opt(v) + ξ̄(v)) / c_exp(v)`. -/
def alphaExp (d ρ s ξv c : ℝ) : ℝ := d * (ρ * (s + ξv)) / c

/-- **Proposition `thm:joint-cost-complexity`, aggregate inequality.**
`α_t^meas(x) ≤ (r_x / c_x) ∑_{v ∈ U} d_v w_stat(v)`. -/
theorem alphaMeas_le {ι : Type*} {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam)
    (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β) (U : Finset ι) (d : ι → ℝ) (g : ι → n → ℝ)
    (hd : ∀ v ∈ U, 0 ≤ d v) {c : ℝ} (hc : 0 < c) (φx : n → ℝ) :
    alphaMeas Vm β U d g c φx ≤
      qinv Vm φx / (1 + qinv Vm φx) / c *
        ∑ v ∈ U, d v * (β * Real.sqrt (qinv Vm (g v))) := by
  unfold alphaMeas
  have h : ∑ v ∈ U, d v * dW Vm β (g v) φx ≤
      qinv Vm φx / (1 + qinv Vm φx) * ∑ v ∈ U, d v * (β * Real.sqrt (qinv Vm (g v))) := by
    rw [mul_sum]
    refine sum_le_sum (fun v hv => ?_)
    have := mul_le_mul_of_nonneg_left (width_decrease_le hV hlam hβ (g v) φx) (hd v hv)
    linarith
  calc 1 / c * ∑ v ∈ U, d v * dW Vm β (g v) φx
      ≤ 1 / c * (qinv Vm φx / (1 + qinv Vm φx) *
          ∑ v ∈ U, d v * (β * Real.sqrt (qinv Vm (g v)))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **Proposition `thm:joint-cost-complexity`, single active challenger.**  With one
challenger of positive deficit `d`, if measurement beats expansion (the expansion score does
not exceed the measurement score) and `ρ_pred ≥ ρ > 0`, then
`s_opt ≤ c_{e,max} w_stat / (ρ c_{m,min})`. -/
theorem single_challenger {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    {β : ℝ} (hβ : 0 ≤ β) (g φx : n → ℝ) {d ρpred ρ s ξv cexp cmeas cemax cmmin : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ) (hρp : ρ ≤ ρpred) (hξ : 0 ≤ ξv) (hce : 0 < cexp)
    (hce' : cexp ≤ cemax) (hcm : 0 < cmmin) (hcm' : cmmin ≤ cmeas)
    (hbeat : ¬ (alphaMeas Vm β ({()} : Finset Unit) (fun _ => d) (fun _ => g) cmeas φx <
      alphaExp d ρpred s ξv cexp)) :
    s ≤ cemax * (β * Real.sqrt (qinv Vm g)) / (ρ * cmmin) := by
  have hw0 : 0 ≤ β * Real.sqrt (qinv Vm g) := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hΔ : dW Vm β g φx ≤ β * Real.sqrt (qinv Vm g) := by
    have h1 := width_decrease_le hV hlam hβ g φx
    have hq := hV.qinv_nonneg hlam φx
    have hr : qinv Vm φx / (1 + qinv Vm φx) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left hr hw0
    linarith
  have h := not_lt.mp hbeat
  simp only [alphaMeas, alphaExp, sum_singleton] at h
  have hcmpos : 0 < cmeas := hcm.trans_le hcm'
  have h1 := mul_le_mul_of_nonneg_right h (mul_pos hce hcmpos).le
  have e1 : d * (ρpred * (s + ξv)) / cexp * (cexp * cmeas) =
      d * (ρpred * (s + ξv) * cmeas) := by
    field_simp
  have e2 : 1 / cmeas * (d * dW Vm β g φx) * (cexp * cmeas) =
      d * (dW Vm β g φx * cexp) := by
    field_simp
  rw [e1, e2] at h1
  have h2 : ρpred * (s + ξv) * cmeas ≤ dW Vm β g φx * cexp := le_of_mul_le_mul_left h1 hd
  rw [le_div_iff₀ (mul_pos hρ hcm)]
  rcases le_or_gt (s + ξv) 0 with hneg | hpos
  · have hs0 : s ≤ 0 := by linarith
    have h3 : s * (ρ * cmmin) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 (mul_pos hρ hcm).le
    have h4 : 0 ≤ cemax * (β * Real.sqrt (qinv Vm g)) := mul_nonneg (hce.le.trans hce') hw0
    linarith
  · calc s * (ρ * cmmin) ≤ (s + ξv) * (ρ * cmmin) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_pos hρ hcm).le
      _ ≤ (s + ξv) * (ρpred * cmeas) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hρp hcm' hcm.le (hρ.le.trans hρp)) hpos.le
      _ = ρpred * (s + ξv) * cmeas := by ring
      _ ≤ dW Vm β g φx * cexp := h2
      _ ≤ (β * Real.sqrt (qinv Vm g)) * cemax := mul_le_mul hΔ hce' hce.le hw0
      _ = cemax * (β * Real.sqrt (qinv Vm g)) := by ring

/-- **Proposition `thm:joint-cost-complexity`, limitation.**  With two challengers the
implication fails: in dimension one (`V = 1`, `φ_x = 1`, `β = 1`, unit costs, `ρ = 1`), take
the active challenger with zero contrast (`w_stat = 0`), deficit `1` and slack `s_opt = 1`,
and a second challenger with contrast `1` and deficit `100`.  Measurement beats expanding
the active challenger, yet `s_opt = 1 > 0 = c_{e,max} w_stat / (ρ c_{m,min})`. -/
theorem multi_challenger_counterexample :
    ¬ (alphaMeas (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (univ : Finset (Fin 2)) ![1, 100]
        ![0, fun _ => 1] 1 (fun _ => 1) < alphaExp 1 1 1 0 1) ∧
    ¬ ((1 : ℝ) ≤ 1 * (1 * Real.sqrt (qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) / (1 * 1)) := by
  have q0 : qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ) = 0 := by simp [qinv]
  have q1 : qinv (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (1 : ℝ)) = 1 := by
    simp [qinv, dotProduct]
  have a1 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ
      (fun _ => (1 : ℝ)) = 1 := by
    simp [dotProduct]
  have a0 : (0 : Fin 1 → ℝ) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    simp
  have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) h43
    norm_num at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [not_lt]
    simp only [alphaMeas, alphaExp, dW, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, q0, q1, a0, a1]
    norm_num
    linarith
  · rw [q0]
    norm_num

end JointCost

/-! ## Scope boundaries (`prop:growing-scope`) -/

section Scope

variable {V A : Type*} [Fintype V] {G : Implicit V A} (P : Prefix G)

/-- **Proposition `prop:growing-scope`(a), interval reading.**  On an all-MAX DAG without a
feature model, any deterministic subtree upper bound `U_det(v) ≥ max_{z ∈ Z*(v)} μ*(z)` gives
a sound outside-restricted certificate against the exact values of the materialised inside
terminals: `r*(a) ≤ [max_{v outside} U_det(v) - max_{y ∈ T_t(a)} μ*(y)]_+`. -/
theorem scope_scalar_interval (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (μ Udet : V → ℝ) (a : A) (hU : ∀ v ∈ P.O a, ∀ z ∈ G.Zof v, μ z ≤ Udet v)
    (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) (hT : (P.Ta a).Nonempty) :
    trueRegret G μ a hZ hS ≤
      max 0 (sSup ((fun v => Udet v - (P.Ta a).sup' hT μ) '' (P.O a : Set V))) := by
  refine interval_sound P hroot μ Udet μ a hU (fun _ _ => le_rfl) hZ hS hT (le_max_left _ _) ?_
  intro v hv
  refine le_max_of_le_right ?_
  exact le_csSup ((P.O a).finite_toSet.image _).bddAbove ⟨v, hv, rfl⟩

/-- **Proposition `prop:growing-scope`(a), literal `d = 0` envelope.**  With the zero-
dimensional feature space (`Φ̂(v) = {0}`, `θ* = 0`) and `ξ̄(v) = U_det(v)`, the envelope is
sound in the sense of Definition `def:growing-prefix` exactly when `|μ*(z)| ≤ U_det(v)` for
`z ∈ Z*(v)`, and then Theorem `thm:growing-cancellation`(a) applies verbatim. -/
theorem scope_scalar_envelope (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (μ Udet : V → ℝ) (hU : ∀ v, P.sink v → ∀ z ∈ G.Zof v, |μ z| ≤ Udet v)
    (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) :
    (trueRegret G μ a hZ hS : EReal) ≤
      growRegret P (fun (_ : Unit) (_ : Unit) => (0 : ℝ)) {()} (fun _ => ()) (fun _ => {()})
        Udet a :=
  growing_cancellation_sound P hroot _ _ _ _ Udet () rfl μ μ (fun z => by simp)
    (fun v hv z hz => ⟨rfl, hU v hv z hz⟩) a hZ hS

/-- Terminal values of the MIN--MAX counterexample: `z_in`, `z_trap`, `z_safe`. -/
def mmMu : Fin 3 → ℝ := ![0.9, 0.1, 0.8]

/-- **Proposition `prop:growing-scope`(b): failure of outside-support cancellation in
MIN--MAX games.**  Root actions `a₁ → MIN{z_in, z_trap}`, `a₂ → MIN{z_in, z_safe}`.  The
all-MAX outside-support regret of `a₁` is `[0.8 - max(0.9, 0.1)]_+ = 0`, while the true
minimax values are `V(a₁) = 0.1`, `V(a₂) = 0.8` and the minimax regret of `a₁` is `0.7`. -/
theorem minmax_counterexample :
    max 0 (mmMu 2 - max (mmMu 0) (mmMu 1)) = 0 ∧
    min (mmMu 0) (mmMu 1) = 0.1 ∧ min (mmMu 0) (mmMu 2) = 0.8 ∧
    max (min (mmMu 0) (mmMu 1)) (min (mmMu 0) (mmMu 2)) - min (mmMu 0) (mmMu 1) = 0.7 := by
  have h0 : mmMu 0 = 0.9 := rfl
  have h1 : mmMu 1 = 0.1 := rfl
  have h2 : mmMu 2 = 0.8 := rfl
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [max_def, min_def]

end Scope

/-! ## Oracle interaction and exact coupling -/

section Interaction

variable {Q R : Type*}

/-- The interaction of a deterministic algorithm `alg` (next query from the replies so far,
most recent first) with an oracle `O` (reply from the past queries and the current query).
Returns the past queries and past replies after `k` rounds.  Randomised algorithms and noisy
oracles are obtained by letting `alg` and `O` depend on a sample point `ω`. -/
def run (O : List Q → Q → R) (alg : List R → Q) : ℕ → List Q × List R
  | 0 => ([], [])
  | k + 1 => (alg (run O alg k).2 :: (run O alg k).1,
      O (run O alg k).1 (alg (run O alg k).2) :: (run O alg k).2)

/-- The query issued in round `k`. -/
def queryAt (O : List Q → Q → R) (alg : List R → Q) (k : ℕ) : Q := alg (run O alg k).2

lemma mem_past (O : List Q → Q → R) (alg : List R → Q) (m : ℕ) (q : Q) :
    q ∈ (run O alg m).1 ↔ ∃ k < m, queryAt O alg k = q := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    have e : (run O alg (m + 1)).1 = alg (run O alg m).2 :: (run O alg m).1 := rfl
    rw [e, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨m, Nat.lt_succ_self m, h.symm⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact Or.inr ⟨k, hk', h⟩
      · exact Or.inl h.symm

/-- `q` is issued before the algorithm stops: at some round, with no stop query earlier.
For a stop query this says that the algorithm halts with that output. -/
def Issued (isStop : Q → Prop) (O : List Q → Q → R) (alg : List R → Q) (q : Q) : Prop :=
  ∃ m, queryAt O alg m = q ∧ ∀ k < m, ¬ isStop (queryAt O alg k)

/-- The first stop query is unique. -/
lemma issued_unique (isStop : Q → Prop) (O : List Q → Q → R) (alg : List R → Q) {q q' : Q}
    (h1 : Issued isStop O alg q) (h2 : Issued isStop O alg q') (hs : isStop q)
    (hs' : isStop q') : q = q' := by
  obtain ⟨m, hm, hns⟩ := h1
  obtain ⟨m', hm', hns'⟩ := h2
  rcases lt_trichotomy m m' with h | h | h
  · exact (hns' m h (by rw [hm]; exact hs)).elim
  · subst h
    exact hm.symm.trans hm'
  · exact (hns m' h (by rw [hm']; exact hs')).elim

/-- **Exact coupling.**  Two oracles whose replies can differ only on a stop query or after a
trigger query (`D`) has been issued produce the same transcript, for the same algorithm, as
long as no trigger query is issued before stopping. -/
theorem issued_transfer (O O' : List Q → Q → R) (alg : List R → Q) (isStop D : Q → Prop)
    (hdiff : ∀ past q, O past q ≠ O' past q → isStop q ∨ ∃ b ∈ past, D b)
    (hno : ∀ b, D b → ¬ Issued isStop O' alg b) {q : Q} (h : Issued isStop O alg q) :
    Issued isStop O' alg q := by
  have key : ∀ m, (∀ k < m, ¬ isStop (queryAt O alg k)) →
      ∀ k ≤ m, run O alg k = run O' alg k := by
    intro m
    induction m with
    | zero =>
      intro _ k hk
      obtain rfl := Nat.le_zero.mp hk
      rfl
    | succ m ih =>
      intro hns k hk
      have ih' := ih (fun k hk => hns k (Nat.lt_succ_of_lt hk))
      rcases Nat.le_succ_iff.mp hk with hk' | rfl
      · exact ih' k hk'
      · have hm := ih' m le_rfl
        have hrep : O (run O alg m).1 (alg (run O alg m).2) =
            O' (run O alg m).1 (alg (run O alg m).2) := by
          by_contra hne
          rcases hdiff _ _ hne with hst | ⟨b, hb, hD⟩
          · exact hns m (Nat.lt_succ_self m) hst
          · obtain ⟨k, hkm, hkq⟩ := (mem_past O alg m b).mp hb
            refine hno b hD ⟨k, ?_, ?_⟩
            · rw [← hkq]
              unfold queryAt
              rw [ih' k hkm.le]
            · intro k' hk' hstop
              refine hns k' (by omega) ?_
              unfold queryAt at hstop ⊢
              rw [ih' k' (by omega)]
              exact hstop
        show (alg (run O alg m).2 :: (run O alg m).1,
            O (run O alg m).1 (alg (run O alg m).2) :: (run O alg m).2) =
          (alg (run O' alg m).2 :: (run O' alg m).1,
            O' (run O' alg m).1 (alg (run O' alg m).2) :: (run O' alg m).2)
        rw [hrep, hm]
  obtain ⟨m, hq, hns⟩ := h
  have hk := key m hns
  refine ⟨m, ?_, ?_⟩
  · rw [← hq]
    unfold queryAt
    rw [hk m le_rfl]
  · intro k hkm hstop
    refine hns k hkm ?_
    unfold queryAt at hstop ⊢
    rw [hk k hkm.le]
    exact hstop

/-- If a trigger query is issued before stopping against `O`, one is issued against `O'`. -/
theorem hit_transfer (O O' : List Q → Q → R) (alg : List R → Q) (isStop D : Q → Prop)
    (hdiff : ∀ past q, O past q ≠ O' past q → isStop q ∨ ∃ b ∈ past, D b)
    (h : ∃ b, D b ∧ Issued isStop O alg b) : ∃ b, D b ∧ Issued isStop O' alg b := by
  by_contra hno
  obtain ⟨b, hD, hb⟩ := h
  exact hno ⟨b, hD, issued_transfer O O' alg isStop D hdiff
    (fun b' hD' hb' => hno ⟨b', hD', hb'⟩) hb⟩

end Interaction

/-! ## Randomised discovery lower bound (`thm:discovery-lower-bound`) -/

section Discovery

open MeasureTheory

/-- Queries of the local oracle model: expand a node, measure a terminal, or stop and output
a terminal. -/
inductive Query (Node Term : Type*) : Type _
  | expand (v : Node)
  | measure (z : Term)
  | stop (z : Term)

/-- Stop queries. -/
def Query.isStop {Node Term : Type*} : Query Node Term → Prop
  | Query.stop _ => True
  | _ => False

/-- Terminals of the planted family: the private terminals of `a₁`, `a₂` and the `N = 2^D`
hidden leaves of the shared subtree `P_D`. -/
inductive PTerm (N : ℕ) : Type
  | zin
  | zout
  | leaf (j : Fin N)

variable {N : ℕ} {Node R : Type*}

/-- Means of the base instance `I₀`. -/
def mu0 : PTerm N → ℝ
  | PTerm.zin => 0.80
  | PTerm.zout => 0.10
  | PTerm.leaf _ => 0.70

/-- Means of the alternative `I_j`: leaf `j` is planted at `0.95`. -/
def muJ (j : Fin N) : PTerm N → ℝ
  | PTerm.zin => 0.80
  | PTerm.zout => 0.10
  | PTerm.leaf i => if i = j then 0.95 else 0.70

lemma muJ_ne (j : Fin N) (z : PTerm N) (h : muJ j z ≠ mu0 z) : z = PTerm.leaf j := by
  rcases z with _ | _ | i
  · exact absurd rfl h
  · exact absurd rfl h
  · by_cases hi : i = j
    · rw [hi]
    · exfalso
      apply h
      show (if i = j then (0.95 : ℝ) else 0.70) = 0.70
      simp only [hi, ↓reduceIte]

lemma mu0_opt {ε : ℝ} (hε : ε < 0.075) {z : PTerm N} (h : (0.80 : ℝ) - ε ≤ mu0 z) :
    z = PTerm.zin := by
  rcases z with _ | _ | i
  · rfl
  · exfalso
    have h' : (0.80 : ℝ) - ε ≤ 0.10 := h
    norm_num at h' hε
    linarith
  · exfalso
    have h' : (0.80 : ℝ) - ε ≤ 0.70 := h
    norm_num at h' hε
    linarith

lemma muJ_opt {ε : ℝ} (hε : ε < 0.075) {j : Fin N} {z : PTerm N}
    (h : (0.95 : ℝ) - ε ≤ muJ j z) : z = PTerm.leaf j := by
  rcases z with _ | _ | i
  · exfalso
    have h' : (0.95 : ℝ) - ε ≤ 0.80 := h
    norm_num at h' hε
    linarith
  · exfalso
    have h' : (0.95 : ℝ) - ε ≤ 0.10 := h
    norm_num at h' hε
    linarith
  · by_cases hi : i = j
    · rw [hi]
    · exfalso
      have h' : (0.95 : ℝ) - ε ≤ if i = j then (0.95 : ℝ) else 0.70 := h
      simp only [hi, ↓reduceIte] at h'
      norm_num at h' hε
      linarith

/-- **Theorem `thm:discovery-lower-bound`(b), zero regret.**  In every instance the maximum
over all terminals is attained in `S*(a₁) = {z_in} ∪ P_D` (at `z_in` in `I₀`, at leaf `j` in
`I_j`), so `r*(a₁) = 0`. -/
theorem planted_regret_zero (j : Fin N) :
    (∀ z : PTerm N, mu0 z ≤ mu0 (PTerm.zin : PTerm N)) ∧
    (∀ z : PTerm N, muJ j z ≤ muJ j (PTerm.leaf j)) := by
  have hself : muJ j (PTerm.leaf j) = 0.95 := by simp [muJ]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rcases z with _ | _ | i
    · exact le_rfl
    · show (0.10 : ℝ) ≤ 0.80
      norm_num
    · show (0.70 : ℝ) ≤ 0.80
      norm_num
  · rw [hself]
    rcases z with _ | _ | i
    · show (0.80 : ℝ) ≤ 0.95
      norm_num
    · show (0.10 : ℝ) ≤ 0.95
      norm_num
    · show (if i = j then (0.95 : ℝ) else 0.70) ≤ 0.95
      split_ifs <;> norm_num

/-- A hidden leaf may be measured only after its parent has been expanded. -/
def legal (parent : Fin N → Node) (past : List (Query Node (PTerm N))) : PTerm N → Prop
  | PTerm.leaf j => Query.expand (parent j) ∈ past
  | _ => True

/-- The oracle of an instance with means `μ`.  `base` is the instance-independent part
(replies to expansions: children and coarse envelopes; to stops; and to illegal
measurements); `meas past z m` is the noisy reply to a legal measurement of a terminal with
mean `m` (for instance `m + σ ξ_{|past|}(ω)` with Gaussian `ξ`). -/
def plantedOracle (parent : Fin N → Node)
    (base : List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : List (Query Node (PTerm N)) → PTerm N → ℝ → R) (μ : PTerm N → ℝ) :
    List (Query Node (PTerm N)) → Query Node (PTerm N) → R :=
  fun past q =>
    match q with
    | Query.measure z => if legal parent past z then meas past z (μ z) else base past q
    | _ => base past q

lemma planted_diff (parent : Fin N → Node)
    (base : List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : List (Query Node (PTerm N)) → PTerm N → ℝ → R) (j : Fin N)
    (past : List (Query Node (PTerm N))) (q : Query Node (PTerm N))
    (h : plantedOracle parent base meas (muJ j) past q ≠
      plantedOracle parent base meas mu0 past q) :
    ∃ b ∈ past, b = Query.expand (parent j) := by
  rcases q with v | z | z
  · exact absurd rfl h
  · by_cases hl : legal parent past z
    · have hz : z = PTerm.leaf j := muJ_ne j z (fun he => h (by
        simp only [plantedOracle, hl, ↓reduceIte, he]))
      subst hz
      exact ⟨_, hl, rfl⟩
    · exact absurd (by simp only [plantedOracle, hl, ↓reduceIte]) h
  · exact absurd rfl h

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event that query `q` is issued before stopping, on the instance with means `μ`. -/
def outEv (parent : Fin N → Node) (alg : Ω → List R → Query Node (PTerm N))
    (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R) (μ : PTerm N → ℝ)
    (q : Query Node (PTerm N)) : Set Ω :=
  {ω | Issued Query.isStop (plantedOracle parent (base ω) (meas ω) μ) (alg ω) q}

/-- **Theorem `thm:discovery-lower-bound`(a): exponential discovery lower bound.**
`ω ∈ Ω` carries the internal randomness of the algorithm and the oracle noise (coupled across
instances; any noise law, in particular `σ`-Gaussian).  `parent j` is the node whose
expansion exposes hidden leaf `j`.  If the algorithm is `(ε, δ)`-PAC for best-terminal
identification on `I₀, …, I_N` with `ε < 0.075` (failure probability at most `δ` on each
instance; the optimal values are `0.80` and `0.95`), then on `I₀`
`∑_j P(E_j) ≥ N (1 - δ) - δ`, where `E_j` is the event that the parent of leaf `j` is
expanded before termination; the left side is `E_{I₀}[N_disc]` (`discovery_expected`). -/
theorem discovery_lower_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (parent : Fin N → Node) (alg : Ω → List R → Query Node (PTerm N))
    (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R)
    {ε δ : ℝ} (hε : ε < 0.075) (hδ : 0 ≤ δ)
    (hpac0 : P {ω | ¬ ∃ z, ω ∈ outEv parent alg base meas mu0 (Query.stop z) ∧
      (0.80 : ℝ) - ε ≤ mu0 z} ≤ ENNReal.ofReal δ)
    (hpacJ : ∀ j, P {ω | ¬ ∃ z, ω ∈ outEv parent alg base meas (muJ j) (Query.stop z) ∧
      (0.95 : ℝ) - ε ≤ muJ j z} ≤ ENNReal.ofReal δ)
    (hmeas : ∀ j, MeasurableSet (outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j)))) :
    (N : ℝ) * (1 - δ) - δ ≤
      ∑ j : Fin N, (P (outEv parent alg base meas mu0 (Query.expand (parent j)))).toReal := by
  have e1 : (1 : ENNReal).toReal = 1 := by simp
  have h1 : ∀ j, 1 - δ ≤
      (P (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))).toReal := by
    intro j
    have hAc : (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))ᶜ ⊆
        {ω | ¬ ∃ z, ω ∈ outEv parent alg base meas (muJ j) (Query.stop z) ∧
          (0.95 : ℝ) - ε ≤ muJ j z} := by
      rintro ω hω ⟨z, hz, hopt⟩
      have hzj := muJ_opt hε hopt
      rw [hzj] at hz
      exact hω hz
    have hc : P (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))ᶜ ≤
        ENNReal.ofReal δ := (measure_mono hAc).trans (hpacJ j)
    have hu : (1 : ENNReal) ≤
        P (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j))) +
        P (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))ᶜ := by
      have := measure_union_le (μ := P)
        (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))
        (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))ᶜ
      rwa [Set.union_compl_self, measure_univ] at this
    have h2 := hu.trans (add_le_add_right hc _)
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ, e1] at h3
    linarith
  have h2 : ∀ j, (P (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)))).toReal ≤
      (P (outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j)))).toReal +
      (P (outEv parent alg base meas mu0 (Query.expand (parent j)))).toReal := by
    intro j
    have hsub : outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j)) ⊆
        outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j)) ∪
        outEv parent alg base meas mu0 (Query.expand (parent j)) := by
      intro ω hω
      by_cases hE : ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j))
      · exact Or.inr hE
      · left
        exact issued_transfer _ _ (alg ω) Query.isStop (fun b => b = Query.expand (parent j))
          (fun past q hne => Or.inr (planted_diff parent (base ω) (meas ω) j past q hne))
          (fun b hb => by
            subst hb
            exact hE) hω
    have h : P (outEv parent alg base meas (muJ j) (Query.stop (PTerm.leaf j))) ≤
        P (outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j))) +
        P (outEv parent alg base meas mu0 (Query.expand (parent j))) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3
  have h3 : ∑ j : Fin N,
      (P (outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j)))).toReal ≤ δ := by
    have hdisj : ((univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
        (fun j => outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      have := issued_unique Query.isStop _ (alg ω) hi hj trivial trivial
      apply hij
      injection this with h
      injection h
    have hU := measure_biUnion_finset (μ := P) hdisj (fun j _ => hmeas j)
    have hsub : (⋃ j ∈ (univ : Finset (Fin N)),
        outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j))) ⊆
        {ω | ¬ ∃ z, ω ∈ outEv parent alg base meas mu0 (Query.stop z) ∧
          (0.80 : ℝ) - ε ≤ mu0 z} := by
      intro ω hω
      simp only [Set.mem_iUnion] at hω
      obtain ⟨j, -, hj⟩ := hω
      rintro ⟨z, hz, hopt⟩
      have hzin := mu0_opt hε hopt
      rw [hzin] at hz
      have := issued_unique Query.isStop _ (alg ω) hj hz trivial trivial
      injection this with h
      cases h
    have h4 : ∑ j : Fin N, P (outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j))) ≤
        ENNReal.ofReal δ := by
      rw [← hU]
      exact (measure_mono hsub).trans hpac0
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
    rwa [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), ENNReal.toReal_ofReal hδ] at h5
  have s1 := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin N))) => h1 j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
  have s2 := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin N))) => h2 j)
  rw [sum_add_distrib] at s2
  linarith

/-- **Theorem `thm:discovery-lower-bound`(a), expected discoveries and expansions.**  When
each node exposes at most two hidden leaves (binary tree: `binary_fibre`), the number of
discovered leaves `N_disc` and the number `N_exp` of distinct leaf-parents expanded before
termination satisfy `E_{I₀}[N_disc] ≥ (1 - δ) N - δ` and `2 E_{I₀}[N_exp] ≥ (1 - δ) N - δ`
(here `N = 2^D`). -/
theorem discovery_expected (P : Measure Ω) [IsProbabilityMeasure P]
    (parent : Fin N → Node) (alg : Ω → List R → Query Node (PTerm N))
    (base : Ω → List (Query Node (PTerm N)) → Query Node (PTerm N) → R)
    (meas : Ω → List (Query Node (PTerm N)) → PTerm N → ℝ → R)
    {ε δ : ℝ} (hε : ε < 0.075) (hδ : 0 ≤ δ)
    (hpac0 : P {ω | ¬ ∃ z, ω ∈ outEv parent alg base meas mu0 (Query.stop z) ∧
      (0.80 : ℝ) - ε ≤ mu0 z} ≤ ENNReal.ofReal δ)
    (hpacJ : ∀ j, P {ω | ¬ ∃ z, ω ∈ outEv parent alg base meas (muJ j) (Query.stop z) ∧
      (0.95 : ℝ) - ε ≤ muJ j z} ≤ ENNReal.ofReal δ)
    (hmeas : ∀ j, MeasurableSet (outEv parent alg base meas mu0 (Query.stop (PTerm.leaf j))))
    (hmeasE : ∀ j,
      MeasurableSet (outEv parent alg base meas mu0 (Query.expand (parent j))))
    (hfib : ∀ v, (univ.filter (fun j : Fin N => parent j = v)).card ≤ 2) :
    ENNReal.ofReal ((N : ℝ) * (1 - δ) - δ) ≤
      ∫⁻ ω, ((univ.filter (fun j : Fin N =>
        ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j)))).card : ENNReal) ∂P ∧
    ENNReal.ofReal ((N : ℝ) * (1 - δ) - δ) ≤
      2 * ∫⁻ ω, (((univ.filter (fun j : Fin N =>
        ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j)))).image parent).card :
          ENNReal) ∂P := by
  have hmain := discovery_lower_bound P parent alg base meas hε hδ hpac0 hpacJ hmeas
  have hcard : ∀ ω, ((univ.filter (fun j : Fin N =>
      ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j)))).card : ENNReal) =
      ∑ j : Fin N, (outEv parent alg base meas mu0 (Query.expand (parent j))).indicator 1 ω := by
    intro ω
    rw [Finset.card_filter]
    push_cast
    exact sum_congr rfl (fun j _ => by rw [Set.indicator_apply, Pi.one_apply])
  have hint : ∫⁻ ω, ((univ.filter (fun j : Fin N =>
      ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j)))).card : ENNReal) ∂P =
      ∑ j : Fin N, P (outEv parent alg base meas mu0 (Query.expand (parent j))) := by
    simp_rw [hcard]
    rw [lintegral_finsetSum _ (fun j _ => measurable_one.indicator (hmeasE j))]
    exact sum_congr rfl (fun j _ => lintegral_indicator_one (hmeasE j))
  have hfirst : ENNReal.ofReal ((N : ℝ) * (1 - δ) - δ) ≤
      ∫⁻ ω, ((univ.filter (fun j : Fin N =>
        ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j)))).card : ENNReal) ∂P := by
    rw [hint]
    have hne : ∑ j : Fin N, P (outEv parent alg base meas mu0 (Query.expand (parent j))) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun j _ => measure_ne_top _ _)
    rw [← ENNReal.ofReal_toReal hne, ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hmain
  refine ⟨hfirst, hfirst.trans ?_⟩
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono (fun ω => ?_)
  have hc := Finset.card_le_mul_card_image (f := parent) (univ.filter (fun j : Fin N =>
      ω ∈ outEv parent alg base meas mu0 (Query.expand (parent j)))) 2 (fun v _ =>
    (Finset.card_le_card (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.2)).trans (hfib v))
  exact_mod_cast hc

/-- In the binary tree, the node `⌊j/2⌋` exposes at most two leaves. -/
lemma binary_fibre (N v : ℕ) : (univ.filter (fun j : Fin N => j.val / 2 = v)).card ≤ 2 := by
  have h : (univ.filter (fun j : Fin N => j.val / 2 = v)).card ≤
      ({2 * v, 2 * v + 1} : Finset ℕ).card := by
    refine Finset.card_le_card_of_injOn (fun j => j.val) ?_ ?_
    · intro j hj
      have hj' : j.val / 2 = v := by simpa using hj
      have : j.val = 2 * v ∨ j.val = 2 * v + 1 := by omega
      simpa using this
    · intro i _ j _ h
      exact Fin.ext h
  exact h.trans Finset.card_le_two

end Discovery

/-! ### Constant-discovery root certification (`thm:discovery-lower-bound`(b)) -/

section PlantedCert

variable {V : Type*} [Fintype V]

/-- The prefix-DAG after expanding only the two root actions. -/
def plantedPrefix (G : Implicit V Bool) (zin zout p : V)
    (h1 : ∀ u, G.edge (G.act true) u ↔ u = zin ∨ u = p)
    (h2 : ∀ u, G.edge (G.act false) u ↔ u = zout ∨ u = p)
    (hat : G.act true ∉ G.term) (haf : G.act false ∉ G.term) : Prefix G where
  Vt := {v | v = G.act true ∨ v = G.act false ∨ v = zin ∨ v = zout ∨ v = p}
  X := {v | v = G.act true ∨ v = G.act false}
  X_sub := by
    rintro v (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  X_nonterm := by
    rintro v (h | h)
    · rw [h]
      exact hat
    · rw [h]
      exact haf
  act_mem := by
    intro a
    cases a
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  expose := by
    rintro v (h | h) u hu
    · rw [h] at hu
      rcases (h1 u).mp hu with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · rw [h] at hu
      rcases (h2 u).mp hu with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

/-- **Theorem `thm:discovery-lower-bound`(b), cancellation of the shared subtree.**  After
the two root expansions, the shared node `p` (root of `P_D`) lies in `F_t(a₁) ∩ F_t(a₂)`, so
the only outside sink of `a₁` is `z_out`, and `z_in` is a materialised inside terminal.  No
node inside `P_D` is expanded. -/
theorem planted_outside (G : Implicit V Bool) (zin zout p : V)
    (h1 : ∀ u, G.edge (G.act true) u ↔ u = zin ∨ u = p)
    (h2 : ∀ u, G.edge (G.act false) u ↔ u = zout ∨ u = p)
    (hat : G.act true ∉ G.term) (haf : G.act false ∉ G.term) (hzin : zin ∈ G.term) :
    (plantedPrefix G zin zout p h1 h2 hat haf).O true ⊆ {zout} ∧
    zin ∈ (plantedPrefix G zin zout p h1 h2 hat haf).Ta true := by
  have hrz : (plantedPrefix G zin zout p h1 h2 hat haf).reach true zin :=
    Relation.ReflTransGen.single ⟨Or.inl rfl, (h1 zin).mpr (Or.inl rfl)⟩
  have hrp : (plantedPrefix G zin zout p h1 h2 hat haf).reach true p :=
    Relation.ReflTransGen.single ⟨Or.inl rfl, (h1 p).mpr (Or.inr rfl)⟩
  constructor
  · intro v hv
    simp only [Prefix.O, mem_filter, mem_univ, true_and] at hv
    obtain ⟨⟨hVt, hX⟩, hnr⟩ := hv
    rw [mem_singleton]
    rcases hVt with h | h | h | h | h
    · exact absurd (Or.inl h) hX
    · exact absurd (Or.inr h) hX
    · rw [h] at hnr
      exact absurd hrz hnr
    · exact h
    · rw [h] at hnr
      exact absurd hrp hnr
  · simp only [Prefix.Ta, mem_filter, mem_univ, true_and]
    refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩, hzin, hrz⟩
    rintro (h | h)
    · exact hat (h ▸ hzin)
    · exact haf (h ▸ hzin)

/-- **Root certification from one outside terminal.**  If the only outside sink of `a` is a
childless terminal `zout` and `zin` is a materialised inside terminal, then valid bounds
`μ(zout) ≤ ub`, `lb ≤ μ(zin)` with `ub - lb ≤ ε` certify `r*(a) ≤ ε`. -/
theorem two_point_certificate {A : Type*} {G : Implicit V A} (P : Prefix G)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z) (a : A) (zin zout : V)
    (hO : P.O a ⊆ {zout}) (hin : zin ∈ P.Ta a) (hleaf : ∀ u, ¬ G.edge zout u)
    (μ : V → ℝ) {ub lb ε : ℝ} (hε : 0 ≤ ε) (hub : μ zout ≤ ub) (hlb : lb ≤ μ zin)
    (hcert : ub - lb ≤ ε) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty) :
    trueRegret G μ a hZ hS ≤ ε := by
  unfold trueRegret
  rw [sub_le_iff_le_add]
  refine sup'_le _ _ (fun z hz => ?_)
  have hzt : z ∈ G.term := by simpa [Implicit.Zall] using hz
  have hzin := le_sup' (s := G.Sstar a) μ (P.Ta_subset_Sstar a hin)
  rcases P.inside_or_outside hroot a hzt with h | ⟨v, hv, hzv⟩
  · linarith [le_sup' (s := G.Sstar a) μ h]
  · have hvz : v = zout := by simpa using hO hv
    rw [hvz] at hzv
    have hr : G.Reach zout z := by
      have : z ∈ G.term ∧ G.Reach zout z := by simpa [Implicit.Zof] using hzv
      exact this.2
    have hzz : z = zout := by
      rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
      · exact h.symm
      · exact absurd hc (hleaf c)
    rw [hzz]
    linarith

open MeasureTheory ProbabilityTheory in
/-- **Theorem `thm:discovery-lower-bound`(b), observation cost.**  With `n ≥ 1` independent
`N(μ, v)` observations of each private terminal and radius `r` such that
`μ(z_out) + 4r ≤ μ(z_in) + ε` (e.g. `r = 7/40` for the gap `0.70`), the direct comparison
`ub = Ȳ_out + r`, `lb = Ȳ_in - r` is valid and certifies (`ub - lb ≤ ε`) with probability at
least `1 - 4 exp(-n r² / (2v))`; by `planted_sample_size`, `n ≥ 2 v log(4/δ) / r²`
observations per terminal suffice for confidence `1 - δ`, i.e. `O(1 + σ² log(1/δ))`
observations and two expansions. -/
theorem planted_two_arm {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Yin Yout : ℕ → Ω → ℝ} {μin μout : ℝ} {v : NNReal} (hv : v ≠ 0)
    (hindI : iIndepFun Yin P) (hYin : ∀ i, HasLaw (Yin i) (gaussianReal μin v) P)
    (hindO : iIndepFun Yout P) (hYout : ∀ i, HasLaw (Yout i) (gaussianReal μout v) P)
    {n : ℕ} (hn : 1 ≤ n) {r ε δ : ℝ} (hr : 0 ≤ r) (hgap : μout + 4 * r ≤ μin + ε)
    (hδ : 4 * Real.exp (-(n * r ^ 2 / (2 * v))) ≤ δ) :
    P.real {ω | ¬ (μout ≤ (∑ i ∈ range n, Yout i ω) / n + r ∧
        (∑ i ∈ range n, Yin i ω) / n - r ≤ μin ∧
        ((∑ i ∈ range n, Yout i ω) / n + r) - ((∑ i ∈ range n, Yin i ω) / n - r) ≤ ε)} ≤ δ := by
  have hI := gaussian_mean_tail hv hindI hYin hn hr
  have hO := gaussian_mean_tail hv hindO hYout hn hr
  have hsub : {ω | ¬ (μout ≤ (∑ i ∈ range n, Yout i ω) / n + r ∧
        (∑ i ∈ range n, Yin i ω) / n - r ≤ μin ∧
        ((∑ i ∈ range n, Yout i ω) / n + r) - ((∑ i ∈ range n, Yin i ω) / n - r) ≤ ε)} ⊆
      {ω | r ≤ |(∑ i ∈ range n, Yin i ω) / n - μin|} ∪
      {ω | r ≤ |(∑ i ∈ range n, Yout i ω) / n - μout|} := by
    intro ω hω
    by_contra hcon
    have h1 : |(∑ i ∈ range n, Yin i ω) / n - μin| < r := by
      by_contra h
      exact hcon (Or.inl (not_lt.mp h))
    have h2 : |(∑ i ∈ range n, Yout i ω) / n - μout| < r := by
      by_contra h
      exact hcon (Or.inr (not_lt.mp h))
    rw [abs_lt] at h1 h2
    exact hω ⟨by linarith, by linarith, by linarith⟩
  calc P.real _ ≤ P.real ({ω | r ≤ |(∑ i ∈ range n, Yin i ω) / n - μin|} ∪
        {ω | r ≤ |(∑ i ∈ range n, Yout i ω) / n - μout|}) := measureReal_mono hsub
    _ ≤ P.real {ω | r ≤ |(∑ i ∈ range n, Yin i ω) / n - μin|} +
        P.real {ω | r ≤ |(∑ i ∈ range n, Yout i ω) / n - μout|} := measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- Sample size for `planted_two_arm`. -/
lemma planted_sample_size {v r δ n : ℝ} (hv : 0 < v) (hr : 0 < r) (hδ : 0 < δ)
    (hn : 2 * v * Real.log (4 / δ) / r ^ 2 ≤ n) :
    4 * Real.exp (-(n * r ^ 2 / (2 * v))) ≤ δ := by
  have h1 : Real.log (4 / δ) ≤ n * r ^ 2 / (2 * v) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  have h2 : Real.exp (-(n * r ^ 2 / (2 * v))) ≤ Real.exp (-Real.log (4 / δ)) :=
    Real.exp_le_exp.mpr (neg_le_neg h1)
  have h3 : Real.exp (-Real.log (4 / δ)) = δ / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [h3] at h2
  linarith

end PlantedCert

/-! ## Hybrid discovery lower bounds (`thm:joint-lower-bound`) -/

section JointLB

open MeasureTheory

variable {Q R Ω : Type*} [MeasurableSpace Ω]

lemma Issued.weaken {isStop isStop' : Q → Prop} (hw : ∀ q, isStop q → isStop' q)
    {O : List Q → Q → R} {alg : List R → Q} {q : Q} (h : Issued isStop' O alg q) :
    Issued isStop O alg q := by
  obtain ⟨m, hm, hns⟩ := h
  exact ⟨m, hm, fun k hk hs => hns k hk (hw _ hs)⟩

/-- **Theorem `thm:joint-lower-bound`(a), pure structural alternatives (`K_{ω'} = 0`).**
`O` is the true environment and `O'` an alternative whose replies (structural replies and,
under the coupling of the noise, measurement replies) can differ only after a query of the
structural boundary `D = B_{ω'}` has been selected.  If the randomised policy outputs `a*`
with probability at least `1 - δ` on `ω` and at most `δ` on `ω'`, then it selects a boundary
query before stopping with probability `h_{ω'} ≥ 1 - 2δ`. -/
theorem structural_boundary_hit (P : Measure Ω) [IsProbabilityMeasure P] (isStop D : Q → Prop)
    (O O' : Ω → List Q → Q → R) (alg : Ω → List R → Q) (astar : Q)
    (hdiff : ∀ ω past q, O ω past q ≠ O' ω past q → isStop q ∨ ∃ b ∈ past, D b)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcorr : P {ω | ¬ Issued isStop (O ω) (alg ω) astar} ≤ ENNReal.ofReal δ)
    (hcorr' : P {ω | Issued isStop (O' ω) (alg ω) astar} ≤ ENNReal.ofReal δ) :
    1 - 2 * δ ≤ (P {ω | ∃ b, D b ∧ Issued isStop (O ω) (alg ω) b}).toReal := by
  have hsub : (Set.univ : Set Ω) ⊆ {ω | ¬ Issued isStop (O ω) (alg ω) astar} ∪
      ({ω | Issued isStop (O' ω) (alg ω) astar} ∪
        {ω | ∃ b, D b ∧ Issued isStop (O ω) (alg ω) b}) := by
    intro ω _
    by_cases h1 : Issued isStop (O ω) (alg ω) astar
    · right
      by_cases h2 : ∃ b, D b ∧ Issued isStop (O ω) (alg ω) b
      · exact Or.inr h2
      · left
        refine issued_transfer (O ω) (O' ω) (alg ω) isStop D (hdiff ω) (fun b hD hb => h2 ?_) h1
        exact hit_transfer (O' ω) (O ω) (alg ω) isStop D
          (fun past q hne => hdiff ω past q (Ne.symm hne)) ⟨b, hD, hb⟩
    · exact Or.inl h1
  have h : (1 : ENNReal) ≤ ENNReal.ofReal δ + (ENNReal.ofReal δ +
      P {ω | ∃ b, D b ∧ Issued isStop (O ω) (alg ω) b}) := by
    have h0 : P (Set.univ : Set Ω) ≤ P {ω | ¬ Issued isStop (O ω) (alg ω) astar} +
        (P {ω | Issued isStop (O' ω) (alg ω) astar} +
          P {ω | ∃ b, D b ∧ Issued isStop (O ω) (alg ω) b}) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_union_le _ _)))
    rw [measure_univ] at h0
    exact h0.trans (add_le_add hcorr (add_le_add hcorr' le_rfl))
  have e1 : (1 : ENNReal).toReal = 1 := by simp
  have hne : ENNReal.ofReal δ + P {ω | ∃ b, D b ∧ Issued isStop (O ω) (alg ω) b} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hδ, e1] at h3
  linarith

/-- **Theorem `thm:joint-lower-bound`(b): discovery-first policies on the address-box
family.**  `O j` is the all-zero instance with address `j`; `O' i` is the instance with
address `i` and box `i` flipped.  The address only affects measurement replies (`haddr`);
flipping box `i` only affects replies after box `i` has been expanded (`hflip`, so
`K_{ω_i} = 0` with boundary `{i}`).  A discovery-first policy issues every expansion before
any measurement (`hfirst`).  If it is `δ`-correct (it outputs the all-zero answer `ans0` with
probability `≥ 1 - δ` on `O i` and `≤ δ` on `O' i`), then on every all-zero instance the
expected number of expanded boxes is at least `M (1 - 2δ)`. -/
theorem address_box_discovery_first {ι : Type*} [Fintype ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (isStop isMeas : Q → Prop) (expand : ι → Q)
    (O O' : ι → Ω → List Q → Q → R) (alg : Ω → List R → Q) (ans0 : Q)
    (haddr : ∀ i j ω past q, ¬ isMeas q → O i ω past q = O j ω past q)
    (hflip : ∀ i ω past q, O i ω past q ≠ O' i ω past q → ∃ b ∈ past, b = expand i)
    (hfirst : ∀ j ω i, Issued isStop (O j ω) (alg ω) (expand i) →
      Issued (fun q => isStop q ∨ isMeas q) (O j ω) (alg ω) (expand i))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcorr : ∀ i, P {ω | ¬ Issued isStop (O i ω) (alg ω) ans0} ≤ ENNReal.ofReal δ)
    (hcorr' : ∀ i, P {ω | Issued isStop (O' i ω) (alg ω) ans0} ≤ ENNReal.ofReal δ) (j : ι) :
    (Fintype.card ι : ℝ) * (1 - 2 * δ) ≤
      ∑ i, (P {ω | Issued isStop (O j ω) (alg ω) (expand i)}).toReal := by
  have hi : ∀ i, 1 - 2 * δ ≤ (P {ω | Issued isStop (O j ω) (alg ω) (expand i)}).toReal := by
    intro i
    have h := structural_boundary_hit P isStop (fun b => b = expand i) (O i) (O' i) alg ans0
      (fun ω past q hne => Or.inr (hflip i ω past q hne)) hδ (hcorr i) (hcorr' i)
    refine h.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    rintro ω ⟨b, rfl, hb⟩
    have h1 := hfirst i ω i hb
    have h2 := issued_transfer (O i ω) (O j ω) (alg ω) (fun q => isStop q ∨ isMeas q)
      (fun _ => False)
      (fun past q hne => Or.inl (by
        by_contra hq
        exact hne (haddr i j ω past q (fun hm => hq (Or.inr hm)))))
      (fun _ hb _ => hb) h1
    exact Issued.weaken (fun q hq => Or.inl hq) h2
  have s := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hi i)
  rw [sum_const, card_univ, nsmul_eq_mul] at s
  exact s

end JointLB

section Censored

variable {Sd : Type*} [MeasurableSpace Sd] {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The binary-KL barrier `L_δ(h) = kl(1 - δ - h, δ)` for `h < 1 - 2δ`, and `0` otherwise. -/
def Ldelta (δ h : ℝ) : ℝ := if h < 1 - 2 * δ then bkl (1 - δ - h) δ else 0

lemma Ldelta_nonneg {δ h : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (h0 : 0 ≤ h) : 0 ≤ Ldelta δ h := by
  unfold Ldelta
  split_ifs with c
  · exact bkl_nonneg (by linarith) (by linarith) hδ0 (by linarith)
  · exact le_rfl

/-- `L_δ` is nonincreasing. -/
lemma Ldelta_antitone {δ h h' : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (h0 : 0 ≤ h) (hh : h ≤ h') :
    Ldelta δ h' ≤ Ldelta δ h := by
  by_cases c' : h' < 1 - 2 * δ
  · have c : h < 1 - 2 * δ := lt_of_le_of_lt hh c'
    simp only [Ldelta, c, c', ↓reduceIte]
    exact bkl_mono_left hδ0 (by linarith) (by linarith) (by linarith) (by linarith)
  · have e : Ldelta δ h' = 0 := by simp only [Ldelta, c', ↓reduceIte]
    rw [e]
    exact Ldelta_nonneg hδ0 hδ h0

/-- **Pinsker form of `eq:censored-hybrid-kl`**: `K ≥ L_δ(h)` implies
`h + √(K/2) ≥ 1 - 2δ`. -/
theorem censored_pinsker {δ h K : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (h0 : 0 ≤ h)
    (hK : Ldelta δ h ≤ K) : 1 - 2 * δ ≤ h + Real.sqrt (K / 2) := by
  by_cases c : h < 1 - 2 * δ
  · have e : Ldelta δ h = bkl (1 - δ - h) δ := by simp only [Ldelta, c, ↓reduceIte]
    have hp := pinsker (p := 1 - δ - h) (q := δ) (by linarith) (by linarith) hδ0 (by linarith)
    have e2 : (1 - 2 * δ - h) ^ 2 = (1 - δ - h - δ) ^ 2 := by ring
    have h1 : 1 - 2 * δ - h ≤ Real.sqrt (K / 2) :=
      (Real.le_sqrt' (by linarith)).mpr (by rw [e2]; linarith)
    linarith
  · linarith [Real.sqrt_nonneg (K / 2)]

open _root_.JointRootCert.Rand in
/-- **Theorem `thm:joint-lower-bound`(a), censored hybrid KL inequality (Bernoulli
observation laws).**  `R` is the censored policy as a randomised measurement sampler: it
plays the policy against the structural replies common to `ω` and `ω'` and stops when the
policy stops or selects a query of the boundary `B_{ω'}`.  `E` is the transcript event "stops
without hitting the boundary and outputs `a*`"; `hp` and `hq` are its probabilities under `ω`
(at least `1 - δ - h`, by `δ`-correctness and `h = P_ω(H_B)`) and under `ω'` (at most `δ`).
Then the pre-boundary measurement information `K = ∑_x E_ω[N_x^pre] kl(μ_x, λ_x)` satisfies
`K ≥ L_δ(h)` and `h + √(K/2) ≥ 1 - 2δ`. -/
theorem censored_hybrid_kl (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (R : RSampler Z Sd) {μ lam : Z → ℝ} (hμ : ∀ z, 0 < μ z ∧ μ z < 1)
    (hlam : ∀ z, 0 < lam z ∧ lam z < 1) {B : ℝ} (hB : ∀ n, rexpTime ν R μ n ≤ B)
    {E : Sd → Set (List Bool)} (hE : SeedEvent E) {δ h : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (h0 : 0 ≤ h) (hp : 1 - δ - h ≤ rprobInf ν R μ E) (hq : rprobInf ν R lam E ≤ δ) :
    Ldelta δ h ≤ ∑ z, rexpCountInf ν R μ z * bkl (μ z) (lam z) ∧
    1 - 2 * δ ≤ h + Real.sqrt ((∑ z, rexpCountInf ν R μ z * bkl (μ z) (lam z)) / 2) := by
  have hK0 : 0 ≤ ∑ z, rexpCountInf ν R μ z * bkl (μ z) (lam z) :=
    sum_nonneg (fun z _ => mul_nonneg (rexpCountInf_nonneg ν R hμ hB z)
      (bkl_nonneg (hμ z).1.le (hμ z).2.le (hlam z).1 (hlam z).2))
  have main : Ldelta δ h ≤ ∑ z, rexpCountInf ν R μ z * bkl (μ z) (lam z) := by
    by_cases c : h < 1 - 2 * δ
    · have e : Ldelta δ h = bkl (1 - δ - h) δ := by simp only [Ldelta, c, ↓reduceIte]
      have hp0 : 0 < rprobInf ν R μ E := by linarith
      have hp1 := rprobInf_le_one ν R hμ hE
      have hq0 := rprobInf_pos_of_pos ν R hμ hlam hE hp0
      have t := rstopped_transport ν R hμ hlam hB hE
      have m1 := bkl_mono_left hδ0 (by linarith : δ ≤ 1 - δ - h) (by linarith) hp hp1
      have m2 := bkl_mono_right hp0.le hp1 hδ0 (by linarith : δ < 1) hq0 (by linarith)
        (mul_nonneg (by linarith) (by linarith))
      rw [e]
      linarith
    · have e : Ldelta δ h = 0 := by simp only [Ldelta, c, ↓reduceIte]
      rw [e]
      exact hK0
  exact ⟨main, censored_pinsker hδ0 hδ h0 main⟩

/-- **Theorem `thm:joint-lower-bound`(a), occupancy program.**  Let `e_v ∈ [0,1]` and
`n_x ≥ 0` be the expansion probabilities and expected measurement counts of a policy, and
suppose that for every alternative `a` the censored inequality `K_a ≥ L_δ(h_a)` holds with
`h_a ≤ ∑_{v ∈ B_a} e_v` (union bound) and `K_a ≤ ∑_x n_x KL_a(x)` (`N^pre ≤ N`), and that `e`
satisfies the cut constraints.  Then `(e, n)` is feasible for the convex occupancy program
`eq:joint-lower-bound`, whose value therefore bounds the expected total cost from below. -/
theorem occupancy_lp_bound {Vx X Alt : Type*} [Fintype Vx] [Fintype X] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) (cexp : Vx → ℝ) (cmeas : X → ℝ) (hce : ∀ v, 0 ≤ cexp v)
    (hcm : ∀ x, 0 ≤ cmeas x) (kl : Alt → X → ℝ) (Bd : Alt → Finset Vx)
    (cuts : Set (Vx × Finset Vx)) (e : Vx → ℝ) (n : X → ℝ)
    (he : ∀ v, 0 ≤ e v ∧ e v ≤ 1) (hn : ∀ x, 0 ≤ n x)
    (hcut : ∀ c ∈ cuts, e c.1 ≤ ∑ u ∈ c.2, e u)
    (h K : Alt → ℝ) (h0 : ∀ a, 0 ≤ h a) (hKL : ∀ a, Ldelta δ (h a) ≤ K a)
    (hunion : ∀ a, h a ≤ ∑ v ∈ Bd a, e v) (hpre : ∀ a, K a ≤ ∑ x, n x * kl a x) :
    sInf ((fun en : (Vx → ℝ) × (X → ℝ) =>
        ∑ v, cexp v * en.1 v + ∑ x, cmeas x * en.2 x) ''
      {en | (∀ v, 0 ≤ en.1 v ∧ en.1 v ≤ 1) ∧ (∀ x, 0 ≤ en.2 x) ∧
        (∀ c ∈ cuts, en.1 c.1 ≤ ∑ u ∈ c.2, en.1 u) ∧
        ∀ a, Ldelta δ (∑ v ∈ Bd a, en.1 v) ≤ ∑ x, en.2 x * kl a x}) ≤
      ∑ v, cexp v * e v + ∑ x, cmeas x * n x := by
  refine csInf_le ⟨0, ?_⟩ ⟨(e, n), ⟨he, hn, hcut, fun a => ?_⟩, rfl⟩
  · rintro _ ⟨en, hen, rfl⟩
    exact add_nonneg (sum_nonneg fun v _ => mul_nonneg (hce v) (hen.1 v).1)
      (sum_nonneg fun x _ => mul_nonneg (hcm x) (hen.2.1 x))
  · exact (Ldelta_antitone hδ0 hδ (h0 a) (hunion a)).trans ((hKL a).trans (hpre a))

end Censored

/-! ## Hybrid structural--statistical certifier (`prop:hybrid-growing-safety`) -/

section Hybrid

open Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Residual detector, one innovation.**  On the event `‖θ̂_{s-1} - θ*‖_{V_{s-1}} ≤ β_{s-1}`
with `|δ*(x_s)| ≤ ξ̄_work`, the thresholded predictive innovation is dominated by the noise:
`(|y_s - φᵀθ̂| - β‖φ‖_{V⁻¹} - ξ̄_work)_+² ≤ η_s²`.  Hence `S_t ≤ ∑_{s ≤ t} η_s² / σ²`, a
`χ²_t` variable for Gaussian noise. -/
theorem innovation_le {Vm : Matrix n n ℝ} {lam : ℝ} (hV : Coercive Vm lam) (hlam : 0 < lam)
    {β : ℝ} (θs θh φx : n → ℝ) (hcov : Real.sqrt ((θh - θs) ⬝ᵥ Vm *ᵥ (θh - θs)) ≤ β)
    {δz η ξ : ℝ} (hδz : |δz| ≤ ξ) :
    (max (|φx ⬝ᵥ θs + δz + η - φx ⬝ᵥ θh| - β * Real.sqrt (qinv Vm φx) - ξ) 0) ^ 2 ≤ η ^ 2 := by
  have h1 := width_le hV hlam hcov φx
  have e : φx ⬝ᵥ θs + δz + η - φx ⬝ᵥ θh = -(φx ⬝ᵥ (θh - θs)) + δz + η := by
    rw [dotProduct_sub]
    ring
  have h2 : |φx ⬝ᵥ θs + δz + η - φx ⬝ᵥ θh| ≤ |φx ⬝ᵥ (θh - θs)| + |δz| + |η| := by
    rw [e]
    have a1 := abs_add_le (-(φx ⬝ᵥ (θh - θs)) + δz) η
    have a2 := abs_add_le (-(φx ⬝ᵥ (θh - θs))) δz
    rw [abs_neg] at a2
    linarith
  have h3 : max (|φx ⬝ᵥ θs + δz + η - φx ⬝ᵥ θh| - β * Real.sqrt (qinv Vm φx) - ξ) 0 ≤ |η| :=
    max_le (by linarith) (abs_nonneg η)
  calc (max (|φx ⬝ᵥ θs + δz + η - φx ⬝ᵥ θh| - β * Real.sqrt (qinv Vm φx) - ξ) 0) ^ 2
      ≤ |η| ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h3 2
    _ = η ^ 2 := sq_abs η

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition `prop:hybrid-growing-safety`(a), error-budget split.**  `Elin`, `Eeb`,
`Echi` are the failure events of the bounded-residual ellipsoid, of the per-terminal
anytime intervals and of the `χ²` noise envelope, with probabilities at most `δ/2`, `δ/4`,
`δ/4`.  If off `Elin` the linear bound `R̂^grow` dominates `r*(a)` (`growCert_sound`), off
`Elin ∪ Eeb` the interval bound `R^{EB+lin}` does (`interval_sound`), and off all three the
detector is silent (`innovation_le`), then with probability at least `1 - δ`, for all `t`,
the hybrid bound `min(R̂^grow, R^{EB+lin})` dominates `r*(a)` and no alarm is raised. -/
theorem hybrid_valid (P : Measure Ω) {δ : ℝ} (hδ : 0 ≤ δ) (Elin Eeb Echi : Set Ω)
    (hlin : P Elin ≤ ENNReal.ofReal (δ / 2)) (heb : P Eeb ≤ ENNReal.ofReal (δ / 4))
    (hchi : P Echi ≤ ENNReal.ofReal (δ / 4)) (rstar : ℝ) (Rgrow Reblin : ℕ → Ω → ℝ)
    (alarm : ℕ → Ω → Prop) (hgrow : ∀ ω, ω ∉ Elin → ∀ t, rstar ≤ Rgrow t ω)
    (heblin : ∀ ω, ω ∉ Elin → ω ∉ Eeb → ∀ t, rstar ≤ Reblin t ω)
    (halarm : ∀ ω, ω ∉ Elin → ω ∉ Eeb → ω ∉ Echi → ∀ t, ¬ alarm t ω) :
    P {ω | ∃ t, min (Rgrow t ω) (Reblin t ω) < rstar ∨ alarm t ω} ≤ ENNReal.ofReal δ := by
  have hsub : {ω | ∃ t, min (Rgrow t ω) (Reblin t ω) < rstar ∨ alarm t ω} ⊆
      Elin ∪ (Eeb ∪ Echi) := by
    rintro ω ⟨t, ht⟩
    by_contra hcon
    have h1 : ω ∉ Elin := fun h => hcon (Or.inl h)
    have h2 : ω ∉ Eeb := fun h => hcon (Or.inr (Or.inl h))
    have h3 : ω ∉ Echi := fun h => hcon (Or.inr (Or.inr h))
    rcases ht with ht | ht
    · exact absurd ht (not_lt.mpr (le_min (hgrow ω h1 t) (heblin ω h1 h2 t)))
    · exact halarm ω h1 h2 h3 t ht
  have h : P {ω | ∃ t, min (Rgrow t ω) (Reblin t ω) < rstar ∨ alarm t ω} ≤
      ENNReal.ofReal (δ / 2) + (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add hlin ((measure_union_le _ _).trans (add_le_add heb hchi))))
  refine h.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable {V A : Type*} [Fintype V]

/-- **Proposition `prop:hybrid-growing-safety`(b): the fallback bound needs no linear
model.**  `l t ω z ≤ μ*(z) ≤ u t ω z` are the per-terminal anytime intervals, failing with
probability at most `δ₄` (`= δ/4`), and `U_max ≥ max_z μ*(z)`.  With frontier upper bounds
switched to `U_max`, with probability at least `1 - δ₄`, for all `t`, every prefix-DAG and
every root action, the bound
`[max_{v outside} (u_t(v) or U_max) - max_{y ∈ T_t(a)} l_t(y)]_+` dominates `r*(a)`.  No
feature model enters. -/
theorem hybrid_fallback_valid (P : Measure Ω) (G : Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z) (hleaf : ∀ z ∈ G.term, ∀ u, ¬ G.edge z u)
    (μ : V → ℝ) (Umax : ℝ) (hU : ∀ z ∈ G.term, μ z ≤ Umax) (l u : ℕ → Ω → V → ℝ)
    {δ4 : ENNReal}
    (hEB : P {ω | ∃ t z, z ∈ G.term ∧ ¬ (l t ω z ≤ μ z ∧ μ z ≤ u t ω z)} ≤ δ4) :
    P {ω | ∃ (t : ℕ) (Pf : Prefix G) (a : A) (Rb : ℝ) (hZ : G.Zall.Nonempty)
        (hS : (G.Sstar a).Nonempty) (hT : (Pf.Ta a).Nonempty), 0 ≤ Rb ∧
        (∀ v ∈ Pf.O a, (if v ∈ G.term then u t ω v else Umax) -
          (Pf.Ta a).sup' hT (l t ω) ≤ Rb) ∧ Rb < trueRegret G μ a hZ hS} ≤ δ4 := by
  refine (measure_mono ?_).trans hEB
  rintro ω ⟨t, Pf, a, Rb, hZ, hS, hT, hR0, hR, hlt⟩
  by_contra hcon
  have hcov : ∀ z ∈ G.term, l t ω z ≤ μ z ∧ μ z ≤ u t ω z := by
    intro z hz
    by_contra h
    exact hcon ⟨t, z, hz, h⟩
  refine absurd hlt (not_lt.mpr (interval_sound Pf hroot μ
    (fun v => if v ∈ G.term then u t ω v else Umax) (l t ω) a ?_ ?_ hZ hS hT hR0 hR))
  · intro v _ z hz
    have hz' : z ∈ G.term ∧ G.Reach v z := by simpa [Implicit.Zof] using hz
    by_cases hv : v ∈ G.term
    · have hzv : z = v := by
        rcases Relation.ReflTransGen.cases_head hz'.2 with h | ⟨c, hc, -⟩
        · exact h.symm
        · exact absurd hc (hleaf v hv c)
      simp only [hv, ↓reduceIte]
      rw [hzv]
      exact (hcov v hv).2
    · simp only [hv, ↓reduceIte]
      exact hU z hz'.1
  · intro y hy
    have hy' : Pf.sink y ∧ y ∈ G.term ∧ Pf.reach a y := by simpa [Prefix.Ta] using hy
    exact (hcov y hy'.2.1).1

end Hybrid

/-! ## The box-slack example of `thm:growing-conic-duality`(b) -/

section BoxExample

/-- **Theorem `thm:growing-conic-duality`(b), the looseness example.**  On the box `[-1, 1]²`
with `m = (1/2, 1/2)`, `L = I₂`, `β = 1` and mean-optimal anchor `(1, 1)`, the exact box slack
`sup_x [(x - xopt)ᵀm + β‖x - xopt‖]` equals `1` (attained at `(-1, 1)`), while the coordinate
sum `∑_j 2 h_j [β‖e_j‖ - |m_j|]_+` equals `2`. -/
theorem box_slack_example :
    IsGreatest ((fun x : EuclideanSpace ℝ (Fin 2) =>
        inner ℝ (x - !₂[(1 : ℝ), 1]) (!₂[(1 / 2 : ℝ), 1 / 2]) + 1 * ‖x - !₂[(1 : ℝ), 1]‖) ''
      {x | ∀ j, |x j| ≤ 1}) 1 ∧
    (∑ _j : Fin 2, 2 * (1 : ℝ) * max (1 * 1 - |(1 / 2 : ℝ)|) 0 = 2) := by
  have key : ∀ x : EuclideanSpace ℝ (Fin 2),
      inner ℝ (x - !₂[(1 : ℝ), 1]) (!₂[(1 / 2 : ℝ), 1 / 2]) + 1 * ‖x - !₂[(1 : ℝ), 1]‖ =
        (x 0 - 1) / 2 + (x 1 - 1) / 2 + Real.sqrt ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) := by
    intro x
    simp [PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    ring
  refine ⟨⟨⟨!₂[(-1 : ℝ), 1], ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> simp
  · show inner ℝ (!₂[(-1 : ℝ), 1] - !₂[(1 : ℝ), 1]) (!₂[(1 / 2 : ℝ), 1 / 2]) +
        1 * ‖!₂[(-1 : ℝ), 1] - !₂[(1 : ℝ), 1]‖ = 1
    rw [key]
    have e0 : (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 = -1 := rfl
    have e1 : (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
    rw [e0, e1]
    have hs : Real.sqrt (((-1 : ℝ) - 1) ^ 2 + (1 - 1) ^ 2) = 2 := by
      rw [show (((-1 : ℝ) - 1) ^ 2 + (1 - 1) ^ 2) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs]
    norm_num
  · rintro _ ⟨x, hx, rfl⟩
    show inner ℝ (x - !₂[(1 : ℝ), 1]) (!₂[(1 / 2 : ℝ), 1 / 2]) + 1 * ‖x - !₂[(1 : ℝ), 1]‖ ≤ 1
    rw [key]
    have h0 := abs_le.mp (hx 0)
    have h1 := abs_le.mp (hx 1)
    have hs : Real.sqrt ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) ≤ 1 - (x 0 - 1) / 2 - (x 1 - 1) / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x 0) (by linarith : (0 : ℝ) ≤ x 0 + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x 1) (by linarith : (0 : ℝ) ≤ x 1 + 1),
        sq_nonneg (x 0 + x 1)]
    linarith
  · rw [Fin.sum_univ_two]
    norm_num

end BoxExample

end

end JointRootCert.NewGrow
