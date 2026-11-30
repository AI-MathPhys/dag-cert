/-
Joint Root Certification: reviewer-facing index of the numbered results of the manuscript section
"Decision-Directed Discovery in Growing Implicit Search DAGs" (29 results).
-/
import JointRootCert

/-!
# Index of the manuscript's numbered results, part 4: growing implicit search DAGs

One section per numbered result of the section "Decision-Directed Discovery in Growing Implicit
Search DAGs" of `manuscript/joint_cert_manuscript.tex` (29 results, from
`thm:growing-cancellation` to `prop:structural-intersection-risk`), in the order of the LaTeX
source. The conventions are those of `JointRootCert/Manuscript.lean`, of which this file is a
continuation (same namespace).

Each section contains

* a main theorem named after the LaTeX label (`thm:growing-cancellation` becomes
  `thm_growing_cancellation`, `v13-b-floor` becomes `v13_b_floor`), whose doc comment gives the
  manuscript statement in words (notation paraphrased), the modelling notes, and, where the
  printed statement is false, underspecified or needs an unstated hypothesis, what was corrected
  or added;
* companion theorems (suffixed names) for the other clauses of the statement, for corrected or
  alternative forms, and for instances showing that the hypotheses can be met.

Every theorem here restates, in full, the statement of the Lean theorem cited in its doc comment,
and is proved by applying that theorem to the hypotheses. Lean therefore checks that each
statement printed in this file is the cited theorem's statement (up to definitional unfolding);
nothing new is proved here. The statements were produced by printing the elaborated types of the
cited theorems and checking that they elaborate back to the same propositions; some are printed
with explicit binder and numeral types (`(2 : ℝ)`), and measurability with respect to a
filtration is written `Measurable[ℱ s]`, `MeasurableSet[ℱ s]`, where the default printing does
not elaborate.

The numbers (Theorem G.2, ...) were obtained by counting the theorem-like environments of the
section in the LaTeX source (one counter per section, shared by all environments; the section is
the seventh appendix section), since no compiled copy of the current source was available.

Definitions used in the statements live in the cited files (`NewGrow`, `CloseGrow`, `FinalGrow`,
`FinalJLB`, `GenKL`, `FinalHybrid`, `NewST`, `CloseST`, `FinalST`, `NewV13b`, `NewV13e`,
`CloseV13`, `FinalV13`); the status of each result and the manuscript issues are listed in
`lean/AUDIT_ROUND3.md`.
-/

universe u u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8

-- The statements are printed from elaborated types, which keep the names of bound variables
-- that the statement does not use.
set_option linter.unusedVariables false

-- The cited modules state finite sets and cardinalities with classical decidability, and use the
-- notations `μ[f | m]`, `Measurable[m]`, `MeasurableSet[m]`.
open scoped Classical MeasureTheory

namespace JointRootCert.Manuscript

/-! ### `thm:growing-cancellation`: Theorem G.2 (Exact shared-subtree cancellation and monotone tightening) -/

/-- **Theorem G.2** `thm:growing-cancellation`: Exact shared-subtree cancellation and monotone tightening.

Manuscript: Let G_t be a canonical prefix-DAG with sound nested envelopes and suppose θ* ∈ Θ_t.
(a) Every node v ∈ T_t(a) ∪ F_t(a) reachable from a in G_t satisfies Z*(v) ⊆ S*(a), whatever
undiscovered transpositions lie below v; hence no terminal of Z*(v) contributes positive regret
against a, and the outside-restricted prefix bound is sound on the full implicit DAG G*: r*(a) :=
max_{z ∈ Z*} μ*(z) − max_{y ∈ S*(a)} μ*(y) ≤ R_t^grow(a). (b) If G_{t+} is obtained from G_t by
expanding a frontier node v into its children, with nested envelopes and canonical transposition
merging and Θ_t fixed, then R_{t+}^grow(a) ≤ R_t^grow(a) for every root action a.

Lean: `NewGrow.growing_cancellation_sound` (`JointRootCert/NewGrow.lean`). The implicit DAG is a
finite graph on canonical keys (`NewGrow.Implicit`; vertices are keys, so transposition merging is
the identification of vertices); a prefix (`NewGrow.Prefix`) is its vertex set and its set of
expanded vertices. `ev θ φ` stands for φᵀθ, and the confidence set Θ is arbitrary.
`NewGrow.growRegret` is the appendix convention: an extended real, equal to +∞ when T_t(a) is
empty. Hypothesis the manuscript leaves implicit (`hroot`): every terminal is reachable from some
root action. The main theorem is clause (a); the inclusion Z*(v) ⊆ S*(a) and clause (b) are the
companions. -/
theorem thm_growing_cancellation
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    (P : NewGrow.Prefix G)
    {E : Type u_3}
    {Θp : Type u_4}
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (ev : Θp → E → ℝ)
    (Θ : Set Θp)
    (φ : V → E)
    (Φ : V → Set E)
    (ξ : V → ℝ)
    (θs : Θp)
    (hθ : θs ∈ Θ)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = ev θs (φ z) + δs z)
    (hsound : ∀ (v : V), P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    (a : A)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty) :
      (↑(NewGrow.trueRegret G μ a hZ hS) : EReal) ≤ NewGrow.growRegret P ev Θ φ Φ ξ a :=
  @NewGrow.growing_cancellation_sound V A _ G P E Θp hroot ev Θ φ Φ ξ θs hθ δs μ hμ hsound a hZ hS

/-- Companion to Theorem G.2 `thm:growing-cancellation`: first claim of (a): every vertex reachable
from a in the prefix has Z*(v) ⊆ S*(a). Lean: `NewGrow.Prefix.Zof_subset_Sstar`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_cancellation_subset
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    (P : NewGrow.Prefix G)
    {a : A}
    {v : V}
    (h : P.reach a v) :
      G.Zof v ⊆ G.Sstar a :=
  @NewGrow.Prefix.Zof_subset_Sstar V A _ G P a v h

/-- Companion to Theorem G.2 `thm:growing-cancellation`: clause (b): expanding a frontier node with
nested child envelopes does not increase R^grow(a). Lean: `NewGrow.growing_cancellation_mono`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_cancellation_mono
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    (P : NewGrow.Prefix G)
    {E : Type u_3}
    {Θp : Type u_4}
    (ev : Θp → E → ℝ)
    (Θ : Set Θp)
    (φ : V → E)
    (Φ : V → Set E)
    (ξ : V → ℝ)
    {v : V}
    (hv : P.sink v)
    (hnt : v ∉ G.term)
    (hnest : ∀ (u : V), G.edge v u → u ∉ P.Vt → Φ u ⊆ Φ v ∧ ξ u ≤ ξ v)
    (a : A) :
      NewGrow.growRegret (P.expand v hv hnt) ev Θ φ Φ ξ a ≤ NewGrow.growRegret P ev Θ φ Φ ξ a :=
  @NewGrow.growing_cancellation_mono V A _ G P E Θp ev Θ φ Φ ξ v hv hnt hnest a

/-! ### `thm:growing-conic-duality`: Theorem G.3 (Conic split-envelope duality and dimension-only witness sparsity) -/

/-- **Theorem G.3** `thm:growing-conic-duality`: Conic split-envelope duality and dimension-only witness sparsity.

Manuscript: Let Θ_t = {m_t + L_t u : ‖u‖₂ ≤ β_t}, fix an action a with T_t(a) ≠ ∅ and an outside
sink v with compact convex envelope Φ̂(v). (a) The exact worst-case advantage D_t^grow(v, T_t(a))
= sup_{θ ∈ Θ_t} sup_{φ ∈ Φ̂(v)} min_{y ∈ T_t(a)} [(φ − φ(y))ᵀθ + ξ̄(v) + ξ̄(y)] is at most min_{p
∈ Δ(T_t(a))} sup_{φ ∈ Φ̂(v)} [(φ − φ_p)ᵀm_t + β_t‖L_tᵀ(φ − φ_p)‖₂ + ξ̄(v) + Σ_y p_y ξ̄(y)], with
equality when v is a materialized terminal (Φ̂(v) = {φ(v)}). (b) For a mean-optimal anchor φ_v^opt
and any sound structural slack s_opt(v) ≥ sup_{φ ∈ Φ̂(v)} [(φ − φ_v^opt)ᵀm_t + β_t‖L_tᵀ(φ −
φ_v^opt)‖₂], D_t^grow ≤ D̂_t^grow := min_p [(φ_v^opt − φ_p)ᵀm_t + β_t‖L_tᵀ(φ_v^opt − φ_p)‖₂ +
ξ̄(v) + Σ_y p_y ξ̄(y)] + s_opt(v); for box envelopes [c_v − h_v, c_v + h_v], s_opt(v) = Σ_j
2h_{v,j}[β_t‖L_tᵀe_j‖₂ − |m_{t,j}|]_+ is a sound slack that collapses to 0 once all coordinate
signs are resolved (it can be strictly looser than the exact box supremum: on [−1,1]² with m_t =
(1/2,1/2), L_t = I₂, β_t = 1 the exact slack is 1 and the coordinate sum is 2; group-sparse
capped-simplex envelopes have an analogous closed form); for a materialized terminal s_opt = 0 and
D̂ = D. (c) The minimization in (b) has an optimal inside witness p* with |supp(p*)| ≤ rank(L_t) +
1 ≤ d + 1, for arbitrary residual bounds ξ̄(y).

Lean: `NewGrow.conic_dual_bound` (`JointRootCert/NewGrow.lean`). The ellipsoid is `m + L(B₂(β))`
for a linear map `L` between finite-dimensional inner product spaces. The main theorem is (a): the
dual minimum is attained and bounds D^grow from above; the envelope is only assumed compact and
nonempty. Companions: equality on terminals; (b) and (c) together (`split_socp`, the sparse
optimal witness coming from `sparse_optimal`); the terminal case of (b); the box slack, its
collapse, and the looseness example. Not formalized: the group-sparse “analogous closed form”, for
which the manuscript gives no formula. -/
theorem thm_growing_conic_duality
    {ι : Type u_1}
    [Fintype ι]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {β : ℝ}
    {Φ : Set E}
    [Nonempty ι]
    (f : ι → E)
    (ξ : ι → ℝ)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (ξv : ℝ)
    (hβ : 0 ≤ β)
    (hΦ : IsCompact Φ)
    (hne : Φ.Nonempty) :
      ∃ p ∈ simplex ι,
        IsLeast (NewGrow.dualSup f ξ m L β ξv Φ '' simplex ι) (NewGrow.dualSup f ξ m L β ξv Φ p) ∧
          NewGrow.Dgrow f ξ m L β ξv Φ ≤ NewGrow.dualSup f ξ m L β ξv Φ p :=
  @NewGrow.conic_dual_bound ι _ E _ _ _ F _ _ _ β Φ _ f ξ m L ξv hβ hΦ hne

/-- Companion to Theorem G.3 `thm:growing-conic-duality`: (a), equality when the envelope is the
singleton {φ(v)}. Lean: `NewGrow.conic_dual_terminal_eq` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_conic_duality_terminal
    {ι : Type u_1}
    [Fintype ι]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {β : ℝ}
    [Nonempty ι]
    (f : ι → E)
    (ξ : ι → ℝ)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (ξv : ℝ)
    (hβ : 0 ≤ β)
    (x : E) :
      ∃ p ∈ simplex ι,
        IsLeast (NewGrow.dualSup f ξ m L β ξv {x} '' simplex ι) (NewGrow.dualSup f ξ m L β ξv {x} p) ∧
          NewGrow.Dgrow f ξ m L β ξv {x} = NewGrow.dualSup f ξ m L β ξv {x} p :=
  @NewGrow.conic_dual_terminal_eq ι _ E _ _ _ F _ _ _ β _ f ξ m L ξv hβ x

/-- Companion to Theorem G.3 `thm:growing-conic-duality`: (b) and (c): the split-envelope bound D^grow
≤ D̂^grow, with an optimal witness of at most rank(L) + 1 ≤ d + 1 nonzero entries. Lean:
`NewGrow.split_socp` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_conic_duality_split
    {ι : Type u_1}
    [Fintype ι]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {β : ℝ}
    {Φ : Set E}
    [Nonempty ι]
    (f : ι → E)
    (ξ : ι → ℝ)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (ξv : ℝ)
    (hβ : 0 ≤ β)
    (hΦ : IsCompact Φ)
    (hne : Φ.Nonempty)
    (xopt : E)
    {s : ℝ}
    (hs : ∀ x ∈ Φ, inner ℝ (x - xopt) m + β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) (x - xopt)‖ ≤ s) :
      ∃ p ∈ simplex ι,
        IsLeast (NewGrow.gObj f ξ m L β ξv xopt '' simplex ι) (NewGrow.gObj f ξ m L β ξv xopt p) ∧
          Finset.card {y | p y ≠ 0} ≤ Module.finrank ℝ ↥L.range + 1 ∧
            Module.finrank ℝ ↥L.range + 1 ≤ Module.finrank ℝ E + 1 ∧
              NewGrow.Dgrow f ξ m L β ξv Φ ≤ NewGrow.gObj f ξ m L β ξv xopt p + s :=
  @NewGrow.split_socp ι _ E _ _ _ F _ _ _ β Φ _ f ξ m L ξv hβ hΦ hne xopt s hs

/-- Companion to Theorem G.3 `thm:growing-conic-duality`: (b), terminal case: the slack is zero and
D̂^grow = D^grow. Lean: `NewGrow.split_socp_terminal` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_conic_duality_split_terminal
    {ι : Type u_1}
    [Fintype ι]
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {β : ℝ}
    [Nonempty ι]
    (f : ι → E)
    (ξ : ι → ℝ)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (ξv : ℝ)
    (hβ : (0 : ℝ) ≤ β)
    (x : E) :
      (∀ x' ∈ ({x} : Set E), inner ℝ (x' - x) m + β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) (x' - x)‖ = (0 : ℝ)) ∧
        ∃ p ∈ simplex ι,
          IsLeast (NewGrow.gObj f ξ m L β ξv x '' simplex ι) (NewGrow.gObj f ξ m L β ξv x p) ∧
            NewGrow.Dgrow f ξ m L β ξv {x} = NewGrow.gObj f ξ m L β ξv x p + (0 : ℝ) :=
  @NewGrow.split_socp_terminal ι _ E _ _ _ F _ _ _ β _ f ξ m L ξv hβ x

/-- Companion to Theorem G.3 `thm:growing-conic-duality`: (b), box envelopes: the closed-form
coordinate slack is sound for the mean-optimal anchor. Lean: `NewGrow.box_slack_sound`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_conic_duality_box
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {β : ℝ}
    {κ : Type u_4}
    [Fintype κ]
    (b : OrthonormalBasis κ ℝ E)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (hβ : 0 ≤ β)
    (c : E)
    (xopt : E)
    (h : κ → ℝ)
    (hopt : ∀ (j : κ), inner ℝ ((b : κ → E) j) (xopt - c) = (inner ℝ ((b : κ → E) j) m).sign * h j)
    {x : E}
    (hx : ∀ (j : κ), |inner ℝ ((b : κ → E) j) (x - c)| ≤ h j) :
      inner ℝ (x - xopt) m + β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) (x - xopt)‖ ≤
        ∑ j,
          2 * h j *
            max
              (β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) ((b : κ → E) j)‖ - |inner ℝ ((b : κ → E) j) m|)
              0 :=
  @NewGrow.box_slack_sound E _ _ _ F _ _ _ β κ _ b m L hβ c xopt h hopt x hx

/-- Companion to Theorem G.3 `thm:growing-conic-duality`: (b), the box slack is 0 once β‖Lᵀe_j‖ ≤
|m_j| for every coordinate. Lean: `NewGrow.box_slack_collapse` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_conic_duality_box_collapse
    {E : Type u_2}
    [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : Type u_3}
    [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {κ : Type u_4}
    [Fintype κ]
    (b : OrthonormalBasis κ ℝ E)
    (m : E)
    (L : F →ₗ[ℝ] E)
    (β : ℝ)
    (h : κ → ℝ)
    (hres : ∀ (j : κ), β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) ((b : κ → E) j)‖ ≤ |inner ℝ ((b : κ → E) j) m|) :
      ∑ j,
          2 * h j *
            max
              (β * ‖((LinearMap.adjoint : (F →ₗ[ℝ] E) → E →ₗ[ℝ] F) L : E → F) ((b : κ → E) j)‖ - |inner ℝ ((b : κ → E) j) m|)
              0 =
        0 :=
  @NewGrow.box_slack_collapse E _ _ _ F _ _ _ κ _ b m L β h hres

/-- Companion to Theorem G.3 `thm:growing-conic-duality`: (b), the example on [−1,1]²: exact box slack
1, coordinate sum 2. Lean: `NewGrow.box_slack_example` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_conic_duality_box_example :
      IsGreatest
          ((fun (x : EuclideanSpace ℝ (Fin (2 : ℕ))) =>
              inner ℝ (x - WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (1 : ℝ)])
                  (WithLp.toLp (2 : ENNReal) ![(1 / 2 : ℝ), (1 / 2 : ℝ)]) +
                (1 : ℝ) * ‖x - WithLp.toLp (2 : ENNReal) ![(1 : ℝ), (1 : ℝ)]‖) ''
            {x : EuclideanSpace ℝ (Fin (2 : ℕ)) | ∀ (j : Fin (2 : ℕ)), |x.ofLp j| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) j)})
          (1 : ℝ) ∧
        ∑ _j : Fin (2 : ℕ), (2 : ℝ) * (1 : ℝ) * max ((1 : ℝ) * (1 : ℝ) - |(1 / 2 : ℝ)|) (0 : ℝ) = (2 : ℝ) :=
  @NewGrow.box_slack_example

/-! ### `thm:growing-separation`: Theorem G.4 (Anytime soundness and current-step frontier screening) -/

/-- **Theorem G.4** `thm:growing-separation`: Anytime soundness and current-step frontier screening.

Manuscript: Assume the fixed-dimension model μ*(z) = φ(z)ᵀθ* + δ*(z) with σ-sub-Gaussian noise,
‖θ*‖₂ ≤ B_θ, bounded residual |δ*(z)| ≤ ξ̄(z) ≤ ξ̄_max, and sound nested envelopes. (a) With the
residual-inflated radius β_t^rob = √λ B_θ + σ√(2 log(1/δ) + log(det V_t / λ^d)) + ξ̄_max √t, the
ellipsoid Θ_t = {θ : ‖θ − θ̂_t‖_{V_t} ≤ β_t^rob} satisfies P(∀ t ≥ 1, θ* ∈ Θ_t) ≥ 1 − δ with no
dependence on |Z*|; whenever Algorithm Growing CD-Joint terminates with R̂_τ^grow(â) ≤ ε, r*(â) ≤
ε on the full implicit DAG with probability at least 1 − δ. (b) Any outside frontier node v ∉
F_t(a) with D̂_t^grow(v, T_t(a)) ≤ ε is never selected by Rule 2 as an active challenger and never
requires expansion.

Lean: `FinalGrow.printedCDJoint_anytime_sound` (`JointRootCert/FinalGrow.lean`). The main theorem
is (a) for the algorithm as printed: `FinalGrow.PStep` is the transition relation of the
pseudo-code (Rule 1 with the printed mean-threshold trigger and child-path expansion; ties
arbitrary), and the statement is that, with probability at least 1 − δ, every run reaching a state
that returns a certified action has r*(â) ≤ ε. Two declared deviations from the pseudo-code: no
cooldown (the manuscript never defines “cooldown”), and no expansion budget in Rule 2 (see
`thm:growing-finite-sample`). Further choices the pseudo-code leaves open: y^opt is a sink
maximising the optimistic value, and the safeguarded contrast uses the terminal of T_t(b_t) with
the largest optimistic value. Hypothesis the manuscript leaves implicit: ε ≥ 0. Companions: (b)
for the printed Rule 2; (a) for the earlier transition relation `CloseGrow.GStep` (one expansion
per Rule 1 step); (a) for every adaptive algorithm (any certificate R̂_t^grow(a) ≤ ε at any time,
on any prefix); (b) in the form “the active challenger of an uncertified root has D̂ > ε”. The
coverage statement P(∀ t, θ* ∈ Θ_t) ≥ 1 − δ itself is `misspec_radius_whp` (`thm_t3_misspec`). -/
theorem thm_growing_separation
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    {Ω : Type u_4}
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {σ : ℝ}
    {lam : ℝ}
    {δ : ℝ}
    {ξmax : ℝ}
    {B : ℝ}
    {ε : ℝ}
    (hσ : (0 : ℝ) < σ)
    (hlam : (0 : ℝ) < lam)
    (hδ : (0 : ℝ) < δ)
    (hB : (0 : ℝ) ≤ B)
    (hξm : (0 : ℝ) ≤ ξmax)
    (hε : (0 : ℝ) ≤ ε)
    (hroot : ∀ z ∈ G.term, ∃ (a : A), G.Reach (G.act a) z)
    (φ : V → n → ℝ)
    (Φ : V → Set (n → ℝ))
    (ξ : V → ℝ)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ (2 : ℕ))
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ (z : V), |δs z| ≤ ξmax)
    (hsound : ∀ (v z : V), z ∈ G.Zof v → φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    {η : ℕ → Ω → ℝ}
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + (1 : ℕ))] (η s))
    (hsub : ∀ (s : ℕ), CondSubG μP ((↑ℱ : ℕ → MeasurableSpace Ω) s) (η s) σ)
    (D : Ω → CloseGrow.GData G n)
    (hDφ : ∀ (ω : Ω), (D ω).φ = φ)
    (hDΦ : ∀ (ω : Ω), (D ω).Φ = Φ)
    (hDξ : ∀ (ω : Ω), (D ω).ξ = ξ)
    (hDlam : ∀ (ω : Ω), (D ω).lam = lam)
    (hDε : ∀ (ω : Ω), (D ω).ε = ε)
    (hpred : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) s] fun (ω : Ω) => φ ((D ω).x s))
    (hm : ∀ (ω : Ω) (t : ℕ),
  (D ω).mhat t =
    (ridgeDesign lam fun (s : Fin t) => φ ((D ω).x (↑s : ℕ)))⁻¹.mulVec
      (∑ s : Fin t, (φ ((D ω).x (↑s : ℕ)) ⬝ᵥ θs + δs ((D ω).x (↑s : ℕ)) + η (↑s : ℕ) ω) • φ ((D ω).x (↑s : ℕ))))
    (hβ : ∀ (ω : Ω) (t : ℕ),
  (D ω).β t =
    √lam * B +
        σ *
          √((2 : ℝ) * Real.log ((1 : ℝ) / δ) +
              Real.log ((ridgeDesign lam fun (s : Fin t) => φ ((D ω).x (↑s : ℕ))).det / lam ^ Fintype.card n)) +
      ξmax * √(↑t : ℝ))
    (hslack : ∀ (ω : Ω) (k : ℕ) (v : V),
  ∀ x' ∈ Φ v,
    (x' - (D ω).xopt k v) ⬝ᵥ (D ω).mhat k + (D ω).β k * √(qinv ((D ω).Vm k) (x' - (D ω).xopt k v)) ≤ (D ω).sopt k v)
    (s0 : CloseGrow.GSt G) :
      (μP : Set Ω → ENNReal)
          {ω : Ω |
            ∃ (s : CloseGrow.GSt G) (pst : A → V → V → ℝ) (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty),
              Relation.ReflTransGen (FinalGrow.PStep (D ω)) s0 s ∧
                (D ω).DualTable s.P s.k pst ∧ (D ω).Certified s.P s.k pst a ∧ ε < NewGrow.trueRegret G μ a hZ hS} ≤
        ENNReal.ofReal δ :=
  @FinalGrow.printedCDJoint_anytime_sound V A _ G n _ _ Ω m0 μP _ ℱ σ lam δ ξmax B ε hσ hlam hδ hB hξm hε hroot φ Φ ξ δs μ θs hθ hμ hδs hsound η hη hsub D hDφ hDΦ hDξ hDlam hDε hpred hm hβ hslack s0

/-- Companion to Theorem G.4 `thm:growing-separation`: (b) for the printed algorithm: whenever the
printed Rule 2 fires, the expanded challenger has D̂ > ε. Lean:
`FinalGrow.printedCDJoint_rule2_pruning` (`JointRootCert/FinalGrow.lean`). -/
theorem thm_growing_separation_pruning
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    {D : CloseGrow.GData G n}
    {P : NewGrow.Prefix G}
    {k : ℕ}
    {pst : A → V → V → ℝ}
    {b : A}
    {yopt : V}
    {vt : V}
    (h : FinalGrow.PRule2 D P k pst b yopt vt) :
      D.ε < D.Dhat P k pst b vt ∧ ∀ (v : V), D.Dhat P k pst b v ≤ D.ε → v ≠ vt :=
  @FinalGrow.printedCDJoint_rule2_pruning V A _ G n _ _ D P k pst b yopt vt h

/-- Companion to Theorem G.4 `thm:growing-separation`: (a) for runs of the transition relation
`CloseGrow.GStep` (one expansion per Rule 1 step). Lean: `CloseGrow.growingCDJoint_anytime_sound`
(`JointRootCert/CloseGrow.lean`). -/
theorem thm_growing_separation_relation
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    {Ω : Type u_4}
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {σ : ℝ}
    {lam : ℝ}
    {δ : ℝ}
    {ξmax : ℝ}
    {B : ℝ}
    {ε : ℝ}
    (hσ : (0 : ℝ) < σ)
    (hlam : (0 : ℝ) < lam)
    (hδ : (0 : ℝ) < δ)
    (hB : (0 : ℝ) ≤ B)
    (hξm : (0 : ℝ) ≤ ξmax)
    (hε : (0 : ℝ) ≤ ε)
    (hroot : ∀ z ∈ G.term, ∃ (a : A), G.Reach (G.act a) z)
    (φ : V → n → ℝ)
    (Φ : V → Set (n → ℝ))
    (ξ : V → ℝ)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ (2 : ℕ))
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ (z : V), |δs z| ≤ ξmax)
    (hsound : ∀ (v z : V), z ∈ G.Zof v → φ z ∈ Φ v ∧ |δs z| ≤ ξ v)
    {η : ℕ → Ω → ℝ}
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + (1 : ℕ))] (η s))
    (hsub : ∀ (s : ℕ), CondSubG μP ((↑ℱ : ℕ → MeasurableSpace Ω) s) (η s) σ)
    (D : Ω → CloseGrow.GData G n)
    (hDφ : ∀ (ω : Ω), (D ω).φ = φ)
    (hDΦ : ∀ (ω : Ω), (D ω).Φ = Φ)
    (hDξ : ∀ (ω : Ω), (D ω).ξ = ξ)
    (hDlam : ∀ (ω : Ω), (D ω).lam = lam)
    (hDε : ∀ (ω : Ω), (D ω).ε = ε)
    (hpred : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) s] fun (ω : Ω) => φ ((D ω).x s))
    (hm : ∀ (ω : Ω) (t : ℕ),
  (D ω).mhat t =
    (ridgeDesign lam fun (s : Fin t) => φ ((D ω).x (↑s : ℕ)))⁻¹.mulVec
      (∑ s : Fin t, (φ ((D ω).x (↑s : ℕ)) ⬝ᵥ θs + δs ((D ω).x (↑s : ℕ)) + η (↑s : ℕ) ω) • φ ((D ω).x (↑s : ℕ))))
    (hβ : ∀ (ω : Ω) (t : ℕ),
  (D ω).β t =
    √lam * B +
        σ *
          √((2 : ℝ) * Real.log ((1 : ℝ) / δ) +
              Real.log ((ridgeDesign lam fun (s : Fin t) => φ ((D ω).x (↑s : ℕ))).det / lam ^ Fintype.card n)) +
      ξmax * √(↑t : ℝ))
    (hslack : ∀ (ω : Ω) (k : ℕ) (v : V),
  ∀ x' ∈ Φ v,
    (x' - (D ω).xopt k v) ⬝ᵥ (D ω).mhat k + (D ω).β k * √(qinv ((D ω).Vm k) (x' - (D ω).xopt k v)) ≤ (D ω).sopt k v)
    (s0 : CloseGrow.GSt G) :
      (μP : Set Ω → ENNReal)
          {ω : Ω |
            ∃ (s : CloseGrow.GSt G) (pst : A → V → V → ℝ) (a : A) (hZ : G.Zall.Nonempty) (hS : (G.Sstar a).Nonempty),
              Relation.ReflTransGen (CloseGrow.GStep (D ω)) s0 s ∧
                (D ω).DualTable s.P s.k pst ∧ (D ω).Certified s.P s.k pst a ∧ ε < NewGrow.trueRegret G μ a hZ hS} ≤
        ENNReal.ofReal δ :=
  @CloseGrow.growingCDJoint_anytime_sound V A _ G n _ _ Ω m0 μP _ ℱ σ lam δ ξmax B ε hσ hlam hδ hB hξm hε hroot φ Φ ξ δs μ θs hθ hμ hδs hsound η hη hsub D hDφ hDΦ hDξ hDlam hDε hpred hm hβ hslack s0

/-- Companion to Theorem G.4 `thm:growing-separation`: (a) for every adaptive algorithm: with
probability at least 1 − δ, at all times and on all prefix-DAGs with sound envelopes, a
certificate R̂_t^grow(a) ≤ ε implies r*(a) ≤ ε. Lean: `NewGrow.growing_anytime_sound`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_separation_any_algorithm
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {V : Type u_2}
    {A : Type u_3}
    [Fintype V]
    {Ω : Type u_4}
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {σ : ℝ}
    {lam : ℝ}
    {δ : ℝ}
    {ξmax : ℝ}
    {B : ℝ}
    (hσ : (0 : ℝ) < σ)
    (hlam : (0 : ℝ) < lam)
    (hδ : (0 : ℝ) < δ)
    (hB : (0 : ℝ) ≤ B)
    (hξ : (0 : ℝ) ≤ ξmax)
    {η : ℕ → Ω → ℝ}
    {feat : ℕ → Ω → n → ℝ}
    (bias : ℕ → Ω → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ (2 : ℕ))
    (hbias : ∀ (s : ℕ) (ω : Ω), |bias s ω| ≤ ξmax)
    (hfeat : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) s] (feat s))
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + (1 : ℕ))] (η s))
    (hsub : ∀ (s : ℕ), CondSubG μP ((↑ℱ : ℕ → MeasurableSpace Ω) s) (η s) σ)
    (G : NewGrow.Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ (a : A), G.Reach (G.act a) z)
    (φ : V → n → ℝ)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z) :
      (μP : Set Ω → ENNReal)
          {ω : Ω |
            ∃ (t : ℕ) (P : NewGrow.Prefix G) (Φ : V → Set (n → ℝ)) (ξ : V → ℝ) (a : A) (ε : ℝ) (hZ : G.Zall.Nonempty) (hS :
              (G.Sstar a).Nonempty),
              (∀ (v : V), P.sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ v ∧ |δs z| ≤ ξ v) ∧
                (0 : ℝ) ≤ ε ∧
                  NewGrow.GrowCert P φ Φ ξ
                      ((ridgeDesign lam fun (s : Fin t) => feat (↑s : ℕ) ω)⁻¹.mulVec
                        (∑ s : Fin t, (feat (↑s : ℕ) ω ⬝ᵥ θs + bias (↑s : ℕ) ω + η (↑s : ℕ) ω) • feat (↑s : ℕ) ω))
                      (ridgeDesign lam fun (s : Fin t) => feat (↑s : ℕ) ω)
                      (√lam * B +
                          σ *
                            √((2 : ℝ) * Real.log ((1 : ℝ) / δ) +
                                Real.log ((ridgeDesign lam fun (s : Fin t) => feat (↑s : ℕ) ω).det / lam ^ Fintype.card n)) +
                        ξmax * √(↑t : ℝ))
                      a ε ∧
                    ε < NewGrow.trueRegret G μ a hZ hS} ≤
        ENNReal.ofReal δ :=
  @NewGrow.growing_anytime_sound n _ _ V A _ Ω m0 μP _ ℱ σ lam δ ξmax B hσ hlam hδ hB hξ η feat bias θs hθ hbias hfeat hη hsub G hroot φ δs μ hμ

/-- Companion to Theorem G.4 `thm:growing-separation`: (b), rule form: while the optimistic root is
not certified, its active challenger has D̂ > ε. Lean: `NewGrow.growing_pruning_rule`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_separation_pruning_rule
    {ι : Type u_4}
    (O : Finset ι)
    (D : ι → ℝ)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (hne : O.Nonempty)
    (hnot : ε < max 0 (O.sup' hne D))
    {vt : ι}
    (hmax : ∀ v ∈ O, D v ≤ D vt)
    {v : ι}
    (hv : D v ≤ ε) :
      ε < D vt ∧ v ≠ vt :=
  @NewGrow.growing_pruning_rule ι O D ε hε hne hnot vt hmax v hv

/-! ### `thm:growing-finite-sample`: Theorem G.5 (Non-asymptotic |Z*|-independent observation cost and gap-dependent expansion pruning) -/

/-- **Theorem G.5** `thm:growing-finite-sample`: Non-asymptotic |Z*|-independent observation cost and gap-dependent expansion pruning.

Manuscript: Assume the fixed-dimension realizable (ξ̄ ≡ 0) unit-noise model with ‖φ(z)‖₂ ≤ L_φ,
query costs 0 < c_min ≤ c_x ≤ c_max, and a positive nondecreasing anytime-valid radius β_t with θ*
∈ Θ_t for all t. Run Growing CD-Joint with finite balance η ∈ [0, ∞) and eager inside safeguard.
(a) If on every measurement step before termination τ the active outside anchor lies in the
κ_T-scaled symmetric hull of the materialized terminals (φ_{v_t}^opt = Σ_{x ∈ T_t} α_x φ(x), ‖α‖₁
≤ κ_T), then the cumulative observation cost satisfies Σ_{t ∈ T_meas} c_{x_{t+1}} ≤ 4(κ_T + 1)²(1
+ η)² c_max (1 + L_φ²/λ) β_{τ−1}² / ε² · log(det V_τ / λ^d), with no dependence on |Z*|; κ_T = 1,
η = 0 gives the finite-DAG constant 16. (b) Let a* be an optimal root action with value V*(a*), y*
∈ T_t(a*) a materialized inside witness with suboptimality δ_in = V*(a*) − μ*(y*) ≥ 0, and v ∉
F_t(a*) an outside frontier node with envelope gap Δ_env(v) = V*(a*) − sup_{φ ∈ Φ̂(v)} φᵀθ*.
Whenever 2β_t‖φ_v^opt − φ(y*)‖_{V_t⁻¹} + s_opt(v) ≤ Δ_env(v) − δ_in − ε, D̂_t^grow(v, T_t(a*)) ≤
ε, so v is never selected by Rule 2 as an active challenger and never requires expansion
(permanently, if the pruning record is retained under anytime coverage).

Lean: `FinalGrow.printedCDJoint_cost` (`JointRootCert/FinalGrow.lean`). The main theorem is (a)
for the algorithm as printed (`FinalGrow.PStep`: printed Rule 1 with the mean-threshold trigger
and child-path expansion), for every run from a state with no measurement to a state with τ
measurements; `B` is any bound of the radius on the measurement steps (β_{τ−1} for a nondecreasing
radius). Two declared deviations from the pseudo-code. (1) No cooldown: the manuscript never
defines it. (2) No expansion budget in Rule 2. This is a correction: with an exhausted budget the
printed proof step “Rule 2 did not trigger, so s_opt ≤ η·w_stat” fails and the bound (a) itself is
false (budget 0, d = 1: a₁ with a terminal of feature 1 and an inside frontier node with anchor 1
and slack 3ε, a₂ with only a frontier node with anchor 1 and slack 2ε; Rule 3 then measures a zero
contrast forever). The pseudo-code does not say which terminal the safeguarded contrast uses; Lean
takes the terminal of T_t(b_t) with the largest optimistic value. Clause (b) needs ε ≥ 0, which
the manuscript does not state (the argument in fact gives the bound with −ε). Companions: (b) for
the printed algorithm; (a) with every hypothesis discharged on a concrete run; (a) for the earlier
relation `CloseGrow.GStep`; (a) from per-step conditions; the constant 16; (b) on the confidence
event. The sentence on permanent pruning is the retention of a valid record and is not a separate
theorem. -/
theorem thm_growing_finite_sample
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    (D : CloseGrow.GData G n)
    (hlam : (0 : ℝ) < D.lam)
    {cmax : ℝ}
    {Lsq : ℝ}
    {B : ℝ}
    {κT : ℝ}
    (hcost : ∀ (x : V), (0 : ℝ) < D.cost x ∧ D.cost x ≤ cmax)
    (hcmax : (0 : ℝ) < cmax)
    (hφ : ∀ (x : V), D.φ x ⬝ᵥ D.φ x ≤ Lsq)
    (hLsq : (0 : ℝ) ≤ Lsq)
    (hε : (0 : ℝ) < D.ε)
    (hB : (0 : ℝ) < B)
    (hκ : (0 : ℝ) ≤ κT)
    (hη : (0 : ℝ) ≤ D.η)
    (hξ : ∀ (v : V), D.ξ v = (0 : ℝ))
    (hterm : ∀ (k : ℕ), ∀ z ∈ G.term, D.xopt k z = D.φ z ∧ D.sopt k z = (0 : ℝ))
    {s0 : CloseGrow.GSt G}
    {s : CloseGrow.GSt G}
    (hrun : Relation.ReflTransGen (FinalGrow.PStep D) s0 s)
    (h0 : s0.k = (0 : ℕ))
    (hβ : ∀ t < s.k, (0 : ℝ) < D.β t ∧ D.β t ≤ B)
    (hhull : ∀ (P : NewGrow.Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (b : A) (yopt ysafe vt : V),
  k < s.k →
    Relation.ReflTransGen (FinalGrow.PStep D) s0 { P := P, k := k } →
      FinalGrow.PMeas D P k pst b yopt ysafe vt →
        ∃ (α : V → ℝ), D.xopt k vt = ∑ y ∈ P.T, α y • D.φ y ∧ ∑ y ∈ P.T, |α y| ≤ κT) :
      ∑ t ∈ Finset.range s.k, D.cost (D.x t) ≤
        (4 : ℝ) * (κT + (1 : ℝ)) ^ (2 : ℕ) * ((1 : ℝ) + D.η) ^ (2 : ℕ) * cmax * ((1 : ℝ) + Lsq / D.lam) * B ^ (2 : ℕ) /
            D.ε ^ (2 : ℕ) *
          Real.log ((design D.lam D.φ D.x s.k).det / D.lam ^ Fintype.card n) :=
  @FinalGrow.printedCDJoint_cost V A _ G n _ _ D hlam cmax Lsq B κT hcost hcmax hφ hLsq hε hB hκ hη hξ hterm s0 s hrun h0 hβ hhull

/-- Companion to Theorem G.5 `thm:growing-finite-sample`: (b) for the printed algorithm (with ε ≥ 0):
under the gap condition D̂_t^grow(v, T_t(a*)) ≤ ε and the printed Rule 2 does not select v. Lean:
`FinalGrow.printedCDJoint_prune_gap` (`JointRootCert/FinalGrow.lean`). -/
theorem thm_growing_finite_sample_prune
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    (D : CloseGrow.GData G n)
    (hlam : 0 < D.lam)
    (hξ : ∀ (v : V), D.ξ v = 0)
    (P : NewGrow.Prefix G)
    (k : ℕ)
    (pst : A → V → V → ℝ)
    (htab : D.DualTable P k pst)
    (θs : n → ℝ)
    (hcov : √((D.mhat k - θs) ⬝ᵥ (D.Vm k).mulVec (D.mhat k - θs)) ≤ D.β k)
    (astar : A)
    (ystar : V)
    (v : V)
    (hy : ystar ∈ P.Ta astar)
    (hv : v ∈ P.O astar)
    (hanchor : D.xopt k v ∈ D.Φ v)
    {Vstar : ℝ}
    {Δenv : ℝ}
    {δin : ℝ}
    (hε : 0 ≤ D.ε)
    (hΔ : ∀ x ∈ D.Φ v, x ⬝ᵥ θs ≤ Vstar - Δenv)
    (hin : D.φ ystar ⬝ᵥ θs = Vstar - δin)
    (hgap : 2 * D.β k * √(qinv (D.Vm k) (D.xopt k v - D.φ ystar)) + D.sopt k v ≤ Δenv - δin - D.ε) :
      D.Dhat P k pst astar v ≤ D.ε ∧ ∀ (yopt vt : V), FinalGrow.PRule2 D P k pst astar yopt vt → v ≠ vt :=
  @FinalGrow.printedCDJoint_prune_gap V A _ G n _ _ D hlam hξ P k pst htab θs hcov astar ystar v hy hv hanchor Vstar Δenv δin hε hΔ hin hgap

/-- Companion to Theorem G.5 `thm:growing-finite-sample`: (a) with every hypothesis discharged on the
concrete run `FinalGrow.exRun_PStep`. Lean: `FinalGrow.exRun_cost_printed`
(`JointRootCert/FinalGrow.lean`). -/
theorem thm_growing_finite_sample_instance :
      ∑ t ∈ Finset.range 1, FinalGrow.exD.cost (FinalGrow.exD.x t) ≤
        4 * (1 + 1) ^ 2 * (1 + FinalGrow.exD.η) ^ 2 * 1 * (1 + 1 / FinalGrow.exD.lam) * 1 ^ 2 / FinalGrow.exD.ε ^ 2 *
          Real.log
            ((design FinalGrow.exD.lam FinalGrow.exD.φ FinalGrow.exD.x 1).det / FinalGrow.exD.lam ^ Fintype.card (Fin 1)) :=
  @FinalGrow.exRun_cost_printed

/-- Companion to Theorem G.5 `thm:growing-finite-sample`: (a) for runs of the transition relation
`CloseGrow.GStep`. Lean: `CloseGrow.growingCDJoint_cost` (`JointRootCert/CloseGrow.lean`). -/
theorem thm_growing_finite_sample_relation
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    (D : CloseGrow.GData G n)
    (hlam : (0 : ℝ) < D.lam)
    {cmax : ℝ}
    {Lsq : ℝ}
    {B : ℝ}
    {κT : ℝ}
    (hcost : ∀ (x : V), (0 : ℝ) < D.cost x ∧ D.cost x ≤ cmax)
    (hcmax : (0 : ℝ) < cmax)
    (hφ : ∀ (x : V), D.φ x ⬝ᵥ D.φ x ≤ Lsq)
    (hLsq : (0 : ℝ) ≤ Lsq)
    (hε : (0 : ℝ) < D.ε)
    (hB : (0 : ℝ) < B)
    (hκ : (0 : ℝ) ≤ κT)
    (hη : (0 : ℝ) ≤ D.η)
    (hξ : ∀ (v : V), D.ξ v = (0 : ℝ))
    (hterm : ∀ (k : ℕ), ∀ z ∈ G.term, D.xopt k z = D.φ z ∧ D.sopt k z = (0 : ℝ))
    {s0 : CloseGrow.GSt G}
    {s : CloseGrow.GSt G}
    (hrun : Relation.ReflTransGen (CloseGrow.GStep D) s0 s)
    (h0 : s0.k = (0 : ℕ))
    (hβ : ∀ t < s.k, (0 : ℝ) < D.β t ∧ D.β t ≤ B)
    (hhull : ∀ (P : NewGrow.Prefix G) (k : ℕ) (pst : A → V → V → ℝ) (b : A) (yopt vt : V),
  k < s.k →
    Relation.ReflTransGen (CloseGrow.GStep D) s0 { P := P, k := k } →
      D.MeasConfig P k pst b yopt vt → ∃ (α : V → ℝ), D.xopt k vt = ∑ y ∈ P.T, α y • D.φ y ∧ ∑ y ∈ P.T, |α y| ≤ κT) :
      ∑ t ∈ Finset.range s.k, D.cost (D.x t) ≤
        (4 : ℝ) * (κT + (1 : ℝ)) ^ (2 : ℕ) * ((1 : ℝ) + D.η) ^ (2 : ℕ) * cmax * ((1 : ℝ) + Lsq / D.lam) * B ^ (2 : ℕ) /
            D.ε ^ (2 : ℕ) *
          Real.log ((design D.lam D.φ D.x s.k).det / D.lam ^ Fintype.card n) :=
  @CloseGrow.growingCDJoint_cost V A _ G n _ _ D hlam cmax Lsq B κT hcost hcmax hφ hLsq hε hB hκ hη hξ hterm s0 s hrun h0 hβ hhull

/-- Companion to Theorem G.5 `thm:growing-finite-sample`: (a) from per-step conditions on the
measurement steps (not certified; Rule 2 did not fire or the safeguard is active; hull condition;
Rule 3 maximises the score). Lean: `NewGrow.growing_cost` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_finite_sample_stepwise
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    {lam : ℝ}
    (hlam : (0 : ℝ) < lam)
    (φ : X → n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {Lsq : ℝ}
    {ε : ℝ}
    {B : ℝ}
    {κT : ℝ}
    {η : ℝ}
    (hcost : ∀ (x : X), (0 : ℝ) < cost x ∧ cost x ≤ cmax)
    (hcmax : (0 : ℝ) < cmax)
    (hφ : ∀ (x : X), φ x ⬝ᵥ φ x ≤ Lsq)
    (hLsq : (0 : ℝ) ≤ Lsq)
    (hε : (0 : ℝ) < ε)
    (hB : (0 : ℝ) < B)
    (hκ : (0 : ℝ) ≤ κT)
    (hη : (0 : ℝ) ≤ η)
    (τ : ℕ)
    (x : ℕ → X)
    (T : ℕ → Finset X)
    (g : ℕ → n → ℝ)
    (mhat : ℕ → n → ℝ)
    (β : ℕ → ℝ)
    (sopt : ℕ → ℝ)
    (hβ : ∀ t < τ, (0 : ℝ) < β t ∧ β t ≤ B)
    (hD : ∀ t < τ, ε < g t ⬝ᵥ mhat t + β t * √(qinv (design lam φ x t) (g t)) + sopt t)
    (hcase : ∀ t < τ,
  g t ⬝ᵥ mhat t ≤ ε / (2 : ℝ) ∧ sopt t ≤ η * (β t * √(qinv (design lam φ x t) (g t))) ∨
    ∃ (fz : n → ℝ) (fy : n → ℝ),
      g t = fz - fy ∧
        fz ⬝ᵥ mhat t + β t * √(qinv (design lam φ x t) fz) + sopt t ≤ fy ⬝ᵥ mhat t + β t * √(qinv (design lam φ x t) fy))
    (hdict : ∀ t < τ,
  ∃ (α : X → ℝ) (q : X → ℝ),
    g t = ∑ y ∈ T t, α y • φ y - ∑ y ∈ T t, q y • φ y ∧
      ∑ y ∈ T t, |α y| ≤ κT ∧ (∀ (y : X), (0 : ℝ) ≤ q y) ∧ ∑ y ∈ T t, q y = (1 : ℝ))
    (hx : ∀ t < τ, x t ∈ T t)
    (hsel : ∀ t < τ, ∀ y ∈ T t, cdScore (design lam φ x t) φ cost (g t) y ≤ cdScore (design lam φ x t) φ cost (g t) (x t)) :
      ∑ t ∈ Finset.range τ, cost (x t) ≤
        (4 : ℝ) * (κT + (1 : ℝ)) ^ (2 : ℕ) * ((1 : ℝ) + η) ^ (2 : ℕ) * cmax * ((1 : ℝ) + Lsq / lam) * B ^ (2 : ℕ) /
            ε ^ (2 : ℕ) *
          Real.log ((design lam φ x τ).det / lam ^ Fintype.card n) :=
  @NewGrow.growing_cost n _ _ X _ lam hlam φ cost cmax Lsq ε B κT η hcost hcmax hφ hLsq hε hB hκ hη τ x T g mhat β sopt hβ hD hcase hdict hx hsel

/-- Companion to Theorem G.5 `thm:growing-finite-sample`: (a), with κ_T = 1 and η = 0 the constant is
16. Lean: `NewGrow.growing_cost_const` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_finite_sample_const :
      (4 : ℝ) * ((1 : ℝ) + (1 : ℝ)) ^ (2 : ℕ) * ((1 : ℝ) + (0 : ℝ)) ^ (2 : ℕ) = (16 : ℝ) :=
  @NewGrow.growing_cost_const

/-- Companion to Theorem G.5 `thm:growing-finite-sample`: (b) on the confidence event, for any anchor
and sound slack (with ε ≥ 0). Lean: `NewGrow.growing_prune_gap` (`JointRootCert/NewGrow.lean`). -/
theorem thm_growing_finite_sample_prune_gap
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {X : Type u_2}
    [Fintype X]
    {Vm : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive Vm lam)
    (hlam : (0 : ℝ) < lam)
    (θs : n → ℝ)
    (mhat : n → ℝ)
    {β : ℝ}
    (hcov : √((mhat - θs) ⬝ᵥ Vm.mulVec (mhat - θs)) ≤ β)
    (Φ : Set (n → ℝ))
    (xopt : n → ℝ)
    (hxopt : xopt ∈ Φ)
    (φ : X → n → ℝ)
    (T : Finset X)
    (ystar : X)
    (hy : ystar ∈ T)
    {Vstar : ℝ}
    {Δenv : ℝ}
    {δin : ℝ}
    {s : ℝ}
    {ε : ℝ}
    (hε : (0 : ℝ) ≤ ε)
    (hΔ : ∀ x ∈ Φ, x ⬝ᵥ θs ≤ Vstar - Δenv)
    (hin : φ ystar ⬝ᵥ θs = Vstar - δin)
    (hgap : (2 : ℝ) * β * √(qinv Vm (xopt - φ ystar)) + s ≤ Δenv - δin - ε) :
      (xopt - φ ystar) ⬝ᵥ mhat + β * √(qinv Vm (xopt - φ ystar)) + s ≤ ε ∧
        ∃ (p : X → ℝ),
          (∀ (y : X), (0 : ℝ) ≤ p y) ∧
            ∑ y ∈ T, p y = (1 : ℝ) ∧ (xopt - ∑ y ∈ T, p y • φ y) ⬝ᵥ mhat + β * √(qinv Vm (xopt - ∑ y ∈ T, p y • φ y)) + s ≤ ε :=
  @NewGrow.growing_prune_gap n _ _ X _ Vm lam hV hlam θs mhat β hcov Φ xopt hxopt φ T ystar hy Vstar Δenv δin s ε hε hΔ hin hgap

/-! ### `thm:joint-cost-complexity`: Proposition G.6 (Cost-normalized progress and its limitation) -/

/-- **Proposition G.6** `thm:joint-cost-complexity`: Cost-normalized progress and its limitation.

Manuscript: For the unit-noise stored precision update V⁺ = V + φ_x φ_xᵀ, define r_x =
‖φ_x‖²_{V⁻¹} / (1 + ‖φ_x‖²_{V⁻¹}). At a fixed checkpoint each contrast width decrease satisfies
Δw_stat(v | x) ≤ w_stat(v) r_x. Thus α_t^meas(x) ≤ (r_x / c_x) Σ_{v ∈ U_t^top} d_v w_stat(v), d_v
= (D̂_t^grow(v, T_t(b_t)) − ε)_+. For a single active challenger with positive deficit, if
measurement beats expansion and ρ_pred ≥ ρ > 0, then s_opt(v_t) ≤ c_{e,max} w_stat(v_t) / (ρ
c_{m,min}). This implication need not hold with multiple challengers.

Lean: `NewGrow.width_decrease_le` (`JointRootCert/NewGrow.lean`). As written. The main theorem is
the width bound; the companions are the aggregate inequality, the single-challenger implication
and two counterexamples with two challengers (in the second the active challenger is the strict
argmax of D̂, as in the algorithm). -/
theorem thm_joint_cost_complexity
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {Vm : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive Vm lam)
    (hlam : 0 < lam)
    {β : ℝ}
    (hβ : 0 ≤ β)
    (g : n → ℝ)
    (φx : n → ℝ) :
      NewGrow.dW Vm β g φx ≤ β * √(qinv Vm g) * (qinv Vm φx / (1 + qinv Vm φx)) :=
  @NewGrow.width_decrease_le n _ _ Vm lam hV hlam β hβ g φx

/-- Companion to Proposition G.6 `thm:joint-cost-complexity`: the aggregate inequality α^meas(x) ≤
(r_x / c_x) Σ_v d_v w_stat(v). Lean: `NewGrow.alphaMeas_le` (`JointRootCert/NewGrow.lean`). -/
theorem thm_joint_cost_complexity_alpha
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {ι : Type u_2}
    {Vm : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive Vm lam)
    (hlam : 0 < lam)
    {β : ℝ}
    (hβ : 0 ≤ β)
    (U : Finset ι)
    (d : ι → ℝ)
    (g : ι → n → ℝ)
    (hd : ∀ v ∈ U, 0 ≤ d v)
    {c : ℝ}
    (hc : 0 < c)
    (φx : n → ℝ) :
      NewGrow.alphaMeas Vm β U d g c φx ≤ qinv Vm φx / (1 + qinv Vm φx) / c * ∑ v ∈ U, d v * (β * √(qinv Vm (g v))) :=
  @NewGrow.alphaMeas_le n _ _ ι Vm lam hV hlam β hβ U d g hd c hc φx

/-- Companion to Proposition G.6 `thm:joint-cost-complexity`: the single-challenger implication s_opt
≤ c_{e,max} w_stat / (ρ c_{m,min}). Lean: `NewGrow.single_challenger`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_joint_cost_complexity_single
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {Vm : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive Vm lam)
    (hlam : 0 < lam)
    {β : ℝ}
    (hβ : 0 ≤ β)
    (g : n → ℝ)
    (φx : n → ℝ)
    {d : ℝ}
    {ρpred : ℝ}
    {ρ : ℝ}
    {s : ℝ}
    {ξv : ℝ}
    {cexp : ℝ}
    {cmeas : ℝ}
    {cemax : ℝ}
    {cmmin : ℝ}
    (hd : 0 < d)
    (hρ : 0 < ρ)
    (hρp : ρ ≤ ρpred)
    (hξ : 0 ≤ ξv)
    (hce : 0 < cexp)
    (hce' : cexp ≤ cemax)
    (hcm : 0 < cmmin)
    (hcm' : cmmin ≤ cmeas)
    (hbeat : ¬NewGrow.alphaMeas Vm β {()} (fun x => d) (fun x => g) cmeas φx < NewGrow.alphaExp d ρpred s ξv cexp) :
      s ≤ cemax * (β * √(qinv Vm g)) / (ρ * cmmin) :=
  @NewGrow.single_challenger n _ _ Vm lam hV hlam β hβ g φx d ρpred ρ s ξv cexp cmeas cemax cmmin hd hρ hρp hξ hce hce' hcm hcm' hbeat

/-- Companion to Proposition G.6 `thm:joint-cost-complexity`: the implication fails with two
challengers. Lean: `NewGrow.multi_challenger_counterexample` (`JointRootCert/NewGrow.lean`). -/
theorem thm_joint_cost_complexity_counterexample :
      ¬(NewGrow.alphaMeas (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) Finset.univ ![(1 : ℝ), (100 : ℝ)]
              ![(0 : Fin (1 : ℕ) → ℝ), fun (x : Fin (1 : ℕ)) => (1 : ℝ)] (1 : ℝ) fun (x : Fin (1 : ℕ)) => (1 : ℝ)) <
            NewGrow.alphaExp (1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) ∧
        ¬(1 : ℝ) ≤
            (1 : ℝ) * ((1 : ℝ) * √(qinv (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (0 : Fin (1 : ℕ) → ℝ))) /
              ((1 : ℝ) * (1 : ℝ)) :=
  @NewGrow.multi_challenger_counterexample

/-- Companion to Proposition G.6 `thm:joint-cost-complexity`: the implication fails with two
challengers even when the active challenger is the strict argmax of D̂. Lean:
`CloseGrow.multi_challenger_argmax_counterexample` (`JointRootCert/CloseGrow.lean`). -/
theorem thm_joint_cost_complexity_argmax_counterexample :
      CloseGrow.DhatVal (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) (fun (x : Fin (1 : ℕ)) => 0.9)
            (fun (x : Fin (1 : ℕ)) => (0 : ℝ)) (0 : ℝ) (1 : ℝ) =
          (1 : ℝ) ∧
        CloseGrow.DhatVal (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) (fun (x : Fin (1 : ℕ)) => 0.9)
              (fun (x : Fin (1 : ℕ)) => (-9 : ℝ)) (0 : ℝ) (0 : ℝ) =
            0.9 ∧
          ¬(NewGrow.alphaMeas (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) Finset.univ
                  ![max
                      (CloseGrow.DhatVal (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) (fun (x : Fin (1 : ℕ)) => 0.9)
                          (fun (x : Fin (1 : ℕ)) => (0 : ℝ)) (0 : ℝ) (1 : ℝ) -
                        (0 : ℝ))
                      (0 : ℝ),
                    max
                      (CloseGrow.DhatVal (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) (fun (x : Fin (1 : ℕ)) => 0.9)
                          (fun (x : Fin (1 : ℕ)) => (-9 : ℝ)) (0 : ℝ) (0 : ℝ) -
                        (0 : ℝ))
                      (0 : ℝ)]
                  ![fun (x : Fin (1 : ℕ)) => (0 : ℝ), fun (x : Fin (1 : ℕ)) => (-9 : ℝ)] (1 : ℝ) fun (x : Fin (1 : ℕ)) =>
                  (1 : ℝ)) <
                NewGrow.alphaExp
                  (max
                    (CloseGrow.DhatVal (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) (1 : ℝ) (fun (x : Fin (1 : ℕ)) => 0.9)
                        (fun (x : Fin (1 : ℕ)) => (0 : ℝ)) (0 : ℝ) (1 : ℝ) -
                      (0 : ℝ))
                    (0 : ℝ))
                  (1 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) ∧
            ¬(1 : ℝ) ≤
                (1 : ℝ) * ((1 : ℝ) * √(qinv (1 : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ) fun (x : Fin (1 : ℕ)) => (0 : ℝ))) /
                  ((1 : ℝ) * (1 : ℝ)) :=
  @CloseGrow.multi_challenger_argmax_counterexample

/-! ### `thm:discovery-lower-bound`: Theorem G.7 (Randomized oracle-access Ω(2^D) vs. O(1) discovery lower bound) -/

/-- **Theorem G.7** `thm:discovery-lower-bound`: Randomized oracle-access Ω(2^D) vs. O(1) discovery lower bound.

Manuscript: Fix a depth D ≥ 3, N = 2^D, ε ∈ (0, 0.075) and δ ∈ (0, 1/4). Consider the N + 1
implicit search DAG instances I_0, …, I_N under local expansion and σ-Gaussian measurement oracle
access: root actions a₁, a₂ share a canonical depth-D full binary subtree P_D with N hidden
leaves; a₁ also reaches a private terminal z_in with mean 0.80 and a₂ a private terminal z_out
with mean 0.10; in I_0 every leaf has mean 0.70, and in I_j leaf j has mean 0.95, the others 0.70.
(a) Every (ε, δ)-PAC randomized best-terminal algorithm must, on I_0, discover E[N_disc] ≥ (1 −
δ)2^D − δ leaves of P_D and execute E[N_exp] ≥ ((1 − δ)2^D − δ)/2 node expansions. (b) Action a₁
has true regret 0 on every instance; a root-certification policy cancels P_D without expanding a
node inside it and certifies a₁ in O(1) expansions and O(1 + σ² log(1/δ)) observations, by direct
valid comparisons of the private terminals.

Lean: `FinalGrow.main_growing_tree` (`JointRootCert/FinalGrow.lean`). The main theorem states (a)
and (b) on one object, the depth-D planted DAG `FinalGrow.treeGraph D` with the local oracle (a
hidden leaf is measurable only after its tree parent has been expanded; i.i.d. N(0, σ²)
measurement noise). It is slightly stronger than the text: any D ≥ 1, 0 ≤ ε < 0.075 and 0 < δ ≤ 4.
Policies are randomised through the sample point; the measurability of the output events, which
the manuscript does not mention, is a hypothesis. In (b) the policy is explicit
(`CloseGrow.certAlg`: expand the two root actions, measure z_in and z_out n times each, n = max(1,
⌈(3200/49) σ² log(4/δ)⌉)): 2 expansions, 2n ≤ 4 + (6400/49) σ² log(4/δ) measurements. On the
planted family r*(a₁) = 0 on every instance, so δ-soundness is automatic there; the companion
`_sound` proves δ-soundness for arbitrary private means. Other companions: (a) for an abstract
parent map and any noise law, with the expected-count form; r*(a₁) = 0; (b) on any planted-family
DAG; the explicit budget. -/
theorem thm_discovery_lower_bound
    {Ω : Type u_1}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    {D : ℕ}
    (hD : (0 : ℕ) < D)
    {R : Type u_2}
    (base : Ω →
  List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))) →
    NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D)) → R)
    (meas : Ω → List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))) → NewGrow.PTerm ((2 : ℕ) ^ D) → ℝ → R)
    (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ)
    {v : NNReal}
    (hv : v ≠ (0 : NNReal))
    (hind : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ (i : ℕ), ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal (0 : ℝ) v) P)
    (hval : ∀ (ω : Ω) (past : List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))))
  (z : NewGrow.PTerm ((2 : ℕ) ^ D)) (m : ℝ), val (meas ω past z m) = m + ξ past.length ω)
    {ε : ℝ}
    {δ : ℝ}
    (hε0 : (0 : ℝ) ≤ ε)
    (hε : ε < 75e-3)
    (hδ : (0 : ℝ) < δ)
    (hδ4 : δ ≤ (4 : ℝ)) :
      (∀ (j : Fin ((2 : ℕ) ^ D)),
          (FinalGrow.treeGraph D).edge (FinalGrow.treeParent hD j) (FinalGrow.tTerm (NewGrow.PTerm.leaf j)) ∧
            ∀ (u : FinalGrow.TreeV D),
              (FinalGrow.treeGraph D).edge u (FinalGrow.tTerm (NewGrow.PTerm.leaf j)) → u = FinalGrow.treeParent hD j) ∧
        (∀ (alg : Ω → List R → NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))),
            (P : Set Ω → ENNReal)
                  {ω : Ω |
                    ¬∃ (z : NewGrow.PTerm ((2 : ℕ) ^ D)),
                        ω ∈ NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0 (NewGrow.Query.stop z) ∧
                          (FinalGrow.treeGraph D).Zall.sup' (FinalGrow.tree_Zall D) (FinalGrow.treeMu NewGrow.mu0) - ε ≤
                            FinalGrow.treeMu NewGrow.mu0 (FinalGrow.tTerm z)} ≤
                ENNReal.ofReal δ →
              (∀ (j : Fin ((2 : ℕ) ^ D)),
                  (P : Set Ω → ENNReal)
                      {ω : Ω |
                        ¬∃ (z : NewGrow.PTerm ((2 : ℕ) ^ D)),
                            ω ∈ NewGrow.outEv (FinalGrow.treeParent hD) alg base meas (NewGrow.muJ j) (NewGrow.Query.stop z) ∧
                              (FinalGrow.treeGraph D).Zall.sup' (FinalGrow.tree_Zall D) (FinalGrow.treeMu (NewGrow.muJ j)) -
                                  ε ≤
                                FinalGrow.treeMu (NewGrow.muJ j) (FinalGrow.tTerm z)} ≤
                    ENNReal.ofReal δ) →
                (∀ (j : Fin ((2 : ℕ) ^ D)),
                    MeasurableSet
                      (NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                        (NewGrow.Query.stop (NewGrow.PTerm.leaf j)))) →
                  (∀ (j : Fin ((2 : ℕ) ^ D)),
                      MeasurableSet
                        (NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                          (NewGrow.Query.expand (FinalGrow.treeParent hD j)))) →
                    (↑((2 : ℕ) ^ D) : ℝ) * ((1 : ℝ) - δ) - δ ≤
                        ∑ j : Fin ((2 : ℕ) ^ D),
                          ((P : Set Ω → ENNReal)
                              (NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                                (NewGrow.Query.expand (FinalGrow.treeParent hD j)))).toReal ∧
                      ENNReal.ofReal ((↑((2 : ℕ) ^ D) : ℝ) * ((1 : ℝ) - δ) - δ) ≤
                        (2 : ENNReal) *
                          ∫⁻ (ω : Ω),
                            (↑(Finset.card
                                  (Finset.image (FinalGrow.treeParent hD)
                                    {j : Fin ((2 : ℕ) ^ D) |
                                      ω ∈
                                        NewGrow.outEv (FinalGrow.treeParent hD) alg base meas NewGrow.mu0
                                          (NewGrow.Query.expand (FinalGrow.treeParent hD j))})) :
                              ENNReal) ∂P) ∧
          (∀ (μ : NewGrow.PTerm ((2 : ℕ) ^ D) → ℝ),
              μ NewGrow.PTerm.zin = 0.80 →
                μ NewGrow.PTerm.zout = 0.10 →
                  P.real
                      {ω : Ω |
                        ¬(NewGrow.Issued NewGrow.Query.isStop
                              (NewGrow.plantedOracle (FinalGrow.treeParent hD) (base ω) (meas ω) μ)
                              (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40 : ℝ) ε)
                              (NewGrow.Query.stop NewGrow.PTerm.zin) ∧
                            NewGrow.trueRegret (FinalGrow.treeGraph D) (FinalGrow.treeMu μ) true (FinalGrow.tree_Zall D)
                                (FinalGrow.tree_Sstar D) ≤
                              ε)} ≤
                    δ) ∧
            (∀ (μ : NewGrow.PTerm ((2 : ℕ) ^ D) → ℝ),
                P.real
                    {ω : Ω |
                      NewGrow.Issued NewGrow.Query.isStop
                          (NewGrow.plantedOracle (FinalGrow.treeParent hD) (base ω) (meas ω) μ)
                          (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40 : ℝ) ε)
                          (NewGrow.Query.stop NewGrow.PTerm.zin) ∧
                        ε <
                          NewGrow.trueRegret (FinalGrow.treeGraph D) (FinalGrow.treeMu μ) true (FinalGrow.tree_Zall D)
                            (FinalGrow.tree_Sstar D)} ≤
                  δ) ∧
              (∀
                  (O :
                    List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))) →
                      NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D)) → R)
                  (k : ℕ),
                  NewGrow.queryAt O
                      (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40 : ℝ) ε) k ∈
                    ({NewGrow.Query.expand (Sum.inl true), NewGrow.Query.expand (Sum.inl false),
                      NewGrow.Query.measure NewGrow.PTerm.zin, NewGrow.Query.measure NewGrow.PTerm.zout,
                      NewGrow.Query.stop NewGrow.PTerm.zin, NewGrow.Query.stop NewGrow.PTerm.zout} :
                      Set (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))))) ∧
                (∀
                    (O :
                      List (NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D))) →
                        NewGrow.Query (FinalGrow.TreeV D) (NewGrow.PTerm ((2 : ℕ) ^ D)) → R),
                    (NewGrow.queryAt O
                        (CloseGrow.certAlg (Sum.inl true) (Sum.inl false) val (FinalGrow.plN (↑v : ℝ) δ) (7 / 40 : ℝ) ε)
                        ((2 : ℕ) + (2 : ℕ) * FinalGrow.plN (↑v : ℝ) δ)).isStop) ∧
                  (2 : ℝ) * (↑(FinalGrow.plN (↑v : ℝ) δ) : ℝ) ≤ (4 : ℝ) + (6400 / 49 : ℝ) * (↑v : ℝ) * Real.log ((4 : ℝ) / δ) :=
  @FinalGrow.main_growing_tree Ω _ P _ D hD R base meas val ξ v hv hind hlaw hval ε δ hε0 hε hδ hδ4

/-- Companion to Theorem G.7 `thm:discovery-lower-bound`: (a) for an abstract parent map and any
coupled noise law: Σ_j P(parent of leaf j expanded) ≥ N(1 − δ) − δ on I_0. Lean:
`NewGrow.discovery_lower_bound` (`JointRootCert/NewGrow.lean`). -/
theorem thm_discovery_lower_bound_a
    {N : ℕ}
    {Node : Type u_1}
    {R : Type u_2}
    {Ω : Type u_3}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (parent : Fin N → Node)
    (alg : Ω → List R → NewGrow.Query Node (NewGrow.PTerm N))
    (base : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.Query Node (NewGrow.PTerm N) → R)
    (meas : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.PTerm N → ℝ → R)
    {ε : ℝ}
    {δ : ℝ}
    (hε : ε < 75e-3)
    (hδ : 0 ≤ δ)
    (hpac0 : (P : Set Ω → ENNReal)
    {ω | ¬∃ z, ω ∈ NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.stop z) ∧ 0.80 - ε ≤ NewGrow.mu0 z} ≤
  ENNReal.ofReal δ)
    (hpacJ : ∀ (j : Fin N),
  (P : Set Ω → ENNReal)
      {ω |
        ¬∃ z,
            ω ∈ NewGrow.outEv parent alg base meas (NewGrow.muJ j) (NewGrow.Query.stop z) ∧
              0.95 - ε ≤ NewGrow.muJ j z} ≤
    ENNReal.ofReal δ)
    (hmeas : ∀ (j : Fin N),
  MeasurableSet (NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.stop (NewGrow.PTerm.leaf j)))) :
      (↑N : ℝ) * (1 - δ) - δ ≤
        ∑ j, ((P : Set Ω → ENNReal) (NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.expand (parent j)))).toReal :=
  @NewGrow.discovery_lower_bound N Node R Ω _ P _ parent alg base meas ε δ hε hδ hpac0 hpacJ hmeas

/-- Companion to Theorem G.7 `thm:discovery-lower-bound`: (a), expected numbers of discovered leaves
and of expansions when each node exposes at most two hidden leaves. Lean:
`NewGrow.discovery_expected` (`JointRootCert/NewGrow.lean`). -/
theorem thm_discovery_lower_bound_expected
    {N : ℕ}
    {Node : Type u_1}
    {R : Type u_2}
    {Ω : Type u_3}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (parent : Fin N → Node)
    (alg : Ω → List R → NewGrow.Query Node (NewGrow.PTerm N))
    (base : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.Query Node (NewGrow.PTerm N) → R)
    (meas : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.PTerm N → ℝ → R)
    {ε : ℝ}
    {δ : ℝ}
    (hε : ε < 75e-3)
    (hδ : 0 ≤ δ)
    (hpac0 : (P : Set Ω → ENNReal)
    {ω | ¬∃ z, ω ∈ NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.stop z) ∧ 0.80 - ε ≤ NewGrow.mu0 z} ≤
  ENNReal.ofReal δ)
    (hpacJ : ∀ (j : Fin N),
  (P : Set Ω → ENNReal)
      {ω |
        ¬∃ z,
            ω ∈ NewGrow.outEv parent alg base meas (NewGrow.muJ j) (NewGrow.Query.stop z) ∧
              0.95 - ε ≤ NewGrow.muJ j z} ≤
    ENNReal.ofReal δ)
    (hmeas : ∀ (j : Fin N),
  MeasurableSet (NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.stop (NewGrow.PTerm.leaf j))))
    (hmeasE : ∀ (j : Fin N), MeasurableSet (NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.expand (parent j))))
    (hfib : ∀ (v : Node), Finset.card {j | parent j = v} ≤ 2) :
      ENNReal.ofReal ((↑N : ℝ) * (1 - δ) - δ) ≤
          ∫⁻ (ω : Ω),
            (↑(Finset.card {j | ω ∈ NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.expand (parent j))}) :
              ENNReal) ∂P ∧
        ENNReal.ofReal ((↑N : ℝ) * (1 - δ) - δ) ≤
          2 *
            ∫⁻ (ω : Ω),
              (↑(Finset.card
                    (Finset.image parent
                      {j | ω ∈ NewGrow.outEv parent alg base meas NewGrow.mu0 (NewGrow.Query.expand (parent j))})) :
                ENNReal) ∂P :=
  @NewGrow.discovery_expected N Node R Ω _ P _ parent alg base meas ε δ hε hδ hpac0 hpacJ hmeas hmeasE hfib

/-- Companion to Theorem G.7 `thm:discovery-lower-bound`: (b), r*(a₁) = 0 on every instance of the
family. Lean: `NewGrow.planted_regret_zero` (`JointRootCert/NewGrow.lean`). -/
theorem thm_discovery_lower_bound_regret_zero
    {N : ℕ}
    (j : Fin N) :
      (∀ (z : NewGrow.PTerm N), NewGrow.mu0 z ≤ NewGrow.mu0 (NewGrow.PTerm.zin : NewGrow.PTerm N)) ∧
        ∀ (z : NewGrow.PTerm N), NewGrow.muJ j z ≤ NewGrow.muJ j (NewGrow.PTerm.leaf j) :=
  @NewGrow.planted_regret_zero N j

/-- Companion to Theorem G.7 `thm:discovery-lower-bound`: (b) on any planted-family DAG: the policy
`certAlg` makes 2 expansions and 2n measurements and certifies a₁ with probability at least 1 − δ.
Lean: `CloseGrow.planted_root_certification` (`JointRootCert/CloseGrow.lean`). -/
theorem thm_discovery_lower_bound_certification
    {N : ℕ}
    {Node : Type u_1}
    {R : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {V : Type u_4}
    [Fintype V]
    (G : NewGrow.Implicit V Bool)
    (zinV : V)
    (zoutV : V)
    (p : V)
    (h1 : ∀ (u : V), G.edge (G.act true) u ↔ u = zinV ∨ u = p)
    (h2 : ∀ (u : V), G.edge (G.act false) u ↔ u = zoutV ∨ u = p)
    (hat : G.act true ∉ G.term)
    (haf : G.act false ∉ G.term)
    (hzin : zinV ∈ G.term)
    (hleaf : ∀ (u : V), ¬G.edge zoutV u)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar true).Nonempty)
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (parent : Fin N → Node)
    (a1 : Node)
    (a2 : Node)
    (base : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.Query Node (NewGrow.PTerm N) → R)
    (meas : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.PTerm N → ℝ → R)
    (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ)
    {v : NNReal}
    (hv : v ≠ 0)
    (hind : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ (i : ℕ), ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 v) P)
    (hval : ∀ (ω : Ω) (past : List (NewGrow.Query Node (NewGrow.PTerm N))) (z : NewGrow.PTerm N) (m : ℝ),
  val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ}
    (hn : 1 ≤ n)
    {ε : ℝ}
    {δ : ℝ}
    (hε : 0 ≤ ε)
    (hδ : 0 < δ)
    (hsize : 3200 / 49 * (↑v : ℝ) * Real.log (4 / δ) ≤ (↑n : ℝ))
    (μ : NewGrow.PTerm N → ℝ)
    (hin : μ NewGrow.PTerm.zin = 0.80)
    (hout : μ NewGrow.PTerm.zout = 0.10)
    (μV : V → ℝ)
    (hVin : μV zinV = μ NewGrow.PTerm.zin)
    (hVout : μV zoutV = μ NewGrow.PTerm.zout) :
      P.real
          {ω |
            ¬(NewGrow.Issued NewGrow.Query.isStop (NewGrow.plantedOracle parent (base ω) (meas ω) μ)
                  (CloseGrow.certAlg a1 a2 val n (7 / 40) ε) (NewGrow.Query.stop NewGrow.PTerm.zin) ∧
                NewGrow.trueRegret G μV true hZ hS ≤ ε)} ≤
        δ :=
  @CloseGrow.planted_root_certification N Node R Ω m0 V _ G zinV zoutV p h1 h2 hat haf hzin hleaf hroot hZ hS P _ parent a1 a2 base meas val ξ v hv hind hlaw hval n hn ε δ hε hδ hsize μ hin hout μV hVin hVout

/-- Companion to Theorem G.7 `thm:discovery-lower-bound`: (b), the explicit sample size n and 2n ≤ 4 +
(6400/49) σ² log(4/δ). Lean: `CloseGrow.planted_budget` (`JointRootCert/CloseGrow.lean`). -/
theorem thm_discovery_lower_bound_budget
    {v : ℝ}
    {δ : ℝ}
    (hv : 0 ≤ v)
    (hδ : 0 < δ)
    (hδ4 : δ ≤ 4) :
      1 ≤ max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊ ∧
        3200 / 49 * v * Real.log (4 / δ) ≤ (↑(max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊) : ℝ) ∧
          2 * (↑(max 1 ⌈3200 / 49 * v * Real.log (4 / δ)⌉₊) : ℝ) ≤ 4 + 6400 / 49 * v * Real.log (4 / δ) :=
  @CloseGrow.planted_budget v δ hv hδ hδ4

/-- Companion to Theorem G.7 `thm:discovery-lower-bound`: (b), δ-soundness of the certifying stop of
`certAlg` for arbitrary private means. Lean: `FinalGrow.certAlg_sound_regret`
(`JointRootCert/FinalGrow.lean`). -/
theorem thm_discovery_lower_bound_sound
    {N : ℕ}
    {Node : Type u_1}
    {R : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {V : Type u_4}
    [Fintype V]
    (G : NewGrow.Implicit V Bool)
    (zinV : V)
    (zoutV : V)
    (p : V)
    (h1 : ∀ (u : V), G.edge (G.act true) u ↔ u = zinV ∨ u = p)
    (h2 : ∀ (u : V), G.edge (G.act false) u ↔ u = zoutV ∨ u = p)
    (hat : G.act true ∉ G.term)
    (haf : G.act false ∉ G.term)
    (hzin : zinV ∈ G.term)
    (hleaf : ∀ (u : V), ¬G.edge zoutV u)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar true).Nonempty)
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (parent : Fin N → Node)
    (a1 : Node)
    (a2 : Node)
    (base : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.Query Node (NewGrow.PTerm N) → R)
    (meas : Ω → List (NewGrow.Query Node (NewGrow.PTerm N)) → NewGrow.PTerm N → ℝ → R)
    (val : R → ℝ)
    (ξ : ℕ → Ω → ℝ)
    {v : NNReal}
    (hv : v ≠ 0)
    (hind : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ (i : ℕ), ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 v) P)
    (hval : ∀ (ω : Ω) (past : List (NewGrow.Query Node (NewGrow.PTerm N))) (z : NewGrow.PTerm N) (m : ℝ),
  val (meas ω past z m) = m + ξ past.length ω)
    {n : ℕ}
    (hn : 1 ≤ n)
    {r : ℝ}
    {ε : ℝ}
    {δ : ℝ}
    (hr : 0 ≤ r)
    (hε : 0 ≤ ε)
    (hδ : 4 * Real.exp (-((↑n : ℝ) * r ^ 2 / (2 * (↑v : ℝ)))) ≤ δ)
    (μ : NewGrow.PTerm N → ℝ)
    (μV : V → ℝ)
    (hVin : μV zinV = μ NewGrow.PTerm.zin)
    (hVout : μV zoutV = μ NewGrow.PTerm.zout) :
      P.real
          {ω |
            NewGrow.Issued NewGrow.Query.isStop (NewGrow.plantedOracle parent (base ω) (meas ω) μ)
                (CloseGrow.certAlg a1 a2 val n r ε) (NewGrow.Query.stop NewGrow.PTerm.zin) ∧
              ε < NewGrow.trueRegret G μV true hZ hS} ≤
        δ :=
  @FinalGrow.certAlg_sound_regret N Node R Ω m0 V _ G zinV zoutV p h1 h2 hat haf hzin hleaf hroot hZ hS P _ parent a1 a2 base meas val ξ v hv hind hlaw hval n hn r ε δ hr hε hδ μ μV hVin hVout

/-! ### `thm:joint-lower-bound`: Theorem G.9 (Censored hybrid KL discovery lower bound and exact randomized vs. certified gap) -/

/-- **Theorem G.9** `thm:joint-lower-bound`: Censored hybrid KL discovery lower bound and exact randomized vs. certified gap.

Manuscript: Let ω = (G*, θ*) be an implicit-DAG environment with unique ε-optimal root action a*,
δ ∈ (0, 1/2), and L_δ(h) := kl(1 − δ − h, δ) for 0 ≤ h < 1 − 2δ and 0 for h ≥ 1 − 2δ (convex,
nonincreasing). (a) Let π be any randomized uniformly δ-correct algorithm on a class containing ω,
ω′ an alternative in which a* is not ε-optimal, and B_{ω′} a structural boundary: a set of
expansion queries such that, before a query of B_{ω′} is selected, ω and ω′ have identical
structural replies and legal-query sets along every shared history. With h_{ω′} the probability
under ω that π selects a query of B_{ω′} before stopping and K_{ω′} = Σ_x E_ω[N_x^pre] KL(P_{ω,x}
‖ P_{ω′,x}) the expected pre-boundary measurement KL: K_{ω′} ≥ L_δ(h_{ω′}) and h_{ω′} +
√(K_{ω′}/2) ≥ 1 − 2δ. In particular the expected total cost of every uniformly δ-correct
randomized policy is at least the value of the convex occupancy program over expansion
probabilities e_v ∈ [0,1] and expected counts n_x ≥ 0, subject to e_v ≤ Σ_{u ∈ C} e_u for all cuts
C and Σ_x n_x KL(P_{ω,x} ‖ P_{ω′,x}) ≥ L_δ(Σ_{v ∈ B_{ω′}} e_v) for all ω′. For pure structural
alternatives h_{ω′} ≥ 1 − 2δ, and the factor 1 − 2δ is sharp (on two completions differing at a
single expansion of cost c, skipping the expansion with probability 2δ and guessing uniformly is
δ-correct at expected cost (1 − 2δ)c). (b) A policy that must output a sound structural
certificate pays the full structural cost C_exp(G_τ) on every stopping trajectory. On the M = 2^d
noisy address-box family an interleaved policy certifies in O(d log(d/δ)) measurements and 1
expansion, whereas every uniformly δ-correct discovery-first policy pays expected expansion cost
at least M(1 − 2δ) on the all-zero instance.

Lean: `FinalJLB.censored_hybrid_kl_general` (`JointRootCert/FinalJLB.lean`). The main theorem is
the inequality of (a) for arbitrary observation laws (`FinalJLB.Policy`, `FinalJLB.Env`, censored
process `censProc`): K and the KL divergences are in [0, ∞] (Mathlib’s `klDiv`), with no absolute
continuity or integrability assumption; the Pinsker clause is stated for every finite real bound
of K. δ-correctness enters as P_ω(stop with a*) ≥ 1 − δ and P_{ω′}(stop with a*) ≤ δ. One real
restriction: the Lean boundary must contain every node whose structural reply differs between ω
and ω′ (the manuscript allows a boundary depending on the history), and structural replies depend
on the node only. “Cuts” are used in the manuscript without definition; the definition formalised
(`FinalJLB.RespectsCuts`) is: for a pair (v, C), almost surely v expanded implies some u ∈ C
expanded. Companions: the occupancy lower bound (real-valued under finite expected counts, and in
[0, ∞] without); Gaussian and Bernoulli special cases; convexity and monotonicity of L_δ; the
sharpness example; (b) full structural cost on a certified path; (b) both bounds on the
address-box family in one theorem, with the interleaved policy, its budget and the discovery-first
lower bound separately. -/
theorem thm_joint_lower_bound
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {E : Type u_3}
    [MeasurableSpace E]
    {Sd : Type u_4}
    [MeasurableSpace Sd]
    {A : Type u_5}
    (π : FinalJLB.Policy Vx X E Sd A)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (ω : FinalJLB.Env Vx X E)
    (ω' : FinalJLB.Env Vx X E)
    (B : Finset Vx)
    (hB : ∀ v ∉ B, ω.reply v = ω'.reply v)
    (astar : A)
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (FinalJLB.probOut π ν ω astar).toReal)
    (hcorr' : (FinalJLB.probOut π ν ω' astar).toReal ≤ δ) :
      ENNReal.ofReal (NewGrow.Ldelta δ (FinalJLB.hitProb π ν ω B).toReal) ≤
          ⨆ n, InformationTheory.klDiv (GenKL.law (π.censProc B) ν ω.arm n) (GenKL.law (π.censProc B) ν ω'.arm n) ∧
        ⨆ n, InformationTheory.klDiv (GenKL.law (π.censProc B) ν ω.arm n) (GenKL.law (π.censProc B) ν ω'.arm n) ≤
            FinalJLB.Kpre π ν ω ω' B ∧
          FinalJLB.Kpre π ν ω ω' B ≤ ∑ x, FinalJLB.measCount π ν ω x * InformationTheory.klDiv (ω.obs x) (ω'.obs x) ∧
            ∀ (K : ℝ),
              0 ≤ K → FinalJLB.Kpre π ν ω ω' B ≤ ENNReal.ofReal K → 1 - 2 * δ ≤ (FinalJLB.hitProb π ν ω B).toReal + √(K / 2) :=
  @FinalJLB.censored_hybrid_kl_general Vx X _ _ E _ Sd _ A π ν _ ω ω' B hB astar δ hδ0 hδ hcorr hcorr'

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (a), the expected total cost of any δ-correct
policy is at least the value of the occupancy program (finite expected counts). Lean:
`FinalJLB.joint_lower_bound_a` (`JointRootCert/FinalJLB.lean`). -/
theorem thm_joint_lower_bound_occupancy
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {E : Type u_3}
    [MeasurableSpace E]
    {Sd : Type u_4}
    [MeasurableSpace Sd]
    {A : Type u_5}
    (π : FinalJLB.Policy Vx X E Sd A)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (ω : FinalJLB.Env Vx X E)
    {Alt : Type u_6}
    [Countable A]
    (cexp : Vx → ℝ)
    (cmeas : X → ℝ)
    (hce : ∀ (v : Vx), 0 ≤ cexp v)
    (hcm : ∀ (x : X), 0 ≤ cmeas x)
    (alt : Alt → FinalJLB.Env Vx X E)
    (Bd : Alt → Finset Vx)
    (cuts : Set (Vx × Finset Vx))
    (astar : A)
    (Opt : Alt → Set A)
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hB : ∀ (a : Alt), ∀ v ∉ Bd a, ω.reply v = (alt a).reply v)
    (hcuts : FinalJLB.RespectsCuts π ν ω cuts)
    (hω : FinalJLB.CorrectAt π ν ω δ {astar})
    (halt : ∀ (a : Alt), FinalJLB.CorrectAt π ν (alt a) δ (Opt a))
    (hnopt : ∀ (a : Alt), astar ∉ Opt a)
    (hfin : ∀ (x : X), FinalJLB.measCount π ν ω x ≠ ⊤) :
      FinalJLB.occValue cexp cmeas δ ω alt Bd cuts ≤
        ∑ v, cexp v * (FinalJLB.expProb π ν ω v).toReal + ∑ x, cmeas x * (FinalJLB.measCount π ν ω x).toReal :=
  @FinalJLB.joint_lower_bound_a Vx X _ _ E _ Sd _ A π ν _ ω Alt _ cexp cmeas hce hcm alt Bd cuts astar Opt δ hδ0 hδ hB hcuts hω halt hnopt hfin

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (a), the occupancy lower bound in [0, ∞] without
the finiteness hypothesis, for positive measurement costs. Lean:
`FinalJLB.joint_lower_bound_a_ennreal` (`JointRootCert/FinalJLB.lean`). -/
theorem thm_joint_lower_bound_occupancy_ennreal
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {E : Type u_3}
    [MeasurableSpace E]
    {Sd : Type u_4}
    [MeasurableSpace Sd]
    {A : Type u_5}
    (π : FinalJLB.Policy Vx X E Sd A)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (ω : FinalJLB.Env Vx X E)
    {Alt : Type u_6}
    [Countable A]
    (cexp : Vx → ℝ)
    (cmeas : X → ℝ)
    (hce : ∀ (v : Vx), 0 ≤ cexp v)
    (hcm : ∀ (x : X), 0 < cmeas x)
    (alt : Alt → FinalJLB.Env Vx X E)
    (Bd : Alt → Finset Vx)
    (cuts : Set (Vx × Finset Vx))
    (astar : A)
    (Opt : Alt → Set A)
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hB : ∀ (a : Alt), ∀ v ∉ Bd a, ω.reply v = (alt a).reply v)
    (hcuts : FinalJLB.RespectsCuts π ν ω cuts)
    (hω : FinalJLB.CorrectAt π ν ω δ {astar})
    (halt : ∀ (a : Alt), FinalJLB.CorrectAt π ν (alt a) δ (Opt a))
    (hnopt : ∀ (a : Alt), astar ∉ Opt a) :
      ENNReal.ofReal (FinalJLB.occValue cexp cmeas δ ω alt Bd cuts) ≤
        ∑ v, ENNReal.ofReal (cexp v) * FinalJLB.expProb π ν ω v + ∑ x, ENNReal.ofReal (cmeas x) * FinalJLB.measCount π ν ω x :=
  @FinalJLB.joint_lower_bound_a_ennreal Vx X _ _ E _ Sd _ A π ν _ ω Alt _ cexp cmeas hce hcm alt Bd cuts astar Opt δ hδ0 hδ hB hcuts hω halt hnopt

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (a) for Gaussian terminal laws: K = Σ_x
E[N_x^pre] (m_x − m′_x)² / (2 v_x). Lean: `FinalJLB.censored_hybrid_kl_gaussian`
(`JointRootCert/FinalJLB.lean`). -/
theorem thm_joint_lower_bound_gaussian
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    {A : Type u_4}
    (π : FinalJLB.Policy Vx X ℝ Sd A)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (ω : FinalJLB.Env Vx X ℝ)
    (ω' : FinalJLB.Env Vx X ℝ)
    (B : Finset Vx)
    (hB : ∀ v ∉ B, ω.reply v = ω'.reply v)
    (astar : A)
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (FinalJLB.probOut π ν ω astar).toReal)
    (hcorr' : (FinalJLB.probOut π ν ω' astar).toReal ≤ δ)
    {m : X → ℝ}
    {m' : X → ℝ}
    {v : X → ℝ}
    (hv : ∀ (x : X), 0 < v x)
    (hobs : ∀ (x : X), ω.obs x = ProbabilityTheory.gaussianReal (m x) (v x).toNNReal)
    (hobs' : ∀ (x : X), ω'.obs x = ProbabilityTheory.gaussianReal (m' x) (v x).toNNReal)
    (hN : ∀ (x : X), FinalJLB.preCount π ν ω B x ≠ ⊤) :
      NewGrow.Ldelta δ (FinalJLB.hitProb π ν ω B).toReal ≤
          ∑ x, (FinalJLB.preCount π ν ω B x).toReal * ((m x - m' x) ^ 2 / (2 * v x)) ∧
        1 - 2 * δ ≤
          (FinalJLB.hitProb π ν ω B).toReal +
            √((∑ x, (FinalJLB.preCount π ν ω B x).toReal * ((m x - m' x) ^ 2 / (2 * v x))) / 2) :=
  @FinalJLB.censored_hybrid_kl_gaussian Vx X _ _ Sd _ A π ν _ ω ω' B hB astar δ hδ0 hδ hcorr hcorr' m m' v hv hobs hobs' hN

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (a) for Bernoulli terminal laws. Lean:
`FinalJLB.censored_hybrid_kl_bernoulli` (`JointRootCert/FinalJLB.lean`). -/
theorem thm_joint_lower_bound_bernoulli
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    {A : Type u_4}
    (π : FinalJLB.Policy Vx X Bool Sd A)
    (ν : MeasureTheory.Measure Sd)
    [MeasureTheory.IsProbabilityMeasure ν]
    (ω : FinalJLB.Env Vx X Bool)
    (ω' : FinalJLB.Env Vx X Bool)
    (B : Finset Vx)
    (hB : ∀ v ∉ B, ω.reply v = ω'.reply v)
    (astar : A)
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (hcorr : 1 - δ ≤ (FinalJLB.probOut π ν ω astar).toReal)
    (hcorr' : (FinalJLB.probOut π ν ω' astar).toReal ≤ δ)
    {μ : X → ℝ}
    {lam : X → ℝ}
    (hμ : ∀ (x : X), 0 ≤ μ x ∧ μ x ≤ 1)
    (hlam : ∀ (x : X), 0 < lam x ∧ lam x < 1)
    (hobs : ∀ (x : X), ω.obs x = GenKL.bernB (μ x))
    (hobs' : ∀ (x : X), ω'.obs x = GenKL.bernB (lam x))
    (hN : ∀ (x : X), FinalJLB.preCount π ν ω B x ≠ ⊤) :
      NewGrow.Ldelta δ (FinalJLB.hitProb π ν ω B).toReal ≤ ∑ x, (FinalJLB.preCount π ν ω B x).toReal * bkl (μ x) (lam x) ∧
        1 - 2 * δ ≤ (FinalJLB.hitProb π ν ω B).toReal + √((∑ x, (FinalJLB.preCount π ν ω B x).toReal * bkl (μ x) (lam x)) / 2) :=
  @FinalJLB.censored_hybrid_kl_bernoulli Vx X _ _ Sd _ A π ν _ ω ω' B hB astar δ hδ0 hδ hcorr hcorr' μ lam hμ hlam hobs hobs' hN

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: the barrier L_δ is convex on [0, ∞). Lean:
`CloseGrow.Ldelta_convexOn` (`JointRootCert/CloseGrow.lean`). -/
theorem thm_joint_lower_bound_barrier_convex
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) :
      ConvexOn ℝ (Set.Ici 0) (NewGrow.Ldelta δ) :=
  @CloseGrow.Ldelta_convexOn δ hδ0 hδ

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: the barrier L_δ is nonincreasing. Lean:
`NewGrow.Ldelta_antitone` (`JointRootCert/NewGrow.lean`). -/
theorem thm_joint_lower_bound_barrier_antitone
    {δ : ℝ}
    {h : ℝ}
    {h' : ℝ}
    (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2)
    (h0 : 0 ≤ h)
    (hh : h ≤ h') :
      NewGrow.Ldelta δ h' ≤ NewGrow.Ldelta δ h :=
  @NewGrow.Ldelta_antitone δ h h' hδ0 hδ h0 hh

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (a), sharpness of 1 − 2δ: the skip-and-guess
policy is δ-correct and selects the boundary query with probability exactly 1 − 2δ. Lean:
`CloseGrow.sharp_policy` (`JointRootCert/CloseGrow.lean`). -/
theorem thm_joint_lower_bound_sharp
    {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2)
    (b : Bool) :
      MeasureTheory.IsProbabilityMeasure (CloseGrow.sharpP δ) ∧
        (CloseGrow.sharpP δ : Set (Fin 3) → ENNReal)
              {ω |
                ¬NewGrow.Issued CloseGrow.SQ.isStop (CloseGrow.sharpOracle b) (CloseGrow.sharpAlg ω) (CloseGrow.SQ.stop b)} =
            ENNReal.ofReal δ ∧
          (CloseGrow.sharpP δ : Set (Fin 3) → ENNReal)
                {ω |
                  NewGrow.Issued CloseGrow.SQ.isStop (CloseGrow.sharpOracle !b) (CloseGrow.sharpAlg ω)
                    (CloseGrow.SQ.stop b)} =
              ENNReal.ofReal δ ∧
            (CloseGrow.sharpP δ : Set (Fin 3) → ENNReal)
                  {ω |
                    ∃ c,
                      c = CloseGrow.SQ.expand ∧
                        NewGrow.Issued CloseGrow.SQ.isStop (CloseGrow.sharpOracle b) (CloseGrow.sharpAlg ω) c} =
                ENNReal.ofReal (1 - 2 * δ) ∧
              (∀ (c : ℝ),
                  ((CloseGrow.sharpP δ : Set (Fin 3) → ENNReal)
                          {ω |
                            ∃ q,
                              q = CloseGrow.SQ.expand ∧
                                NewGrow.Issued CloseGrow.SQ.isStop (CloseGrow.sharpOracle b) (CloseGrow.sharpAlg ω)
                                  q}).toReal *
                      c =
                    (1 - 2 * δ) * c) ∧
                (CloseGrow.sharpP δ : Set (Fin 3) → ENNReal)
                    {ω |
                      NewGrow.Issued CloseGrow.SQ.isStop (CloseGrow.sharpOracle b) (CloseGrow.sharpAlg ω)
                          (CloseGrow.SQ.stop b) ∧
                        ¬NewGrow.Issued CloseGrow.SQ.isStop (CloseGrow.sharpOracle b) (CloseGrow.sharpAlg ω)
                            CloseGrow.SQ.expand} =
                  ENNReal.ofReal δ :=
  @CloseGrow.sharp_policy δ hδ0 hδ b

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (b), along any history the expansion cost paid
is at least C_exp of the set of expanded nodes. Lean: `FinalJLB.certified_pays_full`
(`JointRootCert/FinalJLB.lean`). -/
theorem thm_joint_lower_bound_certified
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    {A : Type u_4}
    {E : Type u_5}
    [MeasurableSpace E]
    (π : FinalJLB.Policy Vx X E Sd A)
    (cexp : Vx → ℝ)
    (hce : ∀ (v : Vx), 0 ≤ cexp v)
    (s : Sd)
    (h : List E) :
      ∑ v with 0 < GenKL.cntPull π.toProc (Sum.inl v) s h, cexp v ≤
        ∑ v, cexp v * (↑(GenKL.cntPull π.toProc (Sum.inl v) s h) : ℝ) :=
  @FinalJLB.certified_pays_full Vx X _ _ Sd _ A E _ π cexp hce s h

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (b), a path whose expanded set belongs to a
family of certifying prefixes each of cost at least c pays at least c. Lean:
`FinalJLB.certified_pays_min` (`JointRootCert/FinalJLB.lean`). -/
theorem thm_joint_lower_bound_certified_min
    {Vx : Type u_1}
    {X : Type u_2}
    [Fintype Vx]
    [Fintype X]
    {Sd : Type u_3}
    [MeasurableSpace Sd]
    {A : Type u_4}
    {E : Type u_5}
    [MeasurableSpace E]
    (π : FinalJLB.Policy Vx X E Sd A)
    (cexp : Vx → ℝ)
    (hce : ∀ (v : Vx), (0 : ℝ) ≤ cexp v)
    (cert : Set (Finset Vx))
    {c : ℝ}
    (hmin : ∀ G ∈ cert, c ≤ ∑ v ∈ G, cexp v)
    (s : Sd)
    (h : List E)
    (hcert : ({v : Vx | (0 : ℕ) < GenKL.cntPull π.toProc (Sum.inl v) s h} : Finset Vx) ∈ cert) :
      c ≤ ∑ v : Vx, cexp v * (↑(GenKL.cntPull π.toProc (Sum.inl v) s h) : ℝ) :=
  @FinalJLB.certified_pays_min Vx X _ _ Sd _ A E _ π cexp hce cert c hmin s h hcert

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (b), both bounds on the address-box family:
discovery-first policies expand at least 2^d(1 − 2δ) boxes in expectation, the interleaved policy
is δ-correct with one expansion and O(d log(d/δ)) measurements. Lean:
`FinalGrow.joint_lower_bound_addressBox` (`JointRootCert/FinalGrow.lean`). -/
theorem thm_joint_lower_bound_address_box
    {Ω : Type u_1}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ)
    {v : NNReal}
    (hv : v ≠ 0)
    (hind : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ (i : ℕ), ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 v) P)
    {d : ℕ}
    (hd : 1 ≤ d)
    {δ : ℝ}
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
      (∀ (alg : Ω → List ℝ → CloseGrow.ABQ d),
          (∀ (j : Fin d → Bool) (ω : Ω) (i : Fin d → Bool),
              NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) j fun x => false) (alg ω)
                  (CloseGrow.ABQ.expand i) →
                NewGrow.Issued (fun q => q.isStop ∨ q.isMeas) (CloseGrow.abOracle (fun t => ξ t ω) j fun x => false) (alg ω)
                  (CloseGrow.ABQ.expand i)) →
            (∀ (i : Fin d → Bool),
                (P : Set Ω → ENNReal)
                    {ω |
                      ¬NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) i fun x => false) (alg ω)
                          (CloseGrow.ABQ.stop false)} ≤
                  ENNReal.ofReal δ) →
              (∀ (i : Fin d → Bool),
                  (P : Set Ω → ENNReal)
                      {ω |
                        NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) i fun i' => decide (i' = i))
                          (alg ω) (CloseGrow.ABQ.stop false)} ≤
                    ENNReal.ofReal δ) →
                ∀ (j : Fin d → Bool),
                  2 ^ d * (1 - 2 * δ) ≤
                    ∑ i,
                      ((P : Set Ω → ENNReal)
                          {ω |
                            NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) j fun x => false) (alg ω)
                              (CloseGrow.ABQ.expand i)}).toReal) ∧
        (∀ (i : Fin d → Bool),
            (P : Set Ω → ENNReal)
                {ω |
                  ¬NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) i fun x => false)
                      (CloseGrow.abAlg d (FinalGrow.abN d (↑v : ℝ) δ)) (CloseGrow.ABQ.stop false)} ≤
              ENNReal.ofReal δ) ∧
          (∀ (i : Fin d → Bool),
              (P : Set Ω → ENNReal)
                  {ω |
                    NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) i fun i' => decide (i' = i))
                      (CloseGrow.abAlg d (FinalGrow.abN d (↑v : ℝ) δ)) (CloseGrow.ABQ.stop false)} ≤
                ENNReal.ofReal δ) ∧
            (∀ (O : List (CloseGrow.ABQ d) → CloseGrow.ABQ d → ℝ) (i : Fin d → Bool),
                NewGrow.Issued CloseGrow.ABQ.isStop O (CloseGrow.abAlg d (FinalGrow.abN d (↑v : ℝ) δ))
                    (CloseGrow.ABQ.expand i) →
                  i = CloseGrow.abHat O (FinalGrow.abN d (↑v : ℝ) δ)) ∧
              (∀ (O : List (CloseGrow.ABQ d) → CloseGrow.ABQ d → ℝ) (t : ℕ),
                  (NewGrow.queryAt O (CloseGrow.abAlg d (FinalGrow.abN d (↑v : ℝ) δ)) t).isMeas →
                    t < FinalGrow.abN d (↑v : ℝ) δ * d) ∧
                (↑(d * FinalGrow.abN d (↑v : ℝ) δ) : ℝ) ≤ (↑d : ℝ) * (2 + 8 * (↑v : ℝ) * Real.log (2 * (↑d : ℝ) / δ)) :=
  @FinalGrow.joint_lower_bound_addressBox Ω _ P _ ξ v hv hind hlaw d hd δ hδ hδ1

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (b), the interleaved policy `abAlg` on an
instance with arbitrary box contents. Lean: `CloseGrow.address_box_interleaved`
(`JointRootCert/CloseGrow.lean`). -/
theorem thm_joint_lower_bound_interleaved
    {d : ℕ}
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ)
    {v : NNReal}
    (hv : v ≠ 0)
    (hind : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ (i : ℕ), ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 v) P)
    {n : ℕ}
    (hn : 1 ≤ n)
    {δ : ℝ}
    (hδ : 2 * (↑d : ℝ) * Real.exp (-((↑n : ℝ) * (1 / 2) ^ 2 / (2 * (↑v : ℝ)))) ≤ δ)
    (j : Fin d → Bool)
    (box : (Fin d → Bool) → Bool) :
      P.real
          {ω |
            ¬(NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) j box) (CloseGrow.abAlg d n)
                  (CloseGrow.ABQ.stop (box j)) ∧
                NewGrow.queryAt (CloseGrow.abOracle (fun t => ξ t ω) j box) (CloseGrow.abAlg d n) (n * d) =
                    CloseGrow.ABQ.expand j ∧
                  ∀ (i : Fin d → Bool),
                    NewGrow.Issued CloseGrow.ABQ.isStop (CloseGrow.abOracle (fun t => ξ t ω) j box) (CloseGrow.abAlg d n)
                        (CloseGrow.ABQ.expand i) →
                      i = j)} ≤
        δ :=
  @CloseGrow.address_box_interleaved d Ω m0 P _ ξ v hv hind hlaw n hn δ hδ j box

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (b), the explicit sample size of the interleaved
policy: d·n ≤ d(2 + 8σ² log(2d/δ)). Lean: `CloseGrow.address_budget`
(`JointRootCert/CloseGrow.lean`). -/
theorem thm_joint_lower_bound_interleaved_budget
    {d : ℕ}
    (hd : 1 ≤ d)
    {v : ℝ}
    {δ : ℝ}
    (hv : 0 < v)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
      2 * (↑d : ℝ) * Real.exp (-((↑(max 1 ⌈8 * v * Real.log (2 * (↑d : ℝ) / δ)⌉₊) : ℝ) * (1 / 2) ^ 2 / (2 * v))) ≤ δ ∧
        (↑(d * max 1 ⌈8 * v * Real.log (2 * (↑d : ℝ) / δ)⌉₊) : ℝ) ≤ (↑d : ℝ) * (2 + 8 * v * Real.log (2 * (↑d : ℝ) / δ)) :=
  @CloseGrow.address_budget d hd v δ hv hδ hδ1

/-- Companion to Theorem G.9 `thm:joint-lower-bound`: (b), the discovery-first lower bound M(1 − 2δ)
for an abstract address-box oracle family. Lean: `NewGrow.address_box_discovery_first`
(`JointRootCert/NewGrow.lean`). -/
theorem thm_joint_lower_bound_discovery_first
    {Q : Type u_1}
    {R : Type u_2}
    {Ω : Type u_3}
    [MeasurableSpace Ω]
    {ι : Type u_4}
    [Fintype ι]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (isStop : Q → Prop)
    (isMeas : Q → Prop)
    (expand : ι → Q)
    (O : ι → Ω → List Q → Q → R)
    (O' : ι → Ω → List Q → Q → R)
    (alg : Ω → List R → Q)
    (ans0 : Q)
    (haddr : ∀ (i j : ι) (ω : Ω) (past : List Q) (q : Q), ¬isMeas q → O i ω past q = O j ω past q)
    (hflip : ∀ (i : ι) (ω : Ω) (past : List Q) (q : Q), O i ω past q ≠ O' i ω past q → ∃ b ∈ past, b = expand i)
    (hfirst : ∀ (j : ι) (ω : Ω) (i : ι),
  NewGrow.Issued isStop (O j ω) (alg ω) (expand i) →
    NewGrow.Issued (fun q => isStop q ∨ isMeas q) (O j ω) (alg ω) (expand i))
    {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hcorr : ∀ (i : ι), (P : Set Ω → ENNReal) {ω | ¬NewGrow.Issued isStop (O i ω) (alg ω) ans0} ≤ ENNReal.ofReal δ)
    (hcorr' : ∀ (i : ι), (P : Set Ω → ENNReal) {ω | NewGrow.Issued isStop (O' i ω) (alg ω) ans0} ≤ ENNReal.ofReal δ)
    (j : ι) :
      (↑(Fintype.card ι) : ℝ) * (1 - 2 * δ) ≤
        ∑ i, ((P : Set Ω → ENNReal) {ω | NewGrow.Issued isStop (O j ω) (alg ω) (expand i)}).toReal :=
  @NewGrow.address_box_discovery_first Q R Ω _ ι _ P _ isStop isMeas expand O O' alg ans0 haddr hflip hfirst δ hδ hcorr hcorr' j

/-! ### `prop:hybrid-growing-safety`: Proposition G.10 (Anytime validity of the hybrid structural–statistical certifier) -/

/-- **Proposition G.10** `prop:hybrid-growing-safety`: Anytime validity of the hybrid structural–statistical certifier.

Manuscript: Under σ-Gaussian noise and payoffs bounded by U_max: (a) whenever the true residual
satisfies |δ*(z)| ≤ ξ̄_work globally, the hybrid bound R_t^hyb(a) := min(R̂_t^grow(a),
R_t^{EB+lin}(a)) is anytime-valid with probability at least 1 − δ, the false-alarm probability of
the residual detector is at most δ, and materialized terminals tighten at the
misspecification-free O(1/√N_z) rate even when ξ̄_work √t is large; (b) whenever misspecification
is detected online, switching to the per-terminal empirical-Bernstein + global-U_max frontier
bound remains anytime-valid at level 1 − δ/4 with no linear-model assumption.

Lean: `FinalHybrid.hybrid_anytime_valid` (`JointRootCert/FinalHybrid.lean`). Proved in corrected
form. (1) The manuscript never defines R^{EB+lin}. The definition formalised
(`FinalHybrid.REBlin`, read from the code `run_hybrid_growing_campaign`): with per-terminal limits
l^EB, u^EB and linear limits l^lin(y) = φ(y)ᵀθ̂ − β‖φ(y)‖_{V⁻¹} − ξ̄(y), u^lin(v) = xopt(v)ᵀθ̂ +
β‖xopt(v)‖_{V⁻¹} + s_t(v) + ξ̄(v), put ū(v) = min(u^EB(v), u^lin(v)) for outside terminals and
min(U_max, u^lin(v)) for outside frontier nodes, l̲(y) = max(l^EB(y), l^lin(y)) for inside
terminals; then R^{EB+lin}(a) = [max_{v outside} ū(v) − max_{y ∈ T_t(a)} l̲(y)]_+ (0 if there is
no outside sink) and R^hyb = min(R̂^grow, R^{EB+lin}). (2) The per-terminal interval proved is an
anytime sub-Gaussian mixture interval, not empirical Bernstein: an empirical-Bernstein bound needs
bounded observations and cannot hold under Gaussian noise; the code’s interval (the minimum of a
sub-Gaussian and an empirical-Bernstein radius) is not the one proved. (3) The rate claim
O(1/√N_z) is false for any anytime-valid interval (the correct order is √(log N_z / N_z)); no rate
is proved. Model: predictable adaptive sampling; noise N(0, σ²) independent of the past; ‖θ*‖ ≤
B_θ; |μ*(z)| ≤ U_max (two-sided); terminals have no outgoing edges; thresholds q_t with P(χ²_t >
q_t) ≤ 3δ/(2π²t²). The main theorem is (a): with probability at least 1 − δ, at all times neither
detector fires and the hybrid and fallback bounds are valid; the failure budget is δ/2 (ellipsoid)
+ δ/4 (intervals) + δ/4 (χ² envelope). Companions: the explicit Laurent–Massart threshold; the
three events; (a) as a statement about one adaptive run; (b); joint satisfiability of the
hypotheses (degenerate on the search side). -/
theorem prop_hybrid_growing_safety
    {Ω : Type u_1}
    {V : Type u_2}
    {A : Type u_3}
    [Fintype V]
    {n : Type u_4}
    [Fintype n]
    [DecidableEq n]
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    (c : FinalHybrid.Params)
    (hσ : 0 < c.σ)
    (hlam : 0 < c.lam)
    (hδ : 0 < c.δ)
    (hB : 0 ≤ c.B)
    (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0)
    {η : ℕ → Ω → ℝ}
    {x : ℕ → Ω → V}
    (hx : ∀ (s : ℕ) (z : V), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) s] {ω | x s ω = z})
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hlaw : ∀ (s : ℕ), MeasureTheory.Measure.map (η s) μP = ProbabilityTheory.gaussianReal 0 (c.σ ^ 2).toNNReal)
    (hind : ∀ (s : ℕ), ProbabilityTheory.Indep (MeasurableSpace.comap (η s) inferInstance) ((↑ℱ : ℕ → MeasurableSpace Ω) s) μP)
    (G : NewGrow.Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (φ : V → n → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ (z : V), |δs z| ≤ c.ξw)
    (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax)
    (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1)
    (q : ℕ → ℝ)
    (hq : ∀ (t : ℕ),
  1 ≤ t →
    (chiSqMeasure t : Set ℝ → ENNReal) (Set.Ioi (q t)) ≤ ENNReal.ofReal (3 * c.δ / (2 * Real.pi ^ 2 * (↑t : ℝ) ^ 2))) :
      (μP : Set Ω → ENNReal)
          {ω |
            ∃ t,
              FinalHybrid.AlarmChi c φ q x (FinalHybrid.obs μ x η) t ω ∨
                FinalHybrid.AlarmDisj c G φ w x (FinalHybrid.obs μ x η) t ω ∨
                  FinalHybrid.HybFail c G φ δs μ w x (FinalHybrid.obs μ x η) t ω ∨
                    FinalHybrid.FbFail c G μ w x (FinalHybrid.obs μ x η) t ω} ≤
        ENNReal.ofReal c.δ :=
  @FinalHybrid.hybrid_anytime_valid Ω V A _ n _ _ m0 μP _ ℱ c hσ hlam hδ hB hξ hv0 η x hx hη hlaw hind G hroot hleaf φ θs hθ δs μ hμ hδs hU w hw hw1 q hq

/-- Companion to Proposition G.10 `prop:hybrid-growing-safety`: (a) with the explicit Laurent–Massart
threshold q_t = t + 2√(t u_t) + 2u_t, u_t = log(2π²t²/(3δ)); no quantile hypothesis. Lean:
`FinalHybrid.hybrid_anytime_valid_explicit` (`JointRootCert/FinalHybrid.lean`). -/
theorem prop_hybrid_growing_safety_explicit
    {Ω : Type u_1}
    {V : Type u_2}
    {A : Type u_3}
    [Fintype V]
    {n : Type u_4}
    [Fintype n]
    [DecidableEq n]
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    (c : FinalHybrid.Params)
    (hσ : 0 < c.σ)
    (hlam : 0 < c.lam)
    (hδ : 0 < c.δ)
    (hδ1 : c.δ ≤ 1)
    (hB : 0 ≤ c.B)
    (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0)
    {η : ℕ → Ω → ℝ}
    {x : ℕ → Ω → V}
    (hx : ∀ (s : ℕ) (z : V), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) s] {ω | x s ω = z})
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hlaw : ∀ (s : ℕ), MeasureTheory.Measure.map (η s) μP = ProbabilityTheory.gaussianReal 0 (c.σ ^ 2).toNNReal)
    (hind : ∀ (s : ℕ), ProbabilityTheory.Indep (MeasurableSpace.comap (η s) inferInstance) ((↑ℱ : ℕ → MeasurableSpace Ω) s) μP)
    (G : NewGrow.Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (φ : V → n → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ (z : V), |δs z| ≤ c.ξw)
    (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax)
    (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) :
      (μP : Set Ω → ENNReal)
          {ω |
            ∃ t,
              FinalHybrid.AlarmChi c φ (FinalHybrid.lmQuantile c.δ) x (FinalHybrid.obs μ x η) t ω ∨
                FinalHybrid.AlarmDisj c G φ w x (FinalHybrid.obs μ x η) t ω ∨
                  FinalHybrid.HybFail c G φ δs μ w x (FinalHybrid.obs μ x η) t ω ∨
                    FinalHybrid.FbFail c G μ w x (FinalHybrid.obs μ x η) t ω} ≤
        ENNReal.ofReal c.δ :=
  @FinalHybrid.hybrid_anytime_valid_explicit Ω V A _ n _ _ m0 μP _ ℱ c hσ hlam hδ hδ1 hB hξ hv0 η x hx hη hlaw hind G hroot hleaf φ θs hθ δs μ hμ hδs hU w hw hw1

/-- Companion to Proposition G.10 `prop:hybrid-growing-safety`: the three failure events (ellipsoid,
per-terminal intervals, χ² envelope) have probabilities at most δ/2, δ/4, δ/4. Lean:
`FinalHybrid.three_events` (`JointRootCert/FinalHybrid.lean`). -/
theorem prop_hybrid_growing_safety_events
    {Ω : Type u_1}
    {V : Type u_2}
    {A : Type u_3}
    [Fintype V]
    {n : Type u_4}
    [Fintype n]
    [DecidableEq n]
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    (c : FinalHybrid.Params)
    (hσ : 0 < c.σ)
    (hlam : 0 < c.lam)
    (hδ : 0 < c.δ)
    (hB : 0 ≤ c.B)
    (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0)
    {η : ℕ → Ω → ℝ}
    {x : ℕ → Ω → V}
    (hx : ∀ (s : ℕ) (z : V), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) s] {ω | x s ω = z})
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hlaw : ∀ (s : ℕ), MeasureTheory.Measure.map (η s) μP = ProbabilityTheory.gaussianReal 0 (c.σ ^ 2).toNNReal)
    (hind : ∀ (s : ℕ), ProbabilityTheory.Indep (MeasurableSpace.comap (η s) inferInstance) ((↑ℱ : ℕ → MeasurableSpace Ω) s) μP)
    (G : NewGrow.Implicit V A)
    (φ : V → n → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ (z : V), |δs z| ≤ c.ξw)
    (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax)
    (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1)
    (q : ℕ → ℝ)
    (hq : ∀ (t : ℕ),
  1 ≤ t →
    (chiSqMeasure t : Set ℝ → ENNReal) (Set.Ioi (q t)) ≤ ENNReal.ofReal (3 * c.δ / (2 * Real.pi ^ 2 * (↑t : ℝ) ^ 2))) :
      (μP : Set Ω → ENNReal) (FinalHybrid.Elin c φ θs μ x η) ≤ ENNReal.ofReal (c.δ / 2) ∧
        (μP : Set Ω → ENNReal) (FinalHybrid.Eeb c G μ w x η) ≤ ENNReal.ofReal (c.δ / 4) ∧
          (μP : Set Ω → ENNReal) (FinalHybrid.Echi c q η) ≤ ENNReal.ofReal (c.δ / 4) :=
  @FinalHybrid.three_events Ω V A _ n _ _ m0 μP _ ℱ c hσ hlam hδ hB hξ hv0 η x hx hη hlaw hind G φ θs hθ δs μ hμ hδs hU w hw hw1 q hq

/-- Companion to Proposition G.10 `prop:hybrid-growing-safety`: (a) for an adaptive run with random
prefix-DAGs: r*(a) ≤ min(R̂^grow, R^{EB+lin}) at all times and no alarm, with probability at least
1 − δ. Lean: `FinalHybrid.hybrid_valid_discharged` (`JointRootCert/FinalHybrid.lean`). -/
theorem prop_hybrid_growing_safety_discharged
    {Ω : Type u_1}
    {V : Type u_2}
    {A : Type u_3}
    [Fintype V]
    {n : Type u_4}
    [Fintype n]
    [DecidableEq n]
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    (c : FinalHybrid.Params)
    (hσ : 0 < c.σ)
    (hlam : 0 < c.lam)
    (hδ : 0 < c.δ)
    (hB : 0 ≤ c.B)
    (hξ : 0 ≤ c.ξw)
    (hv0 : 0 < c.v0)
    {η : ℕ → Ω → ℝ}
    {x : ℕ → Ω → V}
    (hx : ∀ (s : ℕ) (z : V), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) s] {ω | x s ω = z})
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hlaw : ∀ (s : ℕ), MeasureTheory.Measure.map (η s) μP = ProbabilityTheory.gaussianReal 0 (c.σ ^ 2).toNNReal)
    (hind : ∀ (s : ℕ), ProbabilityTheory.Indep (MeasurableSpace.comap (η s) inferInstance) ((↑ℱ : ℕ → MeasurableSpace Ω) s) μP)
    (G : NewGrow.Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (φ : V → n → ℝ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ c.B ^ 2)
    (δs : V → ℝ)
    (μ : V → ℝ)
    (hμ : ∀ (z : V), μ z = φ z ⬝ᵥ θs + δs z)
    (hδs : ∀ (z : V), |δs z| ≤ c.ξw)
    (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax)
    (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1)
    (q : ℕ → ℝ)
    (hq : ∀ (t : ℕ),
  1 ≤ t →
    (chiSqMeasure t : Set ℝ → ENNReal) (Set.Ioi (q t)) ≤ ENNReal.ofReal (3 * c.δ / (2 * Real.pi ^ 2 * (↑t : ℝ) ^ 2)))
    (a : A)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty)
    (Pf : ℕ → Ω → NewGrow.Prefix G)
    (Φ : ℕ → Ω → V → Set (n → ℝ))
    (ξ : ℕ → Ω → V → ℝ)
    (hsound : ∀ (t : ℕ) (ω : Ω) (v : V), (Pf t ω).sink v → ∀ z ∈ G.Zof v, φ z ∈ Φ t ω v ∧ |δs z| ≤ ξ t ω v)
    (hT : ∀ (t : ℕ) (ω : Ω), ((Pf t ω).Ta a).Nonempty)
    (xopt : ℕ → Ω → V → n → ℝ)
    (sl : ℕ → Ω → V → ℝ)
    (hslack : ∀ (t : ℕ) (ω : Ω),
  FinalHybrid.SlackSound (Pf t ω) a (Φ t ω) (FinalHybrid.thetaHat c.lam φ x (FinalHybrid.obs μ x η) t ω)
    (FinalHybrid.Vt c.lam φ x t ω) (FinalHybrid.betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) (xopt t ω) (sl t ω))
    (Rgrow : ℕ → Ω → ℝ)
    (hRg : ∀ (t : ℕ) (ω : Ω),
  0 ≤ Rgrow t ω ∧
    NewGrow.GrowCert (Pf t ω) φ (Φ t ω) (ξ t ω) (FinalHybrid.thetaHat c.lam φ x (FinalHybrid.obs μ x η) t ω)
      (FinalHybrid.Vt c.lam φ x t ω) (FinalHybrid.betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) a (Rgrow t ω)) :
      (μP : Set Ω → ENNReal)
          {ω |
            ∃ t,
              min (Rgrow t ω)
                    (FinalHybrid.REBlin (Pf t ω) a (hT t ω) c.Umax
                      (fun z => FinalHybrid.uEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (FinalHybrid.obs μ x η) z t ω)
                      (fun z => FinalHybrid.lEB c.σ c.v0 c.Umax (fun z => c.δ / 4 * w z) x (FinalHybrid.obs μ x η) z t ω)
                      (FinalHybrid.thetaHat c.lam φ x (FinalHybrid.obs μ x η) t ω) (FinalHybrid.Vt c.lam φ x t ω)
                      (FinalHybrid.betaRob c.σ c.lam (c.δ / 2) c.B c.ξw φ x t ω) (ξ t ω) φ (xopt t ω) (sl t ω)) <
                  NewGrow.trueRegret G μ a hZ hS ∨
                FinalHybrid.AlarmChi c φ q x (FinalHybrid.obs μ x η) t ω ∨
                  FinalHybrid.AlarmDisj c G φ w x (FinalHybrid.obs μ x η) t ω} ≤
        ENNReal.ofReal c.δ :=
  @FinalHybrid.hybrid_valid_discharged Ω V A _ n _ _ m0 μP _ ℱ c hσ hlam hδ hB hξ hv0 η x hx hη hlaw hind G hroot hleaf φ θs hθ δs μ hμ hδs hU w hw hw1 q hq a hZ hS Pf Φ ξ hsound hT xopt sl hslack Rgrow hRg

/-- Companion to Proposition G.10 `prop:hybrid-growing-safety`: (b): with no linear model, the
per-terminal-interval + U_max frontier bound is valid at all times with probability at least 1 −
δ/4 (anytime sub-Gaussian intervals). Lean: `FinalHybrid.fallback_anytime_valid`
(`JointRootCert/FinalHybrid.lean`). -/
theorem prop_hybrid_growing_safety_fallback
    {Ω : Type u_1}
    {V : Type u_2}
    {A : Type u_3}
    [Fintype V]
    {m0 : MeasurableSpace Ω}
    {μP : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μP]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    (c : FinalHybrid.Params)
    (hσ : 0 < c.σ)
    (hδ : 0 < c.δ)
    (hv0 : 0 < c.v0)
    {η : ℕ → Ω → ℝ}
    {x : ℕ → Ω → V}
    (hx : ∀ (s : ℕ) (z : V), MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) s] {ω | x s ω = z})
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hsub : ∀ (s : ℕ), CondSubG μP ((↑ℱ : ℕ → MeasurableSpace Ω) s) (η s) c.σ)
    (G : NewGrow.Implicit V A)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (μ : V → ℝ)
    (hU : ∀ z ∈ G.term, |μ z| ≤ c.Umax)
    (w : V → ℝ)
    (hw : ∀ z ∈ G.term, 0 < w z)
    (hw1 : ∑ z ∈ G.Zall, w z ≤ 1) :
      (μP : Set Ω → ENNReal) {ω | ∃ t, FinalHybrid.FbFail c G μ w x (FinalHybrid.obs μ x η) t ω} ≤ ENNReal.ofReal (c.δ / 4) :=
  @FinalHybrid.fallback_anytime_valid Ω V A _ m0 μP _ ℱ c hσ hδ hv0 η x hx hη hsub G hroot hleaf μ hU w hw hw1

/-- Companion to Proposition G.10 `prop:hybrid-growing-safety`: the hypotheses of the explicit form of
(a) are jointly satisfiable (i.i.d. Gaussian noise tape, one-terminal DAG). Lean:
`FinalHybrid.hybrid_instance` (`JointRootCert/FinalHybrid.lean`). -/
theorem prop_hybrid_growing_safety_instance :
      (GaussTrack.gP : Set (ℕ → ℝ) → ENNReal)
          {ω : ℕ → ℝ |
            ∃ (t : ℕ),
              FinalHybrid.AlarmChi FinalHybrid.cI (fun (x x_1 : Unit) => (0 : ℝ)) (FinalHybrid.lmQuantile FinalHybrid.cI.δ)
                  (fun (x : ℕ) (x_1 : ℕ → ℝ) => ())
                  (FinalHybrid.obs (fun (x : Unit) => (0 : ℝ)) (fun (x : ℕ) (x_1 : ℕ → ℝ) => ()) fun (s : ℕ) (ω : ℕ → ℝ) =>
                    ω s)
                  t ω ∨
                FinalHybrid.AlarmDisj FinalHybrid.cI FinalHybrid.trivG (fun (x x_1 : Unit) => (0 : ℝ))
                    (fun (x : Unit) => (1 : ℝ)) (fun (x : ℕ) (x_1 : ℕ → ℝ) => ())
                    (FinalHybrid.obs (fun (x : Unit) => (0 : ℝ)) (fun (x : ℕ) (x_1 : ℕ → ℝ) => ()) fun (s : ℕ) (ω : ℕ → ℝ) =>
                      ω s)
                    t ω ∨
                  FinalHybrid.HybFail FinalHybrid.cI FinalHybrid.trivG (fun (x x_1 : Unit) => (0 : ℝ))
                      (fun (x : Unit) => (0 : ℝ)) (fun (x : Unit) => (0 : ℝ)) (fun (x : Unit) => (1 : ℝ))
                      (fun (x : ℕ) (x_1 : ℕ → ℝ) => ())
                      (FinalHybrid.obs (fun (x : Unit) => (0 : ℝ)) (fun (x : ℕ) (x_1 : ℕ → ℝ) => ())
                        fun (s : ℕ) (ω : ℕ → ℝ) => ω s)
                      t ω ∨
                    FinalHybrid.FbFail FinalHybrid.cI FinalHybrid.trivG (fun (x : Unit) => (0 : ℝ))
                      (fun (x : Unit) => (1 : ℝ)) (fun (x : ℕ) (x_1 : ℕ → ℝ) => ())
                      (FinalHybrid.obs (fun (x : Unit) => (0 : ℝ)) (fun (x : ℕ) (x_1 : ℕ → ℝ) => ())
                        fun (s : ℕ) (ω : ℕ → ℝ) => ω s)
                      t ω} ≤
        ENNReal.ofReal FinalHybrid.cI.δ :=
  @FinalHybrid.hybrid_instance

/-! ### `prop:growing-scope`: Proposition G.11 (Scope boundaries of growing-DAG root certification) -/

/-- **Proposition G.11** `prop:growing-scope`: Scope boundaries of growing-DAG root certification.

Manuscript: (a) On single-agent all-MAX search DAGs lacking a low-dimensional feature model, any
deterministic subtree upper bound U_det(v) ≥ max_{z ∈ Z*(v)} μ*(z) defines a valid d = 0 scalar
envelope (Φ̂(v) = {0}, ξ̄(v) = U_det(v)), and Theorem `thm:growing-cancellation`(a) remains sound.
(b) In two-player MIN–MAX games outside-support cancellation fails: for root actions a₁ →
MIN{z_in, z_trap}, a₂ → MIN{z_in, z_safe} with μ*(z_in) = 0.9, μ*(z_safe) = 0.8, μ*(z_trap) = 0.1,
the all-MAX outside-support regret is R^MAX(a₁) = [0.8 − max(0.9, 0.1)]_+ = 0, falsely certifying
a₁, whereas V(a₁) = 0.1, V(a₂) = 0.8 and the true minimax regret is 0.7.

Lean: `NewGrow.scope_scalar_envelope` (`JointRootCert/NewGrow.lean`). Clause (a) is proved in
corrected form. As printed it is false: the literal d = 0 envelope with ξ̄ = U_det is sound in the
sense of the definition only if |μ*(z)| ≤ U_det(v), not merely μ*(z) ≤ U_det(v) (counterexample:
a₁ → y with μ(y) = −1, a₂ → z with μ(z) = −0.5, U_det ≡ 0). The main theorem is the literal
envelope under the two-sided hypothesis (for example μ* ≥ 0); the companion `_interval` keeps the
one-sided hypothesis of the text and proves the certificate against the exact values of the
materialised inside terminals. Clause (b) is as written. -/
theorem prop_growing_scope
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    (P : NewGrow.Prefix G)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (μ : V → ℝ)
    (Udet : V → ℝ)
    (hU : ∀ (v : V), P.sink v → ∀ z ∈ G.Zof v, |μ z| ≤ Udet v)
    (a : A)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty) :
      (↑(NewGrow.trueRegret G μ a hZ hS) : EReal) ≤
        NewGrow.growRegret P (fun x x_1 => 0) {()} (fun x => ()) (fun x => {()}) Udet a :=
  @NewGrow.scope_scalar_envelope V A _ G P hroot μ Udet hU a hZ hS

/-- Companion to Proposition G.11 `prop:growing-scope`: (a) with the one-sided hypothesis of the text:
r*(a) ≤ [max_{v outside} U_det(v) − max_{y ∈ T_t(a)} μ*(y)]_+. Lean:
`NewGrow.scope_scalar_interval` (`JointRootCert/NewGrow.lean`). -/
theorem prop_growing_scope_interval
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    (P : NewGrow.Prefix G)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (μ : V → ℝ)
    (Udet : V → ℝ)
    (a : A)
    (hU : ∀ v ∈ P.O a, ∀ z ∈ G.Zof v, μ z ≤ Udet v)
    (hZ : G.Zall.Nonempty)
    (hS : (G.Sstar a).Nonempty)
    (hT : (P.Ta a).Nonempty) :
      NewGrow.trueRegret G μ a hZ hS ≤ max 0 (sSup ((fun v => Udet v - (P.Ta a).sup' hT μ) '' (↑(P.O a) : Set V))) :=
  @NewGrow.scope_scalar_interval V A _ G P hroot μ Udet a hU hZ hS hT

/-- Companion to Proposition G.11 `prop:growing-scope`: clause (b), the MIN–MAX counterexample. Lean:
`NewGrow.minmax_counterexample` (`JointRootCert/NewGrow.lean`). -/
theorem prop_growing_scope_minmax :
      max 0 (NewGrow.mmMu 2 - max (NewGrow.mmMu 0) (NewGrow.mmMu 1)) = 0 ∧
        min (NewGrow.mmMu 0) (NewGrow.mmMu 1) = 0.1 ∧
          min (NewGrow.mmMu 0) (NewGrow.mmMu 2) = 0.8 ∧
            max (min (NewGrow.mmMu 0) (NewGrow.mmMu 1)) (min (NewGrow.mmMu 0) (NewGrow.mmMu 2)) -
                min (NewGrow.mmMu 0) (NewGrow.mmMu 1) =
              0.7 :=
  @NewGrow.minmax_counterexample

/-! ### `thm:lipschitz-impossibility`: Theorem G.12 (Local Lipschitz residual propagation and matching impossibility phase transition) -/

/-- **Theorem G.12** `thm:lipschitz-impossibility`: Local Lipschitz residual propagation and matching impossibility phase transition.

Manuscript: Consider an implicit growing search DAG with terminal metric d and payoffs μ*(z) =
φ(z)ᵀθ* + b(z), ‖θ*‖₂ ≤ S, |b(z)| ≤ ξ̄. (a) Suppose |b(z) − b(y)| ≤ L d(z, y) for a known
Lipschitz constant L. Maintain anytime-valid per-terminal intervals [ℓ_μ(y), u_μ(y)] on the
observed terminals O_t by discovery-order error spending δ_k = (δ/2)/(k(k+1)), together with the
intersected parameter set E_t^safe at level δ/2. Then with probability at least 1 − δ, for all t,
every unvisited terminal or frontier node v with centre c_v and subtree metric radius r_d(v)
satisfies sup_{z ∈ Z*(v)} μ*(z) ≤ min_{y ∈ O_t} (u_μ(y) + sup_{θ ∈ E_t^safe, φ ∈ Φ̂(v)} (φ −
φ(y))ᵀθ + L(d(c_v, y) + r_d(v))). Consequently suboptimal outside regions need at most
O(N(Z_bad(ε), cε/(L + S L_φ))) anchor measurements and expansions. (b) If nothing restricts b
across N candidate outside leaves (any single unexpanded leaf may host a spike b(j) > Δ_lin + ε),
then every uniformly δ-correct algorithm must discover E_0[N_disc] ≥ N(1 − 2δ) candidate leaves on
the zero-residual base instance.

Lean: `CloseST.lipschitz_propagation_whp` (`JointRootCert/CloseST.lean`). The main theorem is the
probability statement of (a); `Hs t ω v y` is any upper bound of the support term sup_{θ ∈ E, φ ∈
Φ̂(v)} (φ − φ(y))ᵀθ, and the interval and parameter-set failure probabilities are hypotheses (the
spending is indexed from k = 0). Not formalised: the covering-number sentence of (a), which is not
a precise statement (unspecified constant c, no algorithm). Clause (b) is proved in corrected form
(`_spike`): it needs the hypothesis that a* is the unique ε-optimal action on the base instance,
which the manuscript has only through the cited theorem; without it the claim is false (a second
action owning all candidate leaves, with Δ_lin = 0, is always ε-optimal, so a policy that always
outputs it is correct with zero discoveries). The spike family is modelled with terminals `Z0 ⊕
Fin N` and an oracle whose replies on two instances agree until a leaf on which they differ has
been discovered. Other companions: (a) on the coverage event; the error budget; the coupling; the
abstract coupling form of (b). -/
theorem thm_lipschitz_impossibility
    {Ω : Type u_1}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {Zt : Type u_2}
    {n : Type u_3}
    {Vn : Type u_4}
    [PseudoMetricSpace Zt]
    [Fintype n]
    (φ : Zt → n → ℝ)
    (θ : n → ℝ)
    (b : Zt → ℝ)
    {L : ℝ}
    {δ : ℝ}
    (hL : 0 ≤ L)
    (hδ : 0 ≤ δ)
    (hLip : ∀ (z y : Zt), |b z - b y| ≤ L * dist z y)
    (Obs : ℕ → Ω → Finset Zt)
    (ord : Ω → Zt → ℕ)
    (u : ℕ → Ω → Zt → ℝ)
    (E : ℕ → Ω → Set (n → ℝ))
    (hCI : ∀ (k : ℕ),
  (P : Set Ω → ENNReal) {ω | ∃ t, ∃ y ∈ Obs t ω, ord ω y = k ∧ u t ω y < φ y ⬝ᵥ θ + b y} ≤
    ENNReal.ofReal (δ / 2 / (((↑k : ℝ) + 1) * ((↑k : ℝ) + 2))))
    (hPar : (P : Set Ω → ENNReal) {ω | ∃ t, θ ∉ E t ω} ≤ ENNReal.ofReal (δ / 2))
    (Zv : Vn → Set Zt)
    (cv : Vn → Zt)
    (rd : Vn → ℝ)
    (hrd : ∀ (v : Vn), ∀ z ∈ Zv v, dist z (cv v) ≤ rd v)
    (Φhat : Vn → Set (n → ℝ))
    (hΦ : ∀ (v : Vn), ∀ z ∈ Zv v, φ z ∈ Φhat v)
    (Hs : ℕ → Ω → Vn → Zt → ℝ)
    (hH : ∀ (t : ℕ) (ω : Ω) (v : Vn), ∀ y ∈ Obs t ω, ∀ θ' ∈ E t ω, ∀ φ' ∈ Φhat v, (φ' - φ y) ⬝ᵥ θ' ≤ Hs t ω v y) :
      (P : Set Ω → ENNReal)
          {ω |
            ¬∀ (t : ℕ) (v : Vn) (hne : (Obs t ω).Nonempty),
                ∀ z ∈ Zv v, φ z ⬝ᵥ θ + b z ≤ (Obs t ω).inf' hne fun y => u t ω y + Hs t ω v y + L * (dist (cv v) y + rd v)} ≤
        ENNReal.ofReal δ :=
  @CloseST.lipschitz_propagation_whp Ω _ P Zt n Vn _ _ φ θ b L δ hL hδ hLip Obs ord u E hCI hPar Zv cv rd hrd Φhat hΦ Hs hH

/-- Companion to Theorem G.12 `thm:lipschitz-impossibility`: (a), the propagation inequality on the
coverage event. Lean: `NewST.lipschitz_propagation` (`JointRootCert/NewST.lean`). -/
theorem thm_lipschitz_impossibility_deterministic
    {Zt : Type u_1}
    {n : Type u_2}
    [PseudoMetricSpace Zt]
    [Fintype n]
    (φ : Zt → n → ℝ)
    (θ : n → ℝ)
    (b : Zt → ℝ)
    {L : ℝ}
    (hL : 0 ≤ L)
    (Zv : Set Zt)
    (Obs : Finset Zt)
    (hObs : Obs.Nonempty)
    (hLip : ∀ z ∈ Zv, ∀ y ∈ Obs, |b z - b y| ≤ L * dist z y)
    (u : Zt → ℝ)
    (hu : ∀ y ∈ Obs, φ y ⬝ᵥ θ + b y ≤ u y)
    (cv : Zt)
    (rd : ℝ)
    (hrd : ∀ z ∈ Zv, dist z cv ≤ rd)
    (Hs : Zt → ℝ)
    (hH : ∀ y ∈ Obs, ∀ z ∈ Zv, (φ z - φ y) ⬝ᵥ θ ≤ Hs y)
    (z : Zt) :
      z ∈ Zv → φ z ⬝ᵥ θ + b z ≤ Obs.inf' hObs fun y => u y + Hs y + L * (dist cv y + rd) :=
  @NewST.lipschitz_propagation Zt n _ _ φ θ b L hL Zv Obs hObs hLip u hu cv rd hrd Hs hH z

/-- Companion to Theorem G.12 `thm:lipschitz-impossibility`: (a), discovery-order spending plus δ/2
for the parameter set gives total failure probability at most δ. Lean:
`NewST.lipschitz_error_budget` (`JointRootCert/NewST.lean`). -/
theorem thm_lipschitz_impossibility_budget
    {Ω : Type u_1}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {δ : ℝ}
    (hδ : 0 ≤ δ)
    (BadCI : ℕ → Set Ω)
    (BadPar : Set Ω)
    (hCI : ∀ (k : ℕ), (P : Set Ω → ENNReal) (BadCI k) ≤ ENNReal.ofReal (δ / 2 / (((↑k : ℝ) + 1) * ((↑k : ℝ) + 2))))
    (hPar : (P : Set Ω → ENNReal) BadPar ≤ ENNReal.ofReal (δ / 2)) :
      (P : Set Ω → ENNReal) ((⋃ k, BadCI k) ∪ BadPar) ≤ ENNReal.ofReal δ :=
  @NewST.lipschitz_error_budget Ω _ P δ hδ BadCI BadPar hCI hPar

/-- Companion to Theorem G.12 `thm:lipschitz-impossibility`: (b) in corrected form (a* the unique
ε-optimal action on the base instance): every leaf is discovered with probability at least 1 − 2δ
and E_0[N_disc] ≥ N(1 − 2δ). Lean: `CloseST.spike_family_lower_bound`
(`JointRootCert/CloseST.lean`). -/
theorem thm_lipschitz_impossibility_spike
    {N : ℕ}
    {Node : Type u_1}
    {Z0 : Type u_2}
    {Ans : Type u_3}
    {R : Type u_4}
    {Ω : Type u_5}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (parent : Fin N → Node)
    (alg : Ω → List R → CloseST.LQ Node (Z0 ⊕ Fin N) Ans)
    (base : Ω → List (CloseST.LQ Node (Z0 ⊕ Fin N) Ans) → CloseST.LQ Node (Z0 ⊕ Fin N) Ans → R)
    (meas : Ω → List (CloseST.LQ Node (Z0 ⊕ Fin N) Ans) → Z0 ⊕ Fin N → ℝ → R)
    (lin : Z0 ⊕ Fin N → ℝ)
    (s : Fin N → ℝ)
    (S : Ans → Set (Z0 ⊕ Fin N))
    (astar : Ans)
    {ε : ℝ}
    {δ : ℝ}
    (hleaf : ∀ (j : Fin N), Sum.inr j ∉ S astar)
    (hspike : ∀ (j : Fin N), ∀ y ∈ S astar, lin y + ε < lin (Sum.inr j) + s j)
    (hbase : ∀ (a : Ans), CloseST.EpsOpt S (CloseST.spikeMu lin 0) ε a → a = astar)
    (hcorr0 : (P : Set Ω → ENNReal)
    {ω |
      ¬∃ a,
          NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent (base ω) (meas ω) (CloseST.spikeMu lin 0))
              (alg ω) (CloseST.LQ.stop a) ∧
            CloseST.EpsOpt S (CloseST.spikeMu lin 0) ε a} ≤
  ENNReal.ofReal δ)
    (hcorrJ : ∀ (j : Fin N),
  (P : Set Ω → ENNReal)
      {ω |
        ¬∃ a,
            NewGrow.Issued CloseST.LQ.isStop
                (CloseST.spikeOracle parent (base ω) (meas ω) (CloseST.spikeMu lin (CloseST.spikeRes s j))) (alg ω)
                (CloseST.LQ.stop a) ∧
              CloseST.EpsOpt S (CloseST.spikeMu lin (CloseST.spikeRes s j)) ε a} ≤
    ENNReal.ofReal δ)
    (hHm : ∀ (j : Fin N),
  MeasurableSet
    {ω |
      NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent (base ω) (meas ω) (CloseST.spikeMu lin 0)) (alg ω)
        (CloseST.LQ.expand (parent j))}) :
      (∀ (j : Fin N),
          1 - 2 * ENNReal.ofReal δ ≤
            (P : Set Ω → ENNReal)
              {ω |
                NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent (base ω) (meas ω) (CloseST.spikeMu lin 0))
                  (alg ω) (CloseST.LQ.expand (parent j))}) ∧
        (↑N : ENNReal) * (1 - 2 * ENNReal.ofReal δ) ≤
          ∫⁻ (ω : Ω),
            (↑(Finset.card
                  {j |
                    NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent (base ω) (meas ω) (CloseST.spikeMu lin 0))
                      (alg ω) (CloseST.LQ.expand (parent j))}) :
              ENNReal) ∂P :=
  @CloseST.spike_family_lower_bound N Node Z0 Ans R Ω _ P _ parent alg base meas lin s S astar ε δ hleaf hspike hbase hcorr0 hcorrJ hHm

/-- Companion to Theorem G.12 `thm:lipschitz-impossibility`: (b), the coupling: if leaf j is not
discovered on the base instance, the base run and the run on spike instance j issue the same
queries. Lean: `CloseST.spike_coupling` (`JointRootCert/CloseST.lean`). -/
theorem thm_lipschitz_impossibility_spike_coupling
    {N : ℕ}
    {Node : Type u_1}
    {Z0 : Type u_2}
    {Ans : Type u_3}
    {R : Type u_4}
    (parent : Fin N → Node)
    (base : List (CloseST.LQ Node (Z0 ⊕ Fin N) Ans) → CloseST.LQ Node (Z0 ⊕ Fin N) Ans → R)
    (meas : List (CloseST.LQ Node (Z0 ⊕ Fin N) Ans) → Z0 ⊕ Fin N → ℝ → R)
    (lin : Z0 ⊕ Fin N → ℝ)
    (s : Fin N → ℝ)
    (j : Fin N)
    (alg : List R → CloseST.LQ Node (Z0 ⊕ Fin N) Ans)
    (hno : ¬NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent base meas (CloseST.spikeMu lin 0)) alg
    (CloseST.LQ.expand (parent j)))
    (q : CloseST.LQ Node (Z0 ⊕ Fin N) Ans) :
      NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent base meas (CloseST.spikeMu lin (CloseST.spikeRes s j))) alg
          q ↔
        NewGrow.Issued CloseST.LQ.isStop (CloseST.spikeOracle parent base meas (CloseST.spikeMu lin 0)) alg q :=
  @CloseST.spike_coupling N Node Z0 Ans R parent base meas lin s j alg hno q

/-- Companion to Theorem G.12 `thm:lipschitz-impossibility`: (b) in abstract coupling form. Lean:
`NewST.spike_discovery_lower_bound` (`JointRootCert/NewST.lean`). -/
theorem thm_lipschitz_impossibility_spike_abstract
    {Ω : Type u_1}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    {N : ℕ}
    {Ans : Type u_2}
    (astar : Ans)
    (δ : ℝ)
    (out0 : Ω → Ans)
    (outj : Fin N → Ω → Ans)
    (Hj : Fin N → Set Ω)
    (hHm : ∀ (j : Fin N), MeasurableSet (Hj j))
    (hcoup : ∀ (j : Fin N), ∀ ω ∉ Hj j, outj j ω = out0 ω)
    (hcorr0 : (P : Set Ω → ENNReal) {ω | out0 ω ≠ astar} ≤ ENNReal.ofReal δ)
    (hcorrj : ∀ (j : Fin N), (P : Set Ω → ENNReal) {ω | outj j ω = astar} ≤ ENNReal.ofReal δ) :
      (∀ (j : Fin N), 1 - 2 * ENNReal.ofReal δ ≤ (P : Set Ω → ENNReal) (Hj j)) ∧
        (↑N : ENNReal) * (1 - 2 * ENNReal.ofReal δ) ≤ ∫⁻ (ω : Ω), ∑ j, (Hj j).indicator (fun x => 1) ω ∂P :=
  @NewST.spike_discovery_lower_bound Ω _ P _ N Ans astar δ out0 outj Hj hHm hcoup hcorr0 hcorrj

/-! ### `thm:observable-completeness-v12`: Theorem G.13 (Observable information-floor completeness and certified finite-precision reserve (Program B V11/V12)) -/

/-- **Theorem G.13** `thm:observable-completeness-v12`: Observable information-floor completeness and certified finite-precision reserve (Program B V11/V12).

Manuscript: Consider a finite implicit search DAG with zero-residual linear terminals, leaf costs
c_x ∈ [c_min, c_max], stored precision V_t = λI + Σ_{s<t} φ_{x_s} φ_{x_s}ᵀ and information rate
J_t(x) = (1/c_x) log(1 + φ_xᵀ V_t⁻¹ φ_x). At each uncertified checkpoint let y_t be the
empirical-best materialized terminal, choose a candidate action a_t with y_t ∈ T_t(a_t), and cap
every outside materialized terminal’s upper bound by the empirical-leader singleton bound Ũ_t(z) =
min(U_t(z), (φ_z − φ_{y_t})ᵀm_t + β_t‖φ_z − φ_{y_t}‖_{V_t⁻¹}). (a) Fix ϑ ∈ (0, 1] and τ_t =
(ϑ/c_max) log(1 + ε²/(4β_t²)). Test the measurement proposal against J_t(x_prop) ≥ τ_t; if it
fails, fall back to x_max ∈ argmax_{x ∈ T_t} J_t(x) if J_t(x_max) ≥ τ_t; if every x ∈ T_t has
J_t(x) < τ_t, expand the active frontier challenger. Then: (i) whenever the active challenger is a
materialized terminal, max_{x ∈ T_t} J_t(x) > τ_t, so the forced expansion can only trigger on a
frontier node; (ii) every executed measurement increases log det V_t by at least c_min τ_t; (iii)
since G* is finite and β_t = O(√log t), every trajectory terminates in finite time with a valid
ε-certificate (coverage at least 1 − δ whenever θ* ∈ Θ_t). (b) With a_* = 3ε/4, b_t = max(1, β_t)
and the reserve floor T_t = a_*² / (c_max(4b_t² + a_*²)), validated rational enclosures of width ≤
ε/8 for the terminal means and singleton bounds and of width ≤ T_t/8 for J_t(x), accepting a
terminal iff its validated lower rate is at least T_t/2 (else expanding the active frontier)
preserves active-terminal feasibility and finite termination, with no unresolved-equality loops.

Lean: `FinalST.grow_wrapper_terminates_valid` (`JointRootCert/FinalST.lean`). The main theorem is
(a)(iii), pathwise, for the wrapper as a procedure on growing prefixes of a finite implicit DAG
(`FinalST.GrowRun`, `FinalST.GrowWrapper`): every run reaches a first certified checkpoint and, if
θ* lies in the confidence set there, the returned action is ε-optimal on the full DAG; the
soundness of the node bounds is derived, not assumed. Hypotheses the manuscript leaves implicit:
bounded features, c_min > 0, the explicit growth β_t² ≤ C_β log(t + 2), terminals reachable from
the root actions, and terminals with no outgoing edges (which the graph definition does not
impose). Node bounds may be composed with the optional symbolic bound U_E of
`prop:v12-composition`. Companions: the (ε, δ) form under a coverage contract; the derived
soundness; (a)(i); (a)(ii); termination of the measurement sequence; (b) feasibility at a
checkpoint, (b) termination, and (b) as one procedure (`FinalST.ReserveRun.Rule`); a concrete run
on which the main theorem applies. In (b) the validated enclosures are hypotheses (the rational
routine that computes them is not modelled). -/
theorem thm_observable_completeness_v12
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    {M : Type u_4}
    {Site : Type u_5}
    {K : Type u_6}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype M]
    [Fintype Site]
    {R : FinalST.GrowRun G n}
    {φ : V → n → ℝ}
    {Φ : V → Set (n → ℝ)}
    {cost : FinalST.TermT G → ℝ}
    {ϑ : ℝ}
    {cmax : ℝ}
    {ε : ℝ}
    {site : M → Site}
    {c : M → K → ℝ}
    {Bcap : K → ℝ}
    {D : ℕ}
    {g : M → n → ℝ}
    {mv : FinalST.TermT G → Finset M}
    {rm : A → M}
    [Nonempty n]
    (W : FinalST.GrowWrapper R φ Φ cost ϑ cmax ε site c Bcap D g mv rm)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (hΦ : ∀ v ∉ G.term, ∀ z ∈ G.Zof v, φ z ∈ Φ v)
    (hZ : G.Zall.Nonempty)
    (hS : ∀ (a : A), (G.Sstar a).Nonempty)
    {lam : ℝ}
    (hV0 : Coercive (R.Vm 0) lam)
    (hlam : 0 < lam)
    {cmin : ℝ}
    {Cβ : ℝ}
    (hcmin : 0 < cmin)
    (hcost : ∀ (x : FinalST.TermT G), cmin ≤ cost x)
    (hcmax : ∀ (x : FinalST.TermT G), cost x ≤ cmax)
    (hϑ : 0 < ϑ)
    (hϑ1 : ϑ ≤ 1)
    (hε : 0 < ε)
    (hCβ : 0 < Cβ)
    (hβ0 : ∀ (t : ℕ), 0 < R.β t)
    (hβ : ∀ (t : ℕ), R.β t ^ 2 ≤ Cβ * Real.log ((↑t : ℝ) + 2))
    (θ : n → ℝ) :
      ∃ t,
        R.Cert φ ε t ∧
          (∀ s < t, ¬R.Cert φ ε s) ∧
            Coercive (R.Vm t) lam ∧
              ((∀ (g : n → ℝ), g ⬝ᵥ (θ - R.m t) ≤ R.β t * √(qinv (R.Vm t) g)) →
                NewGrow.trueRegret G (fun z => φ z ⬝ᵥ θ) (R.act t) hZ (hS (R.act t)) ≤ ε) :=
  @FinalST.grow_wrapper_terminates_valid V A _ G n _ _ M Site K _ _ _ _ _ R φ Φ cost ϑ cmax ε site c Bcap D g mv rm _ W hroot hleaf hΦ hZ hS lam hV0 hlam cmin Cβ hcmin hcost hcmax hϑ hϑ1 hε hCβ hβ0 hβ θ

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (a)(iii), with a coverage contract
P(∃ t, θ* ∉ Θ_t) ≤ δ: with probability at least 1 − δ the run stops and returns an ε-optimal
action. Lean: `FinalST.grow_wrapper_delta_correct` (`JointRootCert/FinalST.lean`). -/
theorem thm_observable_completeness_v12_delta
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    {M : Type u_4}
    {Site : Type u_5}
    {K : Type u_6}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype M]
    [Fintype Site]
    {φ : V → n → ℝ}
    {Φ : V → Set (n → ℝ)}
    {cost : FinalST.TermT G → ℝ}
    {ϑ : ℝ}
    {cmax : ℝ}
    {ε : ℝ}
    {site : M → Site}
    {c : M → K → ℝ}
    {Bcap : K → ℝ}
    {D : ℕ}
    {g : M → n → ℝ}
    {mv : FinalST.TermT G → Finset M}
    {rm : A → M}
    [Nonempty n]
    {Ω : Type u_7}
    [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (R : Ω → FinalST.GrowRun G n)
    (W : ∀ (ω : Ω), FinalST.GrowWrapper (R ω) φ Φ cost ϑ cmax ε site c Bcap D g mv rm)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (hΦ : ∀ v ∉ G.term, ∀ z ∈ G.Zof v, φ z ∈ Φ v)
    (hZ : G.Zall.Nonempty)
    (hS : ∀ (a : A), (G.Sstar a).Nonempty)
    {lam : ℝ}
    (hV0 : ∀ (ω : Ω), Coercive ((R ω).Vm 0) lam)
    (hlam : 0 < lam)
    {cmin : ℝ}
    {Cβ : ℝ}
    (hcmin : 0 < cmin)
    (hcost : ∀ (x : FinalST.TermT G), cmin ≤ cost x)
    (hcmax : ∀ (x : FinalST.TermT G), cost x ≤ cmax)
    (hϑ : 0 < ϑ)
    (hϑ1 : ϑ ≤ 1)
    (hε : 0 < ε)
    (hCβ : 0 < Cβ)
    (hβ0 : ∀ (ω : Ω) (t : ℕ), 0 < (R ω).β t)
    (hβ : ∀ (ω : Ω) (t : ℕ), (R ω).β t ^ 2 ≤ Cβ * Real.log ((↑t : ℝ) + 2))
    (θ : n → ℝ)
    {δ : ℝ}
    (hcov : (P : Set Ω → ENNReal) {ω | ∃ t, (R ω).β t < √(((R ω).m t - θ) ⬝ᵥ ((R ω).Vm t).mulVec ((R ω).m t - θ))} ≤
  ENNReal.ofReal δ) :
      (P : Set Ω → ENNReal)
          {ω |
            ¬∃ t,
                (R ω).Cert φ ε t ∧
                  (∀ s < t, ¬(R ω).Cert φ ε s) ∧
                    NewGrow.trueRegret G (fun z => φ z ⬝ᵥ θ) ((R ω).act t) hZ (hS ((R ω).act t)) ≤ ε} ≤
        ENNReal.ofReal δ :=
  @FinalST.grow_wrapper_delta_correct V A _ G n _ _ M Site K _ _ _ _ _ φ Φ cost ϑ cmax ε site c Bcap D g mv rm _ Ω _ P R W hroot hleaf hΦ hZ hS lam hV0 hlam cmin Cβ hcmin hcost hcmax hϑ hϑ1 hε hCβ hβ0 hβ θ δ hcov

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (a)(iii), soundness of the node
bounds and of the prefix cover at a checkpoint, derived on the coverage event. Lean:
`FinalST.GrowWrapper.soundAt` (`JointRootCert/FinalST.lean`). -/
theorem thm_observable_completeness_v12_sound
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    {M : Type u_4}
    {Site : Type u_5}
    {K : Type u_6}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype M]
    [Fintype Site]
    {R : FinalST.GrowRun G n}
    {φ : V → n → ℝ}
    {Φ : V → Set (n → ℝ)}
    {cost : FinalST.TermT G → ℝ}
    {ϑ : ℝ}
    {cmax : ℝ}
    {ε : ℝ}
    {site : M → Site}
    {c : M → K → ℝ}
    {Bcap : K → ℝ}
    {D : ℕ}
    {g : M → n → ℝ}
    {mv : FinalST.TermT G → Finset M}
    {rm : A → M}
    (W : FinalST.GrowWrapper R φ Φ cost ϑ cmax ε site c Bcap D g mv rm)
    (hroot : ∀ z ∈ G.term, ∃ a, G.Reach (G.act a) z)
    (hleaf : ∀ z ∈ G.term, ∀ (u : V), ¬G.edge z u)
    (hΦ : ∀ v ∉ G.term, ∀ z ∈ G.Zof v, φ z ∈ Φ v)
    (hS : ∀ (a : A), (FinalST.Sx G a).Nonempty)
    {θ : n → ℝ}
    {t : ℕ}
    (hcov : (R.toRun φ).Cover θ t) :
      (R.toRun φ).SoundAt (FinalST.tφ G φ) θ (FinalST.Sx G) hS (fun v => {z | (↑z : V) ∈ G.Zof v}) t :=
  @FinalST.GrowWrapper.soundAt V A _ G n _ _ M Site K _ _ _ _ _ R φ Φ cost ϑ cmax ε site c Bcap D g mv rm W hroot hleaf hΦ hS θ t hcov

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (a)(i): if the active challenger is a
materialized terminal, some materialized terminal has J_t(x) > τ_t. Lean:
`NewST.info_floor_terminal` (`JointRootCert/NewST.lean`). -/
theorem thm_observable_completeness_v12_terminal
    {n : Type u_1}
    {X : Type u_2}
    [Fintype n]
    [DecidableEq n]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (T : Finset X)
    (φ : X → n → ℝ)
    (m : n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {β : ℝ}
    {ε : ℝ}
    {ϑ : ℝ}
    (hc0 : ∀ x ∈ T, 0 < cost x)
    (hcmax : ∀ x ∈ T, cost x ≤ cmax)
    (hβ : 0 < β)
    (hε : 0 < ε)
    (hϑ1 : ϑ ≤ 1)
    {y : X}
    {z : X}
    (hy : y ∈ T)
    (hz : z ∈ T)
    (hbest : φ z ⬝ᵥ m ≤ φ y ⬝ᵥ m)
    {Ut : ℝ}
    (hcap : Ut ≤ (φ z - φ y) ⬝ᵥ m + β * √(qinv V (φ z - φ y)))
    (hact : ε < Ut) :
      ∃ x ∈ T,
        ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) < 1 / cost x * Real.log (1 + qinv V (φ x)) ∧
          1 / cmax * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) < 1 / cost x * Real.log (1 + qinv V (φ x)) :=
  @NewST.info_floor_terminal n X _ _ V lam hV hlam T φ m cost cmax β ε ϑ hc0 hcmax hβ hε hϑ1 y z hy hz hbest Ut hcap hact

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (a)(ii): a measurement changes log
det V_t by exactly c_x J_t(x), hence by at least c_min τ_t when it passes the test. Lean:
`NewST.info_floor_logdet` (`JointRootCert/NewST.lean`). -/
theorem thm_observable_completeness_v12_logdet
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (φx : n → ℝ)
    {c : ℝ}
    {cmin : ℝ}
    {τ : ℝ}
    (hc : 0 < c)
    (hcmin : cmin ≤ c)
    (hτ0 : 0 ≤ τ)
    (hJ : τ ≤ 1 / c * Real.log (1 + qinv V φx)) :
      Real.log (V + Matrix.vecMulVec φx φx).det - Real.log V.det = c * (1 / c * Real.log (1 + qinv V φx)) ∧
        cmin * τ ≤ Real.log (V + Matrix.vecMulVec φx φx).det - Real.log V.det :=
  @NewST.info_floor_logdet n _ _ V lam hV hlam φx c cmin τ hc hcmin hτ0 hJ

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (a)(iii), no infinite sequence of
uncertified checkpoints with finitely many expansions. Lean: `NewST.info_floor_terminates`
(`JointRootCert/NewST.lean`). -/
theorem thm_observable_completeness_v12_terminates
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    [Nonempty n]
    {V : ℕ → Matrix n n ℝ}
    {lam : ℝ}
    (hV0 : Coercive (V 0) lam)
    (hlam : 0 < lam)
    (φ : ℕ → n → ℝ)
    (meas : ℕ → Prop)
    (hmeas : ∀ (t : ℕ), meas t → V (t + 1) = V t + Matrix.vecMulVec (φ t) (φ t))
    (hfin : ∃ T0, ∀ (t : ℕ), T0 ≤ t → meas t)
    (hexp : ∀ (t : ℕ), ¬meas t → V (t + 1) = V t)
    {L : ℝ}
    (hL : ∀ (t : ℕ), φ t ⬝ᵥ φ t ≤ L ^ 2)
    {cmin : ℝ}
    {cmax : ℝ}
    {ϑ : ℝ}
    {ε : ℝ}
    {Cβ : ℝ}
    (hcmin : 0 < cmin)
    (hcmax : 0 < cmax)
    (hϑ : 0 < ϑ)
    (hε : 0 < ε)
    (hCβ : 0 < Cβ)
    (β : ℕ → ℝ)
    (hβ0 : ∀ (t : ℕ), 0 < β t)
    (hβ : ∀ (t : ℕ), β t ^ 2 ≤ Cβ * Real.log ((↑t : ℝ) + 2))
    (cost : ℕ → ℝ)
    (hcost : ∀ (t : ℕ), cmin ≤ cost t)
    (htest : ∀ (t : ℕ), meas t → ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β t ^ 2)) ≤ 1 / cost t * Real.log (1 + qinv (V t) (φ t))) :
      False :=
  @NewST.info_floor_terminates n _ _ _ V lam hV0 hlam φ meas hmeas hfin hexp L hL cmin cmax ϑ ε Cβ hcmin hcmax hϑ hε hCβ β hβ0 hβ cost hcost htest

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (b), active-terminal feasibility:
some terminal has J_t(x) > T_t and validated lower rate > (7/8)T_t > T_t/2. Lean:
`NewST.v12_reserve` (`JointRootCert/NewST.lean`). -/
theorem thm_observable_completeness_v12_reserve
    {n : Type u_1}
    {X : Type u_2}
    [Fintype n]
    [DecidableEq n]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (T : Finset X)
    (φ : X → n → ℝ)
    (m : n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {β : ℝ}
    {ε : ℝ}
    (hc0 : ∀ x ∈ T, 0 < cost x)
    (hcmax : ∀ x ∈ T, cost x ≤ cmax)
    (hε : 0 < ε)
    {y : X}
    {z : X}
    (hy : y ∈ T)
    (hz : z ∈ T)
    (hlead : φ z ⬝ᵥ m - φ y ⬝ᵥ m ≤ ε / 8)
    {Uhi : ℝ}
    (hcap : Uhi ≤ (φ z - φ y) ⬝ᵥ m + β * √(qinv V (φ z - φ y)) + ε / 8)
    (hact : ε < Uhi)
    (Jlo : X → ℝ)
    (hJlo : ∀ x ∈ T,
  1 / cost x * Real.log (1 + qinv V (φ x)) - (3 * ε / 4) ^ 2 / (cmax * (4 * max 1 β ^ 2 + (3 * ε / 4) ^ 2)) / 8 ≤ Jlo x) :
      ∃ x ∈ T,
        (3 * ε / 4) ^ 2 / (cmax * (4 * max 1 β ^ 2 + (3 * ε / 4) ^ 2)) < 1 / cost x * Real.log (1 + qinv V (φ x)) ∧
          7 / 8 * ((3 * ε / 4) ^ 2 / (cmax * (4 * max 1 β ^ 2 + (3 * ε / 4) ^ 2))) < Jlo x ∧
            (3 * ε / 4) ^ 2 / (cmax * (4 * max 1 β ^ 2 + (3 * ε / 4) ^ 2)) / 2 < Jlo x :=
  @NewST.v12_reserve n X _ _ V lam hV hlam T φ m cost cmax β ε hc0 hcmax hε y z hy hz hlead Uhi hcap hact Jlo hJlo

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (b), no infinite sequence of
uncertified checkpoints under the reserve rule. Lean: `CloseST.v12_reserve_terminates`
(`JointRootCert/CloseST.lean`). -/
theorem thm_observable_completeness_v12_reserve_terminates
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    [Nonempty n]
    {V : ℕ → Matrix n n ℝ}
    {lam : ℝ}
    (hV0 : Coercive (V 0) lam)
    (hlam : 0 < lam)
    (φ : ℕ → n → ℝ)
    (meas : ℕ → Prop)
    (hmeas : ∀ (t : ℕ), meas t → V (t + 1) = V t + Matrix.vecMulVec (φ t) (φ t))
    (hfin : ∃ T0, ∀ (t : ℕ), T0 ≤ t → meas t)
    (hexp : ∀ (t : ℕ), ¬meas t → V (t + 1) = V t)
    {L : ℝ}
    (hL : ∀ (t : ℕ), φ t ⬝ᵥ φ t ≤ L ^ 2)
    {cmin : ℝ}
    {cmax : ℝ}
    {ε : ℝ}
    {Cβ : ℝ}
    (hcmin : 0 < cmin)
    (hcmax : 0 < cmax)
    (hε : 0 < ε)
    (hCβ : 0 < Cβ)
    (β : ℕ → ℝ)
    (hβ : ∀ (t : ℕ), β t ^ 2 ≤ Cβ * Real.log ((↑t : ℝ) + 2))
    (cost : ℕ → ℝ)
    (hcost : ∀ (t : ℕ), cmin ≤ cost t)
    (Jlo : ℕ → ℝ)
    (hJlo : ∀ (t : ℕ), Jlo t ≤ 1 / cost t * Real.log (1 + qinv (V t) (φ t)))
    (htest : ∀ (t : ℕ), meas t → CloseST.reserveT cmax ε (β t) / 2 ≤ Jlo t) :
      False :=
  @CloseST.v12_reserve_terminates n _ _ _ V lam hV0 hlam φ meas hmeas hfin hexp L hL cmin cmax ε Cβ hcmin hcmax hε hCβ β hβ cost hcost Jlo hJlo htest

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: (b) as one procedure on a finite
implicit DAG: termination, feasibility, and well-defined steps. Lean:
`FinalST.v12_reserve_procedure` (`JointRootCert/FinalST.lean`). -/
theorem thm_observable_completeness_v12_reserve_procedure
    {V : Type u_1}
    {A : Type u_2}
    [Fintype V]
    {G : NewGrow.Implicit V A}
    {n : Type u_3}
    [Fintype n]
    [DecidableEq n]
    [Nonempty n]
    {R : FinalST.ReserveRun G n}
    {φ : V → n → ℝ}
    {cost : FinalST.TermT G → ℝ}
    {cmax : ℝ}
    {ε : ℝ}
    (W : R.Rule φ cost cmax ε)
    {lam : ℝ}
    (hV0 : Coercive (R.Vm (0 : ℕ)) lam)
    (hlam : (0 : ℝ) < lam)
    {cmin : ℝ}
    {Cβ : ℝ}
    (hcmin : (0 : ℝ) < cmin)
    (hcost : ∀ (x : FinalST.TermT G), cmin ≤ cost x)
    (hcmax : ∀ (x : FinalST.TermT G), cost x ≤ cmax)
    (hε : (0 : ℝ) < ε)
    (hCβ : (0 : ℝ) < Cβ)
    (hβ : ∀ (t : ℕ), R.β t ^ (2 : ℕ) ≤ Cβ * Real.log ((↑t : ℝ) + (2 : ℝ))) :
      (∃ (t : ℕ), R.stop t ∧ ∀ s < t, ¬R.stop s) ∧
        ∀ (t : ℕ),
          (∀ s ≤ t, ¬R.stop s) →
            (∀ (z : FinalST.TermT G),
                R.ch t = Sum.inl z →
                  ∃ (x : FinalST.TermT G),
                    (↑x : V) ∈ (R.Pfx t).T ∧
                      R.Tt cmax ε t < R.J φ cost t x ∧
                        (7 / 8 : ℝ) * R.Tt cmax ε t < R.Jlo t x ∧ R.Tt cmax ε t / (2 : ℝ) < R.Jlo t x) ∧
              ((↑(R.xsel t) : V) ∈ (R.Pfx t).T ∧
                  R.Tt cmax ε t / (2 : ℝ) ≤ R.Jlo t (R.xsel t) ∧
                    R.Vm (t + (1 : ℕ)) = R.Vm t + Matrix.vecMulVec (φ (↑(R.xsel t) : V)) (φ (↑(R.xsel t) : V)) ∧
                      R.Pfx (t + (1 : ℕ)) = R.Pfx t ∧
                        cmin * (R.Tt cmax ε t / (2 : ℝ)) ≤ Real.log (R.Vm (t + (1 : ℕ))).det - Real.log (R.Vm t).det ∨
                (∀ (x : FinalST.TermT G), (↑x : V) ∈ (R.Pfx t).T → R.Jlo t x < R.Tt cmax ε t / (2 : ℝ)) ∧
                  ∃ (v : V) (hv : (R.Pfx t).sink v) (hnt : v ∉ G.term),
                    R.ch t = Sum.inr v ∧ R.Vm (t + (1 : ℕ)) = R.Vm t ∧ R.Pfx (t + (1 : ℕ)) = (R.Pfx t).expand v hv hnt) :=
  @FinalST.v12_reserve_procedure V A _ G n _ _ _ R φ cost cmax ε W lam hV0 hlam cmin Cβ hcmin hcost hcmax hε hCβ hβ

/-- Companion to Theorem G.13 `thm:observable-completeness-v12`: a concrete run satisfying every
hypothesis of the main theorem (first certified checkpoint 2). Lean: `FinalST.demo_valid`
(`JointRootCert/FinalST.lean`). -/
theorem thm_observable_completeness_v12_instance
    (θ : Fin 1 → ℝ)
    (hcov : ∀ (g : Fin 1 → ℝ), g ⬝ᵥ (θ - FinalST.demoRun.m 2) ≤ FinalST.demoRun.β 2 * √(qinv (FinalST.demoRun.Vm 2) g)) :
      NewGrow.trueRegret FinalST.demoG (fun z => FinalST.demoφ z ⬝ᵥ θ) (FinalST.demoRun.act 2) FinalST.demo_hZ
          (FinalST.demo_hS (FinalST.demoRun.act 2)) ≤
        1 / 2 :=
  @FinalST.demo_valid θ hcov

/-! ### `thm:ev9-ev12-symbolic`: Theorem G.14 (Joint (θ, b) residual-flow LP, partial identification, and dual-certified fractional capacity exchange (Program E V9/V11/V12)) -/

/-- **Theorem G.14** `thm:ev9-ev12-symbolic`: Joint (θ, b) residual-flow LP, partial identification, and dual-certified fractional capacity exchange (Program E V9/V11/V12).

Manuscript: (a) Let G be a weighted graph with residual b that is L-Lipschitz along edges (|b(u) −
b(w)| ≤ L a_e), retained terminals Y, measured anchors A with valid payoff intervals f(a) =
φ(a)ᵀθ* + b(a) ∈ [l_a, u_a], an excluded node v with anchor feature ψ_v and feature slack s_v, and
a parameter confidence set Θ with support function h_Θ. For any p ∈ Δ(Y), zero-sum anchor weights
λ and oriented edge flows f with flow conservation B f + P p + E_A λ = e_v: f(v) − max_{y ∈ Y}
f(y) ≤ h_Θ(ψ_v − Σ_y p_y φ(y) − Σ_a λ_a φ(a)) + Σ_a (u_a λ_a⁺ − l_a λ_a⁻) + L Σ_e a_e |f_e| + s_v.
The common residual offset cancels, and a finite upper bound independent of parameter uncertainty
(Θ = ℝ^d) exists iff ψ_v ∈ conv(φ(Y)) + W_A, W_A = span{φ(a) − φ(a₀)}. (b) On a
resource-constrained commuting-upgrade DAG, for a feasible partial state Q, permitted unused sites
I and remaining move count q, any nonnegative multipliers (λ_i), τ, (ν_k) with λ_{i(m)} + τ + Σ_k
ν_k c_{m,k} ≥ c_{m,ℓ} for every catalog move m on a site of I certify the capacity envelope
U_ℓ*(Q, I, q) := min(B_ℓ, c_ℓ(Q) + Σ_{i ∈ I} λ_i + qτ + Σ_k ν_k(B_k − c_k(Q))) ≥ max_R c_ℓ(Q ∪ R)
over all legal continuations, tightening monotonically under nested refinement. Partitioning the
excluded completions of a frontier cell P for a target move a into (i) a wrong variant of a’s site
in P, (ii) absent-site completions (a mixture over eligible swaps), and (iii) every feasible
future wrong-variant cell yields a sound symbolic regret upper bound U_E(a, P) without expanding
P.

Lean: `NewST.joint_residual_flow_bound` (`JointRootCert/NewST.lean`). The main theorem is the
inequality of (a); `H` is any upper bound of the linear functional at the true parameter (in
particular h_Θ when θ ∈ Θ). The zero-sum condition on the anchor weights is redundant (it follows
from flow conservation). In the “iff” (`_identification`), finiteness of the whole bound also
needs a conserving flow to exist (a connected graph), which the manuscript leaves implicit; the
companion states the equivalence for the support-function term. In (b), U_E has no mathematical
definition in the text (only a code reference); the definition formalised (`CloseST.UE`, read from
`dagcert/symbolic_exchange.py`), for a cell P and action a: (i) a ∈ P: −∞; (ii) a wrong variant b
of a’s site is in P: −∞ if P cannot be completed, else h(g_b − g_a) + pen_b if the swap passes the
capacity test with the validated envelope, else +∞; (iii) a’s site absent from P: the maximum of
the mixture bound h(Σ_b w_b(g_b − g_a)) + Σ_b w_b pen_b over the eligible swaps (+∞ if none is
eligible) and, for every feasible future wrong variant β, h(g_β − g_a) + pen_β if its swap test
passes, else +∞; −∞ if no case applies. Companions: the envelope, its monotone refinement, the
swap regret bound, and the soundness of U_E with validated and with dual-certified envelopes. -/
theorem thm_ev9_ev12_symbolic
    {V : Type u_1}
    {E : Type u_2}
    {Y : Type u_3}
    {A : Type u_4}
    {n : Type u_5}
    [Fintype V]
    [DecidableEq V]
    [Fintype E]
    [Fintype Y]
    [Fintype A]
    [Fintype n]
    [DecidableEq n]
    [Nonempty Y]
    (src : E → V)
    (tgt : E → V)
    (len : E → ℝ)
    (L : ℝ)
    (b : V → ℝ)
    (hLip : ∀ (e : E), |b (src e) - b (tgt e)| ≤ L * len e)
    (φ : V → n → ℝ)
    (θ : n → ℝ)
    (yv : Y → V)
    (av : A → V)
    (v : V)
    (lo : A → ℝ)
    (up : A → ℝ)
    (hlo : ∀ (a : A), lo a ≤ φ (av a) ⬝ᵥ θ + b (av a))
    (hup : ∀ (a : A), φ (av a) ⬝ᵥ θ + b (av a) ≤ up a)
    (ψ : n → ℝ)
    (sv : ℝ)
    (hsv : (φ v - ψ) ⬝ᵥ θ ≤ sv)
    (p : Y → ℝ)
    (hp0 : ∀ (y : Y), 0 ≤ p y)
    (hp1 : ∑ y, p y = 1)
    (lam : A → ℝ)
    (f : E → ℝ)
    (hflow : ∀ (u : V),
  ((∑ e, f e * ((if src e = u then 1 else 0) - if tgt e = u then 1 else 0) + ∑ y, p y * if yv y = u then 1 else 0) +
      ∑ a, lam a * if av a = u then 1 else 0) =
    if v = u then 1 else 0)
    (H : ℝ)
    (hH : (ψ - ∑ y, p y • φ (yv y) - ∑ a, lam a • φ (av a)) ⬝ᵥ θ ≤ H) :
      (φ v ⬝ᵥ θ + b v - Finset.univ.sup' Finset.univ_nonempty fun y => φ (yv y) ⬝ᵥ θ + b (yv y)) ≤
        H + ∑ a, (up a * max (lam a) 0 - lo a * max (-lam a) 0) + L * ∑ e, len e * |f e| + sv :=
  @NewST.joint_residual_flow_bound V E Y A n _ _ _ _ _ _ _ _ src tgt len L b hLip φ θ yv av v lo up hlo hup ψ sv hsv p hp0 hp1 lam f hflow H hH

/-- Companion to Theorem G.14 `thm:ev9-ev12-symbolic`: (a), with Θ = ℝ^d the support-function term is
finite for some mixture and zero-sum weights iff ψ_v ∈ conv(φ(Y)) + W_A. Lean:
`NewST.partial_identification` (`JointRootCert/NewST.lean`). -/
theorem thm_ev9_ev12_symbolic_identification
    {Y : Type u_3}
    {A : Type u_4}
    {n : Type u_5}
    [Fintype Y]
    [Fintype A]
    [Fintype n]
    [DecidableEq n]
    [DecidableEq A]
    (φY : Y → n → ℝ)
    (φA : A → n → ℝ)
    (a0 : A)
    (ψ : n → ℝ) :
      (∃ (p : Y → ℝ),
          (∀ (y : Y), (0 : ℝ) ≤ p y) ∧
            ∑ y : Y, p y = (1 : ℝ) ∧
              ∃ (lam : A → ℝ),
                ∑ a : A, lam a = (0 : ℝ) ∧
                  ∃ (H : ℝ), ∀ (θ : n → ℝ), (ψ - ∑ y : Y, p y • φY y - ∑ a : A, lam a • φA a) ⬝ᵥ θ ≤ H) ↔
        ∃ (p : Y → ℝ),
          (∀ (y : Y), (0 : ℝ) ≤ p y) ∧
            ∑ y : Y, p y = (1 : ℝ) ∧
              ∃ w ∈ Submodule.span ℝ (Set.range fun (a : A) => φA a - φA a0), ψ = ∑ y : Y, p y • φY y + w :=
  @NewST.partial_identification Y A n _ _ _ _ _ φY φA a0 ψ

/-- Companion to Theorem G.14 `thm:ev9-ev12-symbolic`: (b), a dual certificate bounds c_ℓ(Q ∪ R) by
U_ℓ*(Q, I, q) for every legal continuation R. Lean: `NewST.dual_capacity_envelope`
(`JointRootCert/NewST.lean`). -/
theorem thm_ev9_ev12_symbolic_envelope
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (ℓ : K)
    (Q : Finset M)
    (R : Finset M)
    (I : Finset Site)
    (q : ℕ)
    (hRcard : Finset.card R = q)
    (hRinj : Set.InjOn site (↑R : Set M))
    (hRI : ∀ m ∈ R, site m ∈ I)
    (hRcap : ∀ (k : K), ∑ m ∈ Q, c m k + ∑ m ∈ R, c m k ≤ Bcap k)
    (lam : Site → ℝ)
    (hlam : ∀ i ∈ I, 0 ≤ lam i)
    (τ : ℝ)
    (ν : K → ℝ)
    (hν : ∀ (k : K), 0 ≤ ν k)
    (hdual : ∀ (m : M), site m ∈ I → c m ℓ ≤ lam (site m) + τ + ∑ k, ν k * c m k) :
      ∑ m ∈ Q, c m ℓ + ∑ m ∈ R, c m ℓ ≤
        min (Bcap ℓ) (∑ m ∈ Q, c m ℓ + ∑ i ∈ I, lam i + (↑q : ℝ) * τ + ∑ k, ν k * (Bcap k - ∑ m ∈ Q, c m k)) :=
  @NewST.dual_capacity_envelope M Site K _ _ _ site c Bcap ℓ Q R I q hRcard hRinj hRI hRcap lam hlam τ ν hν hdual

/-- Companion to Theorem G.14 `thm:ev9-ev12-symbolic`: (b), the same certificate stays feasible after
adding a move and its envelope value does not increase. Lean: `NewST.dual_envelope_refine`
(`JointRootCert/NewST.lean`). -/
theorem thm_ev9_ev12_symbolic_refine
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (ℓ : K)
    (Q : Finset M)
    (I : Finset Site)
    (q : ℕ)
    (lam : Site → ℝ)
    (τ : ℝ)
    (ν : K → ℝ)
    (hdual : ∀ (m : M), site m ∈ I → c m ℓ ≤ lam (site m) + τ + ∑ k, ν k * c m k)
    (m0 : M)
    (hm0 : site m0 ∈ I)
    (hm0Q : m0 ∉ Q)
    (hq : 1 ≤ q) :
      (∀ (m : M), site m ∈ I.erase (site m0) → c m ℓ ≤ lam (site m) + τ + ∑ k, ν k * c m k) ∧
        min (Bcap ℓ)
            (∑ m ∈ insert m0 Q, c m ℓ + ∑ i ∈ I.erase (site m0), lam i + (↑(q - 1) : ℝ) * τ +
              ∑ k, ν k * (Bcap k - ∑ m ∈ insert m0 Q, c m k)) ≤
          min (Bcap ℓ) (∑ m ∈ Q, c m ℓ + ∑ i ∈ I, lam i + (↑q : ℝ) * τ + ∑ k, ν k * (Bcap k - ∑ m ∈ Q, c m k)) :=
  @NewST.dual_envelope_refine M Site K _ _ _ site c Bcap ℓ Q I q lam τ ν hdual m0 hm0 hm0Q hq

/-- Companion to Theorem G.14 `thm:ev9-ev12-symbolic`: (b), the regret of an excluded completion is at
most any mixture over eligible swaps of the swap contrasts. Lean: `NewST.capacity_swap_regret`
(`JointRootCert/NewST.lean`). -/
theorem thm_ev9_ev12_symbolic_swap
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    {n : Type u_4}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype n]
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (D : ℕ)
    (Zc : Finset M)
    (a : M)
    (U : K → ℝ)
    (g : M → n → ℝ)
    (θ : n → ℝ)
    (ρ : Finset M → ℝ)
    (Vstar : ℝ)
    (hV : ∀ (Y : Finset M),
  a ∈ Y →
    Finset.card Y = D →
      Set.InjOn site (↑Y : Set M) → (∀ (k : K), ∑ m ∈ Y, c m k ≤ Bcap k) → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    (hcard : Finset.card Zc = D)
    (hinj : Set.InjOn site (↑Zc : Set M))
    (ha : a ∉ Zc)
    (hU : ∀ (k : K), ∑ m ∈ Zc, c m k ≤ U k)
    (EU : Finset M)
    (hEU : ∀ b ∈ EU, b ∈ Zc ∧ (∀ m ∈ Zc, m ≠ b → site m ≠ site a) ∧ ∀ (k : K), U k + c a k - c b k ≤ Bcap k)
    (w : M → ℝ)
    (hw0 : ∀ b ∈ EU, 0 ≤ w b)
    (hw1 : ∑ b ∈ EU, w b = 1) :
      (∑ m ∈ Zc, g m) ⬝ᵥ θ + ρ Zc - Vstar ≤ ∑ b ∈ EU, w b * ((g b - g a) ⬝ᵥ θ + ρ Zc - ρ (insert a (Zc.erase b))) :=
  @NewST.capacity_swap_regret M Site K n _ _ _ _ site c Bcap D Zc a U g θ ρ Vstar hV hcard hinj ha hU EU hEU w hw0 hw1

/-- Companion to Theorem G.14 `thm:ev9-ev12-symbolic`: (b), soundness of U_E(a, P) (three cases) with
validated envelopes. Lean: `CloseST.UE_sound` (`JointRootCert/CloseST.lean`). -/
theorem thm_ev9_ev12_symbolic_exchange
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    {n : Type u_4}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype n]
    [Fintype M]
    [Fintype Site]
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (D : ℕ)
    (g : M → n → ℝ)
    (h : (n → ℝ) → ℝ)
    (pen : M → ℝ)
    (a : M)
    (P : Finset M)
    (Uw : K → ℝ)
    (Uabs : K → ℝ)
    (Uβ : M → K → ℝ)
    (w : M → ℝ)
    (hc : ∀ (m : M) (k : K), 0 ≤ c m k)
    (θ : n → ℝ)
    (hh : ∀ (v : n → ℝ), v ⬝ᵥ θ ≤ h v)
    (ρ : Finset M → ℝ)
    (hρ : ∀ (Z : Finset M) (b : M), CloseST.Legal site c Bcap D Z → b ∈ Z → a ∉ Z → ρ Z - ρ (insert a (Z.erase b)) ≤ pen b)
    (Vstar : ℝ)
    (hV : ∀ (Y : Finset M), a ∈ Y → CloseST.Legal site c Bcap D Y → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    (hUw : CloseST.ValidEnv site c Bcap D P (CloseST.unusedSites site P) Uw)
    (hUabs : CloseST.ValidEnv site c Bcap D P ((CloseST.unusedSites site P).erase (site a)) Uabs)
    (hUβ : ∀ (β : M),
  site β = site a → CloseST.ValidEnv site c Bcap D (insert β P) ((CloseST.unusedSites site P).erase (site a)) (Uβ β))
    (hw : (CloseST.eligible c Bcap a P Uabs).Nonempty →
  (∀ b ∈ CloseST.eligible c Bcap a P Uabs, 0 ≤ w b) ∧ ∑ b ∈ CloseST.eligible c Bcap a P Uabs, w b = 1)
    (Z : Finset M)
    (hZ : CloseST.Legal site c Bcap D Z)
    (hPZ : P ⊆ Z)
    (haZ : a ∉ Z) :
      (↑((∑ m ∈ Z, g m) ⬝ᵥ θ + ρ Z - Vstar) : EReal) ≤ CloseST.UE site c Bcap D g h pen a P Uw Uabs Uβ w :=
  @CloseST.UE_sound M Site K n _ _ _ _ _ _ site c Bcap D g h pen a P Uw Uabs Uβ w hc θ hh ρ hρ Vstar hV hUw hUabs hUβ hw Z hZ hPZ haZ

/-- Companion to Theorem G.14 `thm:ev9-ev12-symbolic`: (b), soundness of U_E(a, P) with the envelopes
computed from dual multipliers. Lean: `CloseST.UE_dual_sound` (`JointRootCert/CloseST.lean`). -/
theorem thm_ev9_ev12_symbolic_exchange_dual
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    {n : Type u_4}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype n]
    [Fintype M]
    [Fintype Site]
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (D : ℕ)
    (g : M → n → ℝ)
    (h : (n → ℝ) → ℝ)
    (pen : M → ℝ)
    (a : M)
    (P : Finset M)
    (w : M → ℝ)
    (hc : ∀ (m : M) (k : K), 0 ≤ c m k)
    (θ : n → ℝ)
    (hh : ∀ (v : n → ℝ), v ⬝ᵥ θ ≤ h v)
    (ρ : Finset M → ℝ)
    (hρ : ∀ (Z : Finset M) (b : M), CloseST.Legal site c Bcap D Z → b ∈ Z → a ∉ Z → ρ Z - ρ (insert a (Z.erase b)) ≤ pen b)
    (Vstar : ℝ)
    (hV : ∀ (Y : Finset M), a ∈ Y → CloseST.Legal site c Bcap D Y → (∑ m ∈ Y, g m) ⬝ᵥ θ + ρ Y ≤ Vstar)
    (lamw : K → Site → ℝ)
    (lama : K → Site → ℝ)
    (τw : K → ℝ)
    (τa : K → ℝ)
    (νw : K → K → ℝ)
    (νa : K → K → ℝ)
    (lamβ : M → K → Site → ℝ)
    (τβ : M → K → ℝ)
    (νβ : M → K → K → ℝ)
    (hdw : CloseST.DualFeasible site c (CloseST.unusedSites site P) lamw τw νw)
    (hda : CloseST.DualFeasible site c ((CloseST.unusedSites site P).erase (site a)) lama τa νa)
    (hdβ : ∀ (β : M),
  site β = site a → CloseST.DualFeasible site c ((CloseST.unusedSites site P).erase (site a)) (lamβ β) (τβ β) (νβ β))
    (hw : (CloseST.eligible c Bcap a P
      (CloseST.envU c Bcap P ((CloseST.unusedSites site P).erase (site a)) (D - Finset.card P) lama τa νa)).Nonempty →
  (∀
      b ∈
        CloseST.eligible c Bcap a P
          (CloseST.envU c Bcap P ((CloseST.unusedSites site P).erase (site a)) (D - Finset.card P) lama τa νa),
      0 ≤ w b) ∧
    ∑
        b ∈
          CloseST.eligible c Bcap a P
            (CloseST.envU c Bcap P ((CloseST.unusedSites site P).erase (site a)) (D - Finset.card P) lama τa νa),
        w b =
      1)
    (Z : Finset M)
    (hZ : CloseST.Legal site c Bcap D Z)
    (hPZ : P ⊆ Z)
    (haZ : a ∉ Z) :
      (↑((∑ m ∈ Z, g m) ⬝ᵥ θ + ρ Z - Vstar) : EReal) ≤
        CloseST.UE site c Bcap D g h pen a P
          (CloseST.envU c Bcap P (CloseST.unusedSites site P) (D - Finset.card P) lamw τw νw)
          (CloseST.envU c Bcap P ((CloseST.unusedSites site P).erase (site a)) (D - Finset.card P) lama τa νa)
          (fun β =>
            CloseST.envU c Bcap (insert β P) ((CloseST.unusedSites site P).erase (site a)) (D - Finset.card (insert β P))
              (lamβ β) (τβ β) (νβ β))
          w :=
  @CloseST.UE_dual_sound M Site K n _ _ _ _ _ _ site c Bcap D g h pen a P w hc θ hh ρ hρ Vstar hV lamw lama τw τa νw νa lamβ τβ νβ hdw hda hdβ hw Z hZ hPZ haZ

/-! ### `prop:v12-composition`: Proposition G.15 (Sound optional-certificate composition (syn:v12-composition)) -/

/-- **Proposition G.15** `prop:v12-composition`: Sound optional-certificate composition (syn:v12-composition).

Manuscript: Let U_B(a, v) be the empirical-leader-capped conic bound of Theorem
`thm:observable-completeness-v12` and U_E(a, v) ∈ [−∞, +∞] any optional sound symbolic bound.
Replacing every node bound by Ũ(a, v) := min(U_B(a, v), U_E(a, v)) preserves both anytime
δ-soundness (whenever θ* ∈ Θ_t) and finite completeness.

Lean: `NewST.composition_sound` (`JointRootCert/NewST.lean`). The main theorem is soundness (the
minimum of two bounds dominating the regret dominates it); the companion is completeness: the
information floor of `thm:observable-completeness-v12`(a)(i) still holds for the composed bound.
The composed bound is the one used by the wrapper of `thm_observable_completeness_v12`. -/
theorem prop_v12_composition
    {r : EReal}
    {UB : EReal}
    {UE : EReal}
    (hB : r ≤ UB)
    (hE : r ≤ UE) :
      r ≤ min UB UE :=
  @NewST.composition_sound r UB UE hB hE

/-- Companion to Proposition G.15 `prop:v12-composition`: completeness: if the composed bound of an
active materialized terminal exceeds ε, some materialized terminal has J_t(x) > τ_t. Lean:
`NewST.composition_complete` (`JointRootCert/NewST.lean`). -/
theorem prop_v12_composition_complete
    {n : Type u_1}
    {X : Type u_2}
    [Fintype n]
    [DecidableEq n]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    (T : Finset X)
    (φ : X → n → ℝ)
    (m : n → ℝ)
    (cost : X → ℝ)
    {cmax : ℝ}
    {β : ℝ}
    {ε : ℝ}
    {ϑ : ℝ}
    (hc0 : ∀ x ∈ T, 0 < cost x)
    (hcmax : ∀ x ∈ T, cost x ≤ cmax)
    (hβ : 0 < β)
    (hε : 0 < ε)
    (hϑ1 : ϑ ≤ 1)
    {y : X}
    {z : X}
    (hy : y ∈ T)
    (hz : z ∈ T)
    (hbest : φ z ⬝ᵥ m ≤ φ y ⬝ᵥ m)
    {UB : ℝ}
    (UE : EReal)
    (hcap : UB ≤ (φ z - φ y) ⬝ᵥ m + β * √(qinv V (φ z - φ y)))
    (hact : (↑ε : EReal) < min (↑UB : EReal) UE) :
      ∃ x ∈ T, ϑ / cmax * Real.log (1 + ε ^ 2 / (4 * β ^ 2)) < 1 / cost x * Real.log (1 + qinv V (φ x)) :=
  @NewST.composition_complete n X _ _ V lam hV hlam T φ m cost cmax β ε ϑ hc0 hcmax hβ hε hϑ1 y z hy hz hbest UB UE hcap hact

/-! ### `v13-b-projector`: Lemma G.16 (Actual-update identity and monotonicity in the contrast space) -/

/-- **Lemma G.16** `v13-b-projector`: Actual-update identity and monotonicity in the contrast space.

Manuscript: For a contrast space S with basis W (k ≥ 1 columns), Σ_S(V) = Wᵀ V⁻¹ W, w_x = Wᵀ V⁻¹
φ_x, ν_x = φ_xᵀ V⁻¹ φ_x, η_S(x) = w_xᵀ Σ_S(V)⁻¹ w_x and I_S(V, x) = log(det Σ_S(V) / det Σ_S(V⁺))
with V⁺ = V + φ_x φ_xᵀ: Σ_S(V⁺) = Σ_S(V) − w_x w_xᵀ / (1 + ν_x); 0 ≤ η_S(x) ≤ ν_x; I_S(V, x) =
log((1 + ν_x) / (1 + ν_x − η_S(x))). The increment is unchanged by replacing W with another basis
of S. It vanishes exactly when Wᵀ V⁻¹ φ_x = 0. For S ⊆ S′, 0 ≤ I_S(V, x) ≤ I_{S′}(V, x) ≤ log(1 +
ν_x), with equality in the last inequality for S = ℝ^d.

Lean: `NewV13b.v13_b_projector` (`JointRootCert/NewV13b.lean`). As written, all clauses in one
theorem. V is symmetric with V ⪰ λI, λ > 0 (`Coercive`); a basis is a matrix W with injective
`mulVec`; S ⊆ S′ is range W ⊆ range W′. For an empty index type the determinants are 1 and the
increment is 0, the manuscript’s zero-space convention. -/
theorem v13_b_projector
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {k' : Type u_3}
    [Fintype k']
    [DecidableEq k']
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec)
    (φ : n → ℝ) :
      NewV13b.sig (V + Matrix.vecMulVec φ φ) W =
          NewV13b.sig V W - (1 + qinv V φ)⁻¹ • Matrix.vecMulVec (NewV13b.wvec V W φ) (NewV13b.wvec V W φ) ∧
        (0 ≤ NewV13b.eta V W φ ∧ NewV13b.eta V W φ ≤ qinv V φ) ∧
          NewV13b.cinfo V W φ = Real.log ((1 + qinv V φ) / (1 + qinv V φ - NewV13b.eta V W φ)) ∧
            (∀ (W' : Matrix n k' ℝ),
                Function.Injective W'.mulVec →
                  Set.range W'.mulVec = Set.range W.mulVec → NewV13b.cinfo V W' φ = NewV13b.cinfo V W φ) ∧
              (NewV13b.cinfo V W φ = 0 ↔ W.transpose.mulVec (V⁻¹.mulVec φ) = 0) ∧
                (∀ (W' : Matrix n k' ℝ),
                    Function.Injective W'.mulVec →
                      Set.range W.mulVec ⊆ Set.range W'.mulVec →
                        0 ≤ NewV13b.cinfo V W φ ∧
                          NewV13b.cinfo V W φ ≤ NewV13b.cinfo V W' φ ∧ NewV13b.cinfo V W' φ ≤ Real.log (1 + qinv V φ)) ∧
                  (Function.Surjective W.mulVec → NewV13b.cinfo V W φ = Real.log (1 + qinv V φ)) :=
  @NewV13b.v13_b_projector n _ _ k _ _ k' _ _ V lam hV hlam W hW φ

/-! ### `v13-b-floor`: Lemma G.17 (A positive contrast rate is available at every active terminal) -/

/-- **Lemma G.17** `v13-b-floor`: A positive contrast rate is available at every active terminal.

Manuscript: Let g = φ_z − φ_y ∈ S_t be the active-terminal contrast and q = gᵀ V⁻¹ g > 0. At least
one of x = y, z has η_{S_t}(x) ≥ q/4. Consequently at least one available query has J_{S_t}(V, x)
> T_t = a_*² / (4 b_t² c_{max,t} (1 + ν_{max,t})), where c_{max,t} and ν_{max,t} are the maxima of
the costs and leverages over the available terminals.

Lean: `NewV13b.v13_b_floor` (`JointRootCert/NewV13b.lean`). As written. “Active” is b_t‖g‖_{V⁻¹} >
a_*; `cmax`, `νmax` are any upper bounds of the costs and leverages of y and z (the maxima over
the available terminals are such bounds). Hypotheses the manuscript leaves implicit: c_x > 0 and
a_* > 0. -/
theorem v13_b_floor
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec)
    (φy : n → ℝ)
    (φz : n → ℝ)
    (hg : φz - φy ∈ Set.range W.mulVec)
    {a : ℝ}
    {b : ℝ}
    {cy : ℝ}
    {cz : ℝ}
    {cmax : ℝ}
    {νmax : ℝ}
    (ha : 0 < a)
    (hb : 0 < b)
    (hact : a < b * √(qinv V (φz - φy)))
    (hcy : 0 < cy)
    (hcz : 0 < cz)
    (hcy' : cy ≤ cmax)
    (hcz' : cz ≤ cmax)
    (hνy : qinv V φy ≤ νmax)
    (hνz : qinv V φz ≤ νmax) :
      a ^ 2 / (4 * b ^ 2 * cmax * (1 + νmax)) < NewV13b.crate V W φy cy ∨
        a ^ 2 / (4 * b ^ 2 * cmax * (1 + νmax)) < NewV13b.crate V W φz cz :=
  @NewV13b.v13_b_floor n _ _ k _ _ V lam hV hlam W hW φy φz hg a b cy cz cmax νmax ha hb hact hcy hcz hcy' hcz' hνy hνz

/-- Companion to Lemma G.17 `v13-b-floor`: first claim: one of x = y, z has η_{S_t}(x) ≥ q/4. Lean:
`NewV13b.v13_b_floor_eta` (`JointRootCert/NewV13b.lean`). -/
theorem v13_b_floor_eta
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec)
    (φy : n → ℝ)
    (φz : n → ℝ)
    (hg : φz - φy ∈ Set.range W.mulVec) :
      qinv V (φz - φy) / 4 ≤ NewV13b.eta V W φy ∨ qinv V (φz - φy) / 4 ≤ NewV13b.eta V W φz :=
  @NewV13b.v13_b_floor_eta n _ _ k _ _ V lam hV hlam W hW φy φz hg

/-! ### `v13-b-final-span`: Theorem G.18 (Pathwise accounting for adaptively changing contrast spaces) -/

/-- **Theorem G.18** `v13-b-final-span`: Pathwise accounting for adaptively changing contrast spaces.

Manuscript: Fix a finite run prefix with n post-initialization measurements. Let S_* be the span
of every S_t used at its measurement checkpoints, k_* = dim S_* ≤ d (a realized union, not an
input). If k_* > 0, choose any basis W_* and put Σ_*(V) = W_*ᵀ V⁻¹ W_*. Then the sum of the
first-query contrast increments of all measurement blocks is at most log(det Σ_*(V_0) / det
Σ_*(V_n)) ≤ k_* log(1 + nΛ), Λ = L²/λ, provided V_0 ⪰ λI and ‖φ_x‖₂ ≤ L. If k_* = 0, all local
contrast increments are zero. No independence, fixed prior choice of S_*, or nesting of the
successive spaces is required.

Lean: `NewV13b.v13_b_final_span` (`JointRootCert/NewV13b.lean`). As written. `F` is the set of
indices of first queries; `W_*` is a basis of any space containing every S_j (in particular of
their span), with k_* columns; the bases `W j` have arbitrary, varying dimensions. -/
theorem v13_b_final_span
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V0 : Matrix n n ℝ}
    {lam : ℝ}
    (hV0 : Coercive V0 lam)
    (hlam : 0 < lam)
    {Lsq : ℝ}
    (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ)
    (N : ℕ)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ}
    (hWs : Function.Injective Ws.mulVec)
    (F : Finset ℕ)
    (hF : F ⊆ Finset.range N)
    (r : ℕ → ℕ)
    (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j ∈ F, Function.Injective (W j).mulVec)
    (hsub : ∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) :
      ∑ j ∈ F, NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φ j) ≤
          Real.log ((NewV13b.sig V0 Ws).det / (NewV13b.sig (NewV13b.dsg V0 φ N) Ws).det) ∧
        Real.log ((NewV13b.sig V0 Ws).det / (NewV13b.sig (NewV13b.dsg V0 φ N) Ws).det) ≤
            (↑(Fintype.card k) : ℝ) * Real.log (1 + (↑N : ℝ) * Lsq / lam) ∧
          Fintype.card k ≤ Fintype.card n ∧ (IsEmpty k → ∀ j ∈ F, NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φ j) = 0) :=
  @NewV13b.v13_b_final_span n _ _ k _ _ V0 lam hV0 hlam Lsq hL φ N hφ Ws hWs F hF r W hW hsub

/-! ### `v13-b-termination`: Theorem G.19 (Contrast-directed completeness under validated checkpoint contracts) -/

/-- **Theorem G.19** `v13-b-termination`: Contrast-directed completeness under validated checkpoint contracts.

Manuscript: Assume the finite-DAG, sound outside-cover, realizable residual-free confidence,
recorded-data, rational arithmetic, positive bounded query cost, finite oracle response, and fresh
one-time expansion contracts, and include all required revealed terminal singleton contrasts in
the current space before each gate. Run the contrast safeguard with ε > 0, finite H, and no
external truncation budget. Every checkpoint completes in finite work, and a returned action is
correct on the simultaneous confidence event. For every finite prefix containing measurements,
with b̄ the largest confidence upper radius at its measurement checkpoints and k_* the realized
union rank, the measurement oracle cost satisfies C_meas ≤ 8H c_max² (1 + Λ) b̄² / (c_min a_*²) ·
k_* log(1 + nΛ), a_* = 3ε/4. If b_t² ≤ B_0 + B_1 log(1 + n) with B_0 > 0, B_1 ≥ 0, the protocol
terminates: with K_{k_*} = 8H c_max² (1 + Λ)(B_0 + B_1) / (c_min² a_*²) · k_* {1 + log(1 + Λ)}, n
< 256 K_{k_*}²; substituting d for k_* gives a uniform bound. With simultaneous coverage
probability at least 1 − δ, the unbudgeted rule is uniformly δ-correct.

Lean: `FinalV13.v13_b_contract` (`JointRootCert/FinalV13.lean`). Proved in contract form, apart
from one clause. Not formalised: “every checkpoint completes in finite work” and the
rational-arithmetic contract (they need a cost model). The main theorem is the contract form for a
general symmetric V_0 ⪰ λI: the confidence contract is the supplied event P(∃ t, ‖θ* − θ̂_t‖_{V_t}
> b_t) ≤ δ, and the conclusions are δ-correctness of any stop, the cost bound on every prefix, and
the impossibility of an infinite gate-accepted measurement sequence. The companion `_run` is one
run-level statement for the protocol as a state machine over the finite DAG (`FinalV13.VProto`:
stop, measure a gate-passing terminal, or expand an active frontier node once; blocks of at most H
measurements): termination with a first stop step T ≤ 256 K_d² + |Nd|, the sample bound, the cost
bound for every prefix, (ε, δ)-correctness and progress. At run level only the uniform constant
K_d is stated; the bound with the realised rank k_* is the companion `_sample_bound`. The
validated checkpoint data and the sound outside cover at stopping checkpoints are contracts, as in
the manuscript. Other companions: the ridge model with the confidence contract derived; a general
verified gate radius b_t ≥ β_t; the cost bound; the legal next step; soundness of a stop on the
confidence event; a concrete run (its probability space is a single point). -/
theorem v13_b_termination
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {Ω : Type u_2}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {V0 : Matrix n n ℝ}
    {lam : ℝ}
    {δ : ℝ}
    {ε : ℝ}
    {Lsq : ℝ}
    (hV0 : Coercive V0 lam)
    (hlam : 0 < lam)
    (hε : 0 ≤ ε)
    (hL : 0 ≤ Lsq)
    {φ : ℕ → Ω → n → ℝ}
    (hφL : ∀ (s : ℕ) (ω : Ω), φ s ω ⬝ᵥ φ s ω ≤ Lsq)
    (θs : n → ℝ)
    (θh : Ω → ℕ → n → ℝ)
    (b : Ω → ℕ → ℝ)
    (hconf : (μ : Set Ω → ENNReal) {ω | ∃ t, b ω t < √((θs - θh ω t) ⬝ᵥ (NewV13b.dsg V0 (fun s => φ s ω) t).mulVec (θs - θh ω t))} ≤
  ENNReal.ofReal δ)
    {Tm : Type u_3}
    {Act : Type u_4}
    {Fr : Type u_5}
    (mean : Tm → ℝ)
    (under : Act → Tm → Prop)
    (feat : Tm → n → ℝ)
    (hlin : ∀ (z : Tm), mean z = feat z ⬝ᵥ θs)
    (stop : Ω → ℕ → Prop)
    (act : Ω → ℕ → Act)
    (lead : Ω → ℕ → Tm)
    (mat : Ω → ℕ → Tm → Prop)
    (Ucap : Ω → ℕ → Tm → ℝ)
    (Ufr : Ω → ℕ → Fr → ℝ)
    (hlead : ∀ (ω : Ω) (t : ℕ), stop ω t → under (act ω t) (lead ω t) ∧ mat ω t (lead ω t))
    (hcap : ∀ (ω : Ω) (t : ℕ),
  stop ω t →
    ∀ (z : Tm),
      mat ω t z →
        ¬under (act ω t) z →
          (feat z - feat (lead ω t)) ⬝ᵥ θh ω t +
                b ω t * √(qinv (NewV13b.dsg V0 (fun s => φ s ω) t) (feat z - feat (lead ω t))) ≤
              Ucap ω t z ∧
            Ucap ω t z ≤ ε)
    (hcover : ∀ (ω : Ω) (t : ℕ),
  stop ω t →
    (θs - θh ω t) ⬝ᵥ (NewV13b.dsg V0 (fun s => φ s ω) t).mulVec (θs - θh ω t) ≤ b ω t ^ 2 →
      ∀ (z : Tm), ¬mat ω t z → ¬under (act ω t) z → ∃ v, mean z - mean (lead ω t) ≤ Ufr ω t v)
    (hfr : ∀ (ω : Ω) (t : ℕ), stop ω t → ∀ (v : Fr), Ufr ω t v ≤ ε) :
      (μ : Set Ω → ENNReal)
            {ω | ∃ t, stop ω t ∧ ∃ a' z', under a' z' ∧ ∀ (z : Tm), under (act ω t) z → mean z + ε < mean z'} ≤
          ENNReal.ofReal δ ∧
        (∀ (ω : Ω) (N kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (F : Finset ℕ) (r : ℕ → ℕ) (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
            (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a bbar : ℝ) (bg cmt νmt : ℕ → ℝ),
            Function.Injective Ws.mulVec →
              F ⊆ Finset.range N →
                (∀ j ∈ F, Function.Injective (W j).mulVec) →
                  (∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) →
                    0 < cmin →
                      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
                        (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
                          0 < a →
                            (∀ f ∈ F, 0 < bg f ∧ bg f ≤ bbar) →
                              (∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax) →
                                (∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
                                  (∀ f ∈ F,
                                      a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
                                        NewV13b.crate (NewV13b.dsg V0 (fun s => φ s ω) f) (W f) (φ f ω) (c f)) →
                                    ∑ j ∈ Finset.range N, c j ≤
                                      8 * (↑H : ℝ) * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
                                        ((↑kk : ℝ) * Real.log (1 + (↑N : ℝ) * Lsq / lam))) ∧
          ∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ)
            (g : ℕ → ℕ) (a B0 B1 : ℝ) (bg cmt νmt : ℕ → ℝ),
            (∀ (j : ℕ), first j → Function.Injective (W j).mulVec) →
              0 < cmin →
                (∀ (j : ℕ), cmin ≤ c j ∧ c j ≤ cmax) →
                  (∀ (j : ℕ), first (g j) ∧ g j ≤ j ∧ j < g j + H) →
                    0 < a →
                      0 < B0 →
                        0 ≤ B1 →
                          (∀ (f : ℕ), first f → 0 < bg f ∧ bg f ^ 2 ≤ B0 + B1 * Real.log (1 + (↑f : ℝ))) →
                            (∀ (f : ℕ), first f → 0 < cmt f ∧ cmt f ≤ cmax) →
                              (∀ (f : ℕ), first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
                                (∀ (f : ℕ),
                                    first f →
                                      a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
                                        NewV13b.crate (NewV13b.dsg V0 (fun s => φ s ω) f) (W f) (φ f ω) (c f)) →
                                  False :=
  @FinalV13.v13_b_contract n _ _ Ω m0 μ V0 lam δ ε Lsq hV0 hlam hε hL φ hφL θs θh b hconf Tm Act Fr mean under feat hlin stop act lead mat Ucap Ufr hlead hcap hcover hfr

/-- Companion to Theorem G.19 `v13-b-termination`: one run-level statement for the protocol state
machine: termination with T ≤ 256 K_d² + |Nd|, sample bound, cost bound, (ε, δ)-correctness,
progress. Lean: `FinalV13.v13_b_run_complete` (`JointRootCert/FinalV13.lean`). -/
theorem v13_b_termination_run
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {Nd : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Inhabited Nd]
    [Fintype Nd]
    (S : FinalV13.VProto n Nd)
    (mv : Ω → ℕ → FinalV13.Move Nd Nd)
    (ck : Ω → ℕ → FinalV13.VCk n Nd)
    (hrun : ∀ (ω : Ω) (i : ℕ), (∀ j < i, mv ω j ≠ FinalV13.Move.stop) → S.LegalAt (mv ω) (ck ω) i)
    {δ : ℝ}
    (θs : n → ℝ)
    (θh : Ω → ℕ → n → ℝ)
    (hconf : (μ : Set Ω → ENNReal)
    {ω | ∃ i, mv ω i = FinalV13.Move.stop ∧ (ck ω i).b < √((θs - θh ω i) ⬝ᵥ (S.runV (mv ω) i).mulVec (θs - θh ω i))} ≤
  ENNReal.ofReal δ)
    {Act : Type u_4}
    (mean : Nd → ℝ)
    (under : Act → Nd → Prop)
    (act : Ω → ℕ → Act)
    (hsound : ∀ (ω : Ω) (i : ℕ),
  mv ω i = FinalV13.Move.stop →
    (∀ j < i, mv ω j ≠ FinalV13.Move.stop) → S.StopSound (ck ω i) (S.runV (mv ω) i) θs (θh ω i) mean under (act ω i)) :
      (∀ (ω : Ω),
          ∃ T,
            mv ω T = FinalV13.Move.stop ∧
              (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧
                S.Enabled (ck ω T) FinalV13.Move.stop ∧
                  (↑T : ℝ) ≤ S.Nmax + (↑(Fintype.card Nd) : ℝ) ∧
                    (1 ≤ FinalV13.mcount (mv ω) T → (↑(FinalV13.mcount (mv ω) T) : ℝ) < S.Nmax) ∧
                      ∀ T' ≤ T,
                        ∀ (kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (bbar : ℝ),
                          Function.Injective Ws.mulVec →
                            (∀ i < T', (mv ω i).isFirst → Set.range (ck ω i).W.mulVec ⊆ Set.range Ws.mulVec) →
                              (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
                                ∑ s ∈ Finset.range T', FinalV13.Move.val S.cost 0 (mv ω s) ≤
                                  8 * (↑S.H : ℝ) * S.cmax ^ 2 * (1 + S.Lsq / S.lam) * bbar ^ 2 /
                                      (S.cmin * (3 * S.ε / 4) ^ 2) *
                                    ((↑kk : ℝ) * Real.log (1 + (↑(FinalV13.mcount (mv ω) T') : ℝ) * S.Lsq / S.lam))) ∧
        (μ : Set Ω → ENNReal)
              {ω |
                ∃ T,
                  mv ω T = FinalV13.Move.stop ∧
                    (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧
                      ∃ a' z', under a' z' ∧ ∀ (z : Nd), under (act ω T) z → mean z + S.ε < mean z'} ≤
            ENNReal.ofReal δ ∧
          ∀ (D : FinalV13.VCk n Nd) (V : Matrix n n ℝ) (nm : ℕ) (expd : Nd → Prop),
            Coercive V S.lam →
              S.CkValid D V nm expd →
                S.Enabled D FinalV13.Move.stop ∨
                  (∃ x, S.Enabled D (FinalV13.Move.first x)) ∨ ∃ z, S.Enabled D (FinalV13.Move.expand z) :=
  @FinalV13.v13_b_run_complete n _ _ Nd Ω m0 μ _ _ S mv ck hrun δ θs θh hconf Act mean under act hsound

/-- Companion to Theorem G.19 `v13-b-termination`: the run-level statement in the ridge model (V_0 =
λI, conditionally sub-Gaussian noise), with the confidence contract derived. Lean:
`FinalV13.v13_b_run_ridge` (`JointRootCert/FinalV13.lean`). -/
theorem v13_b_termination_run_ridge
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {n : Type u_2}
    [Fintype n]
    [DecidableEq n]
    {Nd : Type u_3}
    [Inhabited Nd]
    [Fintype Nd]
    [MeasureTheory.IsProbabilityMeasure μ]
    (S : FinalV13.VProto n Nd)
    (hV0 : S.V0 = S.lam • 1)
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {σ : ℝ}
    {δ : ℝ}
    {B : ℝ}
    (hσ : 0 < σ)
    (hδ : 0 < δ)
    (hB : 0 ≤ B)
    (mv : Ω → ℕ → FinalV13.Move Nd Nd)
    (ck : Ω → ℕ → FinalV13.VCk n Nd)
    (hrun : ∀ (ω : Ω) (i : ℕ), (∀ j < i, mv ω j ≠ FinalV13.Move.stop) → S.LegalAt (mv ω) (ck ω) i)
    (hφ : ∀ (j : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) j] fun ω => S.feat (FinalV13.mq (mv ω) j))
    {η : ℕ → Ω → ℝ}
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hsub : ∀ (s : ℕ), CondSubG μ ((↑ℱ : ℕ → MeasurableSpace Ω) s) (η s) σ)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ 2)
    (hrad : ∀ (ω : Ω) (i : ℕ),
  mv ω i = FinalV13.Move.stop →
    CloseV13.ridgeBeta S.lam σ δ B (fun j ω => S.feat (FinalV13.mq (mv ω) j)) (FinalV13.mcount (mv ω) i) ω ≤ (ck ω i).b)
    {Act : Type u_4}
    (mean : Nd → ℝ)
    (under : Act → Nd → Prop)
    (act : Ω → ℕ → Act)
    (hsound : ∀ (ω : Ω) (i : ℕ),
  mv ω i = FinalV13.Move.stop →
    (∀ j < i, mv ω j ≠ FinalV13.Move.stop) →
      S.StopSound (ck ω i) (S.runV (mv ω) i) θs
        (CloseV13.ridgeEst S.lam (fun j ω => S.feat (FinalV13.mq (mv ω) j)) η θs (FinalV13.mcount (mv ω) i) ω) mean
        under (act ω i)) :
      (∀ (ω : Ω),
          ∃ T,
            mv ω T = FinalV13.Move.stop ∧
              (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧
                S.Enabled (ck ω T) FinalV13.Move.stop ∧
                  (↑T : ℝ) ≤ S.Nmax + (↑(Fintype.card Nd) : ℝ) ∧
                    (1 ≤ FinalV13.mcount (mv ω) T → (↑(FinalV13.mcount (mv ω) T) : ℝ) < S.Nmax) ∧
                      ∀ T' ≤ T,
                        ∀ (kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (bbar : ℝ),
                          Function.Injective Ws.mulVec →
                            (∀ i < T', (mv ω i).isFirst → Set.range (ck ω i).W.mulVec ⊆ Set.range Ws.mulVec) →
                              (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
                                ∑ s ∈ Finset.range T', FinalV13.Move.val S.cost 0 (mv ω s) ≤
                                  8 * (↑S.H : ℝ) * S.cmax ^ 2 * (1 + S.Lsq / S.lam) * bbar ^ 2 /
                                      (S.cmin * (3 * S.ε / 4) ^ 2) *
                                    ((↑kk : ℝ) * Real.log (1 + (↑(FinalV13.mcount (mv ω) T') : ℝ) * S.Lsq / S.lam))) ∧
        (μ : Set Ω → ENNReal)
            {ω |
              ∃ T,
                mv ω T = FinalV13.Move.stop ∧
                  (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧
                    ∃ a' z', under a' z' ∧ ∀ (z : Nd), under (act ω T) z → mean z + S.ε < mean z'} ≤
          ENNReal.ofReal δ :=
  @FinalV13.v13_b_run_ridge Ω m0 μ n _ _ Nd _ _ _ S hV0 ℱ σ δ B hσ hδ hB mv ck hrun hφ η hη hsub θs hθ hrad Act mean under act hsound

/-- Companion to Theorem G.19 `v13-b-termination`: the ridge model with a general verified gate radius
b_t ≥ β_t: δ-correctness, cost bound, no infinite gate-accepted sequence. Lean:
`FinalV13.v13_b_delta_complete_gate` (`JointRootCert/FinalV13.lean`). -/
theorem v13_b_termination_gate
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {Ω : Type u_2}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Nonempty n]
    [MeasureTheory.IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {σ : ℝ}
    {lam : ℝ}
    {δ : ℝ}
    {B : ℝ}
    {ε : ℝ}
    {Lsq : ℝ}
    (hσ : 0 < σ)
    (hlam : 0 < lam)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hB : 0 ≤ B)
    (hε : 0 ≤ ε)
    (hL : 0 ≤ Lsq)
    {η : ℕ → Ω → ℝ}
    {φ : ℕ → Ω → n → ℝ}
    (hφL : ∀ (s : ℕ) (ω : Ω), φ s ω ⬝ᵥ φ s ω ≤ Lsq)
    (θs : n → ℝ)
    (hθ : θs ⬝ᵥ θs ≤ B ^ 2)
    (hφ : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) s] (φ s))
    (hη : ∀ (s : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (s + 1)] (η s))
    (hsub : ∀ (s : ℕ), CondSubG μ ((↑ℱ : ℕ → MeasurableSpace Ω) s) (η s) σ)
    {Tm : Type u_3}
    {Act : Type u_4}
    {Fr : Type u_5}
    (mean : Tm → ℝ)
    (under : Act → Tm → Prop)
    (feat : Tm → n → ℝ)
    (hlin : ∀ (z : Tm), mean z = feat z ⬝ᵥ θs)
    (stop : Ω → ℕ → Prop)
    (act : Ω → ℕ → Act)
    (lead : Ω → ℕ → Tm)
    (mat : Ω → ℕ → Tm → Prop)
    (b : Ω → ℕ → ℝ)
    (Ucap : Ω → ℕ → Tm → ℝ)
    (Ufr : Ω → ℕ → Fr → ℝ)
    (hb : ∀ (ω : Ω) (t : ℕ), stop ω t → CloseV13.ridgeBeta lam σ δ B φ t ω ≤ b ω t)
    (hlead : ∀ (ω : Ω) (t : ℕ), stop ω t → under (act ω t) (lead ω t) ∧ mat ω t (lead ω t))
    (hcap : ∀ (ω : Ω) (t : ℕ),
  stop ω t →
    ∀ (z : Tm),
      mat ω t z →
        ¬under (act ω t) z →
          (feat z - feat (lead ω t)) ⬝ᵥ CloseV13.ridgeEst lam φ η θs t ω +
                b ω t * √(qinv (CloseV13.ridgeV lam φ t ω) (feat z - feat (lead ω t))) ≤
              Ucap ω t z ∧
            Ucap ω t z ≤ ε)
    (hcover : ∀ (ω : Ω) (t : ℕ),
  stop ω t →
    (θs - CloseV13.ridgeEst lam φ η θs t ω) ⬝ᵥ
          (CloseV13.ridgeV lam φ t ω).mulVec (θs - CloseV13.ridgeEst lam φ η θs t ω) ≤
        b ω t ^ 2 →
      ∀ (z : Tm), ¬mat ω t z → ¬under (act ω t) z → ∃ v, mean z - mean (lead ω t) ≤ Ufr ω t v)
    (hfr : ∀ (ω : Ω) (t : ℕ), stop ω t → ∀ (v : Fr), Ufr ω t v ≤ ε) :
      (μ : Set Ω → ENNReal)
            {ω | ∃ t, stop ω t ∧ ∃ a' z', under a' z' ∧ ∀ (z : Tm), under (act ω t) z → mean z + ε < mean z'} ≤
          ENNReal.ofReal δ ∧
        (∀ (ω : Ω) (N kk : ℕ) (Ws : Matrix n (Fin kk) ℝ) (F : Finset ℕ) (r : ℕ → ℕ) (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
            (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (a bbar : ℝ) (bg cmt νmt : ℕ → ℝ),
            Function.Injective Ws.mulVec →
              F ⊆ Finset.range N →
                (∀ j ∈ F, Function.Injective (W j).mulVec) →
                  (∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) →
                    0 < cmin →
                      (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
                        (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
                          0 < a →
                            (∀ f ∈ F, CloseV13.ridgeBeta lam σ δ B φ f ω ≤ bg f ∧ bg f ≤ bbar) →
                              (∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax) →
                                (∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
                                  (∀ f ∈ F,
                                      a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
                                        NewV13b.crate (CloseV13.ridgeV lam φ f ω) (W f) (φ f ω) (c f)) →
                                    ∑ j ∈ Finset.range N, c j ≤
                                      8 * (↑H : ℝ) * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
                                        ((↑kk : ℝ) * Real.log (1 + (↑N : ℝ) * Lsq / lam))) ∧
          (∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ)
              (g : ℕ → ℕ) (a B0 B1 : ℝ) (bg cmt νmt : ℕ → ℝ),
              (∀ (j : ℕ), first j → Function.Injective (W j).mulVec) →
                0 < cmin →
                  (∀ (j : ℕ), cmin ≤ c j ∧ c j ≤ cmax) →
                    (∀ (j : ℕ), first (g j) ∧ g j ≤ j ∧ j < g j + H) →
                      0 < a →
                        0 < B0 →
                          0 ≤ B1 →
                            (∀ (f : ℕ),
                                first f →
                                  CloseV13.ridgeBeta lam σ δ B φ f ω ≤ bg f ∧ bg f ^ 2 ≤ B0 + B1 * Real.log (1 + (↑f : ℝ))) →
                              (∀ (f : ℕ), first f → 0 < cmt f ∧ cmt f ≤ cmax) →
                                (∀ (f : ℕ), first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
                                  (∀ (f : ℕ),
                                      first f →
                                        a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
                                          NewV13b.crate (CloseV13.ridgeV lam φ f ω) (W f) (φ f ω) (c f)) →
                                    False) ∧
            ∀ (ω : Ω) (first : ℕ → Prop) (r : ℕ → ℕ) (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ) (c : ℕ → ℝ) (cmin cmax : ℝ)
              (H : ℕ) (g : ℕ → ℕ) (a : ℝ) (bg cmt νmt : ℕ → ℝ),
              (∀ (j : ℕ), first j → Function.Injective (W j).mulVec) →
                0 < cmin →
                  (∀ (j : ℕ), cmin ≤ c j ∧ c j ≤ cmax) →
                    (∀ (j : ℕ), first (g j) ∧ g j ≤ j ∧ j < g j + H) →
                      0 < a →
                        (∀ (f : ℕ),
                            first f →
                              CloseV13.ridgeBeta lam σ δ B φ f ω ≤ bg f ∧ bg f ≤ CloseV13.ridgeBeta lam σ δ B φ f ω + 1) →
                          (∀ (f : ℕ), first f → 0 < cmt f ∧ cmt f ≤ cmax) →
                            (∀ (f : ℕ), first f → 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam) →
                              (∀ (f : ℕ),
                                  first f →
                                    a ^ 2 / (4 * bg f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤
                                      NewV13b.crate (CloseV13.ridgeV lam φ f ω) (W f) (φ f ω) (c f)) →
                                False :=
  @FinalV13.v13_b_delta_complete_gate n _ _ Ω m0 μ _ _ ℱ σ lam δ B ε Lsq hσ hlam hδ0 hδ1 hB hε hL η φ hφL θs hθ hφ hη hsub Tm Act Fr mean under feat hlin stop act lead mat b Ucap Ufr hb hlead hcap hcover hfr

/-- Companion to Theorem G.19 `v13-b-termination`: the measurement-cost bound for a prefix grouped in
blocks of at most H measurements. Lean: `NewV13b.v13_b_cost` (`JointRootCert/NewV13b.lean`). -/
theorem v13_b_termination_cost
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V0 : Matrix n n ℝ}
    {lam : ℝ}
    (hV0 : Coercive V0 lam)
    (hlam : 0 < lam)
    {Lsq : ℝ}
    (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ)
    (N : ℕ)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ}
    (hWs : Function.Injective Ws.mulVec)
    (F : Finset ℕ)
    (hF : F ⊆ Finset.range N)
    (r : ℕ → ℕ)
    (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j ∈ F, Function.Injective (W j).mulVec)
    (hsub : ∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec)
    (c : ℕ → ℝ)
    {cmin : ℝ}
    {cmax : ℝ}
    (hcmin : 0 < cmin)
    (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ)
    (g : ℕ → ℕ)
    (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a : ℝ}
    {bbar : ℝ}
    (ha : 0 < a)
    (b : ℕ → ℝ)
    (cmt : ℕ → ℝ)
    (νmt : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ≤ bbar)
    (hcmt : ∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax)
    (hνmt : ∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam)
    (hacc : ∀ f ∈ F, a ^ 2 / (4 * b f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤ NewV13b.crate (NewV13b.dsg V0 φ f) (W f) (φ f) (c f)) :
      ∑ j ∈ Finset.range N, c j ≤
        8 * (↑H : ℝ) * cmax ^ 2 * (1 + Lsq / lam) * bbar ^ 2 / (cmin * a ^ 2) *
          ((↑(Fintype.card k) : ℝ) * Real.log (1 + (↑N : ℝ) * Lsq / lam)) :=
  @NewV13b.v13_b_cost n _ _ k _ _ V0 lam hV0 hlam Lsq hL φ N hφ Ws hWs F hF r W hW hsub c cmin cmax hcmin hc H g hg a bbar ha b cmt νmt hb hcmt hνmt hacc

/-- Companion to Theorem G.19 `v13-b-termination`: the sample bound n < 256 K_{k_*}² with the realised
rank, and with d in place of k_*. Lean: `NewV13b.v13_b_sample_bound`
(`JointRootCert/NewV13b.lean`). -/
theorem v13_b_termination_sample_bound
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V0 : Matrix n n ℝ}
    {lam : ℝ}
    (hV0 : Coercive V0 lam)
    (hlam : 0 < lam)
    {Lsq : ℝ}
    (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ)
    (N : ℕ)
    (hN : 1 ≤ N)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ}
    (hWs : Function.Injective Ws.mulVec)
    (F : Finset ℕ)
    (hF : F ⊆ Finset.range N)
    (r : ℕ → ℕ)
    (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j ∈ F, Function.Injective (W j).mulVec)
    (hsub : ∀ j ∈ F, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec)
    (c : ℕ → ℝ)
    {cmin : ℝ}
    {cmax : ℝ}
    (hcmin : 0 < cmin)
    (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ)
    (g : ℕ → ℕ)
    (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a : ℝ}
    {B0 : ℝ}
    {B1 : ℝ}
    (ha : 0 < a)
    (hB0 : 0 < B0)
    (hB1 : 0 ≤ B1)
    (b : ℕ → ℝ)
    (cmt : ℕ → ℝ)
    (νmt : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + (↑N : ℝ)))
    (hcmt : ∀ f ∈ F, 0 < cmt f ∧ cmt f ≤ cmax)
    (hνmt : ∀ f ∈ F, 0 ≤ νmt f ∧ νmt f ≤ Lsq / lam)
    (hacc : ∀ f ∈ F, a ^ 2 / (4 * b f ^ 2 * cmt f * (1 + νmt f)) / 2 ≤ NewV13b.crate (NewV13b.dsg V0 φ f) (W f) (φ f) (c f)) :
      (↑N : ℝ) <
          256 *
            (8 * (↑H : ℝ) * cmax ^ 2 * (1 + Lsq / lam) * (B0 + B1) / (cmin ^ 2 * a ^ 2) *
                ((↑(Fintype.card k) : ℝ) * (1 + Real.log (1 + Lsq / lam)))) ^
              2 ∧
        (↑N : ℝ) <
          256 *
            (8 * (↑H : ℝ) * cmax ^ 2 * (1 + Lsq / lam) * (B0 + B1) / (cmin ^ 2 * a ^ 2) *
                ((↑(Fintype.card n) : ℝ) * (1 + Real.log (1 + Lsq / lam)))) ^
              2 :=
  @NewV13b.v13_b_sample_bound n _ _ k _ _ V0 lam hV0 hlam Lsq hL φ N hN hφ Ws hWs F hF r W hW hsub c cmin cmax hcmin hc H g hg a B0 B1 ha hB0 hB1 b cmt νmt hb hcmt hνmt hacc

/-- Companion to Theorem G.19 `v13-b-termination`: at every checkpoint a legal step exists: stop,
measure a terminal passing the gate, or expand an active frontier node. Lean:
`CloseV13.v13_b_legal_next_step` (`JointRootCert/CloseV13.lean`). -/
theorem v13_b_termination_legal_next_step
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    {W : Matrix n k ℝ}
    (hW : Function.Injective W.mulVec)
    {Nd : Type u_3}
    (term : Nd → Prop)
    (φ : Nd → n → ℝ)
    (c : Nd → ℝ)
    (y : Nd)
    (hy : term y)
    {ε : ℝ}
    {b : ℝ}
    {cmax : ℝ}
    {νmax : ℝ}
    (hε : 0 < ε)
    (hb : 0 < b)
    (hc : ∀ (x : Nd), term x → 0 < c x ∧ c x ≤ cmax)
    (hν : ∀ (x : Nd), term x → qinv V (φ x) ≤ νmax)
    (hS : ∀ (z : Nd), term z → φ z - φ y ∈ Set.range W.mulVec)
    (U : Nd → ℝ)
    (dm : Nd → ℝ)
    (hcap : ∀ (z : Nd), term z → U z ≤ dm z + b * √(qinv V (φ z - φ y)) + ε / 8)
    (hlead : ∀ (z : Nd), term z → dm z ≤ ε / 8)
    (L : Nd → ℝ)
    (hL : ∀ (x : Nd), L x ≤ NewV13b.crate V W (φ x) (c x))
    (hw : ∀ (x : Nd), NewV13b.crate V W (φ x) (c x) - L x ≤ CloseV13.floorT (3 * ε / 4) b cmax νmax / 8) :
      (∀ (z : Nd),
          term z →
            ε < U z →
              7 * CloseV13.floorT (3 * ε / 4) b cmax νmax / 8 < L y ∨ 7 * CloseV13.floorT (3 * ε / 4) b cmax νmax / 8 < L z) ∧
        ((∀ (x : Nd), term x → L x < CloseV13.floorT (3 * ε / 4) b cmax νmax / 2) → ∀ (z : Nd), ε < U z → ¬term z) ∧
          ((∀ (z : Nd), U z ≤ ε) ∨ (∃ x, term x ∧ CloseV13.floorT (3 * ε / 4) b cmax νmax / 2 ≤ L x) ∨ ∃ z, ¬term z ∧ ε < U z) :=
  @CloseV13.v13_b_legal_next_step n _ _ k _ _ V lam hV hlam W hW Nd term φ c y hy ε b cmax νmax hε hb hc hν hS U dm hcap hlead L hL hw

/-- Companion to Theorem G.19 `v13-b-termination`: a returned action is ε-optimal on the confidence
event when the stopping check passes. Lean: `CloseV13.v13_b_sound`
(`JointRootCert/CloseV13.lean`). -/
theorem v13_b_termination_sound
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {V : Matrix n n ℝ}
    {lam : ℝ}
    (hV : Coercive V lam)
    (hlam : 0 < lam)
    {Tm : Type u_3}
    {Act : Type u_4}
    {Fr : Type u_5}
    (mean : Tm → ℝ)
    (under : Act → Tm → Prop)
    (mat : Tm → Prop)
    (φ : Tm → n → ℝ)
    (θ : n → ℝ)
    (θh : n → ℝ)
    (hlin : ∀ (z : Tm), mat z → mean z = φ z ⬝ᵥ θ)
    {b : ℝ}
    {ε : ℝ}
    (hb : 0 ≤ b)
    (hε : 0 ≤ ε)
    (hconf : (θ - θh) ⬝ᵥ V.mulVec (θ - θh) ≤ b ^ 2)
    (a : Act)
    (y : Tm)
    (hya : under a y)
    (hym : mat y)
    (Ucap : Tm → ℝ)
    (hcap : ∀ (z : Tm), mat z → ¬under a z → (φ z - φ y) ⬝ᵥ θh + b * √(qinv V (φ z - φ y)) ≤ Ucap z)
    (hstopT : ∀ (z : Tm), mat z → ¬under a z → Ucap z ≤ ε)
    (Ufr : Fr → ℝ)
    (hcover : ∀ (z : Tm), ¬mat z → ¬under a z → ∃ v, mean z - mean y ≤ Ufr v)
    (hstopF : ∀ (v : Fr), Ufr v ≤ ε)
    (a' : Act)
    (z' : Tm) :
      under a' z' → ∃ z, under a z ∧ mean z' ≤ mean z + ε :=
  @CloseV13.v13_b_sound n _ _ V lam hV hlam Tm Act Fr mean under mat φ θ θh hlin b ε hb hε hconf a y hya hym Ucap hcap hstopT Ufr hcover hstopF a' z'

/-- Companion to Theorem G.19 `v13-b-termination`: a concrete run satisfying every hypothesis of the
run-level statement. Lean: `FinalV13.demoRun_complete` (`JointRootCert/FinalV13.lean`). -/
theorem v13_b_termination_instance
    (μ : MeasureTheory.Measure Unit)
    (δ : ℝ) :
      (∃ T,
          FinalV13.demoMv T = FinalV13.Move.stop ∧
            (∀ j < T, FinalV13.demoMv j ≠ FinalV13.Move.stop) ∧
              FinalV13.demoS.Enabled (FinalV13.demoCk T) FinalV13.Move.stop ∧ T = 2 ∧ FinalV13.mcount FinalV13.demoMv T = 1) ∧
        (μ : Set Unit → ENNReal)
            {_ω |
              ∃ T,
                FinalV13.demoMv T = FinalV13.Move.stop ∧
                  (∀ j < T, FinalV13.demoMv j ≠ FinalV13.Move.stop) ∧
                    ∃ a' z',
                      FinalV13.demoUnder a' z' ∧
                        ∀ (z : Fin 3),
                          FinalV13.demoUnder true z →
                            FinalV13.demoS.feat z ⬝ᵥ FinalV13.demoθ + FinalV13.demoS.ε <
                              FinalV13.demoS.feat z' ⬝ᵥ FinalV13.demoθ} ≤
          ENNReal.ofReal δ :=
  @FinalV13.demoRun_complete μ δ

/-! ### `prop:panel-confidence`: Proposition G.20 (Raw-panel cancellation and confidence) -/

/-- **Proposition G.20** `prop:panel-confidence`: Raw-panel cancellation and confidence.

Manuscript: A_p ⪰ 0, A_p 1 = 0, A_p C_p A_p = A_p. Consequently z_t = B_{p_t} ξ + ζ_t with
conditional moment proxy E[e^{vᵀζ_t} | F_{t−1}] ≤ e^{vᵀ B_{p_t} v / 2}. Moreover v ∈ ker B_p iff
X_p v is constant across the panel. Given λ > 0, a public center ξ_0 and ‖ξ − ξ_0‖ ≤ R, put G_n =
λI_r + Σ_{t ≤ n} B_{p_t} and ξ̂_n = G_n⁻¹(λξ_0 + Σ_{t ≤ n} z_t). With probability at least 1 − δ,
simultaneously at every completed panel, ‖ξ̂_n − ξ‖_{G_n} ≤ β_n := √(log(det G_n / λ^r) + 2
log(1/δ)) + √λ R.

Lean: `FinalV13.panel_radius_whp_condExp` (`JointRootCert/FinalV13.lean`). The main theorem is the
radius with the conditional noise contract of the manuscript, E[e^{uᵀη_t} | F_t] ≤ e^{uᵀ C_{p_t} u
/ 2} a.s. on each event {p_t = p₀}, for a finite public catalogue of panels with joint proxies C_p
≻ 0, a predictable panel choice and arbitrary nuisance offsets. One technical hypothesis is added:
integrability of e^{uᵀη_t} (used to pass from the conditional to the integrated form). Companions:
the algebraic clauses with the exact cancellation of the offset; the kernel characterisation; the
score proxy; the radius under the integrated form of the noise condition; an instance with
independent N(0, C_p) panels and an adaptive schedule; the radius with recording errors (the
paragraph after the proposition). -/
theorem prop_panel_confidence
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Fintype P]
    [MeasurableSpace P]
    [MeasurableSingletonClass P]
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : CloseV13.PanelCatG P r)
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {lam : ℝ}
    {δ : ℝ}
    {R : ℝ}
    (hlam : 0 < lam)
    (hδ : 0 < δ)
    (hR : 0 ≤ R)
    (pt : ℕ → Ω → P)
    (hpt : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ)
    (hη : ∀ (t i : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] fun ω => η t ω i)
    (hint : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ), MeasureTheory.Integrable (fun ω => Real.exp (∑ i, u i * η t ω (↑i : ℕ))) μ)
    (hce : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ),
  ∀ᵐ (ω : Ω) ∂μ,
    pt t ω = p0 →
      μ[fun ω => Real.exp (∑ i, u i * η t ω (↑i : ℕ)) | (↑ℱ : ℕ → MeasurableSpace Ω) t] ω ≤
        Real.exp (u ⬝ᵥ (K.Cm p0).mulVec u / 2))
    (ξ : r → ℝ)
    (ξ0 : r → ℝ)
    (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2)
    (hoff : ℕ → Ω → ℝ) :
      (μ : Set Ω → ENNReal)
          {ω |
            ∃ n,
              K.beta lam δ R pt n ω <
                √((K.est lam pt η ξ ξ0 hoff n ω - ξ) ⬝ᵥ (K.G lam pt n ω).mulVec (K.est lam pt η ξ ξ0 hoff n ω - ξ))} ≤
        ENNReal.ofReal δ :=
  @FinalV13.panel_radius_whp_condExp r _ _ P Ω m0 μ _ _ _ _ K ℱ lam δ R hlam hδ hR pt hpt η hη hint hce ξ ξ0 hξ hoff

/-- Companion to Proposition G.20 `prop:panel-confidence`: the algebraic clauses: A_p ⪰ 0, A_p 1 = 0,
A_p C_p A_p = A_p, the kernel of B_p, and z = Bξ + ζ. Lean: `NewV13b.panel_confidence_algebra`
(`JointRootCert/NewV13b.lean`). -/
theorem prop_panel_confidence_algebra
    {m : Type u_1}
    [Fintype m]
    [DecidableEq m]
    {r : Type u_2}
    [Fintype r]
    [DecidableEq r]
    {C : Matrix m m ℝ}
    [Nonempty m]
    (hC : C.PosDef)
    (X : Matrix m r ℝ) :
      ((NewV13b.panelA C).transpose = NewV13b.panelA C ∧ ∀ (x : m → ℝ), 0 ≤ x ⬝ᵥ (NewV13b.panelA C).mulVec x) ∧
        (NewV13b.panelA C).mulVec 1 = 0 ∧
          NewV13b.panelA C * C * NewV13b.panelA C = NewV13b.panelA C ∧
            (∀ (ξ : r → ℝ) (h : ℝ) (η : m → ℝ),
                X.transpose.mulVec ((NewV13b.panelA C).mulVec (X.mulVec ξ + h • 1 + η)) =
                  (NewV13b.panelB C X).mulVec ξ + X.transpose.mulVec ((NewV13b.panelA C).mulVec η)) ∧
              ∀ (v : r → ℝ), (NewV13b.panelB C X).mulVec v = 0 ↔ ∃ c, X.mulVec v = fun x => c :=
  @NewV13b.panel_confidence_algebra m _ _ r _ _ C _ hC X

/-- Companion to Proposition G.20 `prop:panel-confidence`: v ∈ ker B_p iff X_p v is constant across
the panel. Lean: `NewV13b.panelB_ker` (`JointRootCert/NewV13b.lean`). -/
theorem prop_panel_confidence_kernel
    {m : Type u_1}
    [Fintype m]
    [DecidableEq m]
    {r : Type u_2}
    [Fintype r]
    [DecidableEq r]
    {C : Matrix m m ℝ}
    [Nonempty m]
    (hC : C.PosDef)
    (X : Matrix m r ℝ)
    (v : r → ℝ) :
      (NewV13b.panelB C X).mulVec v = 0 ↔ ∃ c, X.mulVec v = fun x => c :=
  @NewV13b.panelB_ker m _ _ r _ _ C _ hC X v

/-- Companion to Proposition G.20 `prop:panel-confidence`: the score noise ζ = Xᵀ A η has conditional
moment proxy B. Lean: `NewV13b.panel_score_proxy` (`JointRootCert/NewV13b.lean`). -/
theorem prop_panel_confidence_score
    {m : Type u_1}
    [Fintype m]
    [DecidableEq m]
    {r : Type u_2}
    [Fintype r]
    [DecidableEq r]
    {C : Matrix m m ℝ}
    [Nonempty m]
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    (μ : MeasureTheory.Measure Ω)
    (mΩ : MeasurableSpace Ω)
    (hC : C.PosDef)
    (X : Matrix m r ℝ)
    (η : Ω → m → ℝ)
    (hsub : ∀ (u : m → ℝ), μ[fun ω => Real.exp (u ⬝ᵥ η ω) | mΩ] ≤ᵐ[μ] fun x => Real.exp (u ⬝ᵥ C.mulVec u / 2))
    (v : r → ℝ) :
      μ[fun ω => Real.exp (v ⬝ᵥ X.transpose.mulVec ((NewV13b.panelA C).mulVec (η ω))) | mΩ] ≤ᵐ[μ] fun x =>
        Real.exp (v ⬝ᵥ (NewV13b.panelB C X).mulVec v / 2) :=
  @NewV13b.panel_score_proxy m _ _ r _ _ C _ Ω m0 μ mΩ hC X η hsub v

/-- Companion to Proposition G.20 `prop:panel-confidence`: the radius under the integrated form of the
conditional noise condition. Lean: `CloseV13.panel_radius_whp` (`JointRootCert/CloseV13.lean`). -/
theorem prop_panel_confidence_integrated
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Fintype P]
    [MeasurableSpace P]
    [MeasurableSingletonClass P]
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : CloseV13.PanelCatG P r)
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {lam : ℝ}
    {δ : ℝ}
    {R : ℝ}
    (hlam : 0 < lam)
    (hδ : 0 < δ)
    (hR : 0 ≤ R)
    (pt : ℕ → Ω → P)
    (hpt : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ)
    (hη : ∀ (t i : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] fun ω => η t ω i)
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω),
  MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) t] A →
    ∫⁻ (ω : Ω) in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω (↑i : ℕ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (u ⬝ᵥ (K.Cm p0).mulVec u / 2)) * (μ : Set Ω → ENNReal) (A ∩ {ω | pt t ω = p0}))
    (ξ : r → ℝ)
    (ξ0 : r → ℝ)
    (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2)
    (hoff : ℕ → Ω → ℝ) :
      (μ : Set Ω → ENNReal)
          {ω |
            ∃ n,
              K.beta lam δ R pt n ω <
                √((K.est lam pt η ξ ξ0 hoff n ω - ξ) ⬝ᵥ (K.G lam pt n ω).mulVec (K.est lam pt η ξ ξ0 hoff n ω - ξ))} ≤
        ENNReal.ofReal δ :=
  @CloseV13.panel_radius_whp r _ _ P Ω m0 μ _ _ _ _ K ℱ lam δ R hlam hδ hR pt hpt η hη hsub ξ ξ0 hξ hoff

/-- Companion to Proposition G.20 `prop:panel-confidence`: the radius for independent N(0, C_p)
Gaussian panels with an adaptive schedule, every hypothesis discharged. Lean:
`FinalV13.gauss_panel_radius_whp` (`JointRootCert/FinalV13.lean`). -/
theorem prop_panel_confidence_gaussian
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_2}
    [Fintype P]
    [MeasurableSpace P]
    [MeasurableSingletonClass P]
    (K : CloseV13.PanelCatG P r)
    {lam : ℝ}
    {δ : ℝ}
    {R : ℝ}
    (hlam : 0 < lam)
    (hδ : 0 < δ)
    (hR : 0 ≤ R)
    (pt : ℕ → FinalV13.GΩ → P)
    (hpt : ∀ (t : ℕ), Measurable[(↑FinalV13.gFil : ℕ → MeasurableSpace FinalV13.GΩ) t] (pt t))
    (ξ : r → ℝ)
    (ξ0 : r → ℝ)
    (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2)
    (hoff : ℕ → FinalV13.GΩ → ℝ) :
      (FinalV13.gμ : Set FinalV13.GΩ → ENNReal)
          {ω |
            ∃ n,
              K.beta lam δ R pt n ω <
                √((K.est lam pt (FinalV13.gaussEta K pt) ξ ξ0 hoff n ω - ξ) ⬝ᵥ
                    (K.G lam pt n ω).mulVec (K.est lam pt (FinalV13.gaussEta K pt) ξ ξ0 hoff n ω - ξ))} ≤
        ENNReal.ofReal δ :=
  @FinalV13.gauss_panel_radius_whp r _ _ P _ _ _ K lam δ R hlam hδ hR pt hpt ξ ξ0 hξ hoff

/-- Companion to Proposition G.20 `prop:panel-confidence`: the radius with recording errors: β_n plus
the allowance (Σ_{t<n} e_tᵀ A_{p_t} e_t)^{1/2}. Lean: `FinalV13.panel_radius_recording_whp`
(`JointRootCert/FinalV13.lean`). -/
theorem prop_panel_confidence_recording
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Fintype P]
    [MeasurableSpace P]
    [MeasurableSingletonClass P]
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : CloseV13.PanelCatG P r)
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {lam : ℝ}
    {δ : ℝ}
    {R : ℝ}
    (hlam : 0 < lam)
    (hδ : 0 < δ)
    (hR : 0 ≤ R)
    (pt : ℕ → Ω → P)
    (hpt : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ)
    (hη : ∀ (t i : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] fun ω => η t ω i)
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω),
  MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) t] A →
    ∫⁻ (ω : Ω) in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω (↑i : ℕ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (u ⬝ᵥ (K.Cm p0).mulVec u / 2)) * (μ : Set Ω → ENNReal) (A ∩ {ω | pt t ω = p0}))
    (ξ : r → ℝ)
    (ξ0 : r → ℝ)
    (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2)
    (hoff : ℕ → Ω → ℝ)
    (e : ℕ → Ω → ℕ → ℝ) :
      (μ : Set Ω → ENNReal)
          {ω |
            ∃ n,
              K.beta lam δ R pt n ω + √(FinalV13.recAllow K pt e n ω) <
                √((K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω - ξ) ⬝ᵥ
                    (K.G lam pt n ω).mulVec (K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω - ξ))} ≤
        ENNReal.ofReal δ :=
  @FinalV13.panel_radius_recording_whp r _ _ P Ω m0 μ _ _ _ _ K ℱ lam δ R hlam hδ hR pt hpt η hη hsub ξ ξ0 hξ hoff e

/-! ### `thm:panel-complete`: Theorem G.21 (Intrinsic certification with restricted panels) -/

/-- **Theorem G.21** `thm:panel-complete`: Intrinsic certification with restricted panels.

Manuscript: Assume the public structure, legal catalog, joint observation contract and finite
preparation, ε > 0 and 0 < c_min ≤ c_p ≤ c_max. At a checkpoint choose a root a whose estimated
offset is within ε/8 of the maximum. For each b compute an upper enclosure of (x_b − x_a)ᵀξ̂_n +
b_n‖x_b − x_a‖_{G_n⁻¹} of excess at most ε/8, where b_n ≥ β_n is a verified upper radius including
recording errors. Stop if all bounds are at most ε. Otherwise choose a violating contrast g, let
a_* = 3ε/4, J_n(p) = c_p⁻¹ log(det(G_n + B_p) / det G_n) and T_n(g) = a_*² / (b_n² Γ_g + c_max
a_*²). Accept a legal proposed panel with verified lower rate at least T_n(g)/2, or choose the
largest lower rate over the finite catalog, using rate enclosures of width at most T_n(g)/8; at
most H panels in total are taken before the next checkpoint. With L_B = max_p tr B_p, the charged
panel cost over any prefix of n ≥ 1 panels satisfies C_panels ≤ (2H c_max / c_min)(b̄² Γ / a_*² +
c_max) r log(1 + n L_B / (rλ)), b̄ the largest checkpoint radius. If b_n² = O(1 + log(1 + n)), the
uncapped policy terminates and is (ε, δ)-correct.

Lean: `FinalV13.panel_run_complete` (`JointRootCert/FinalV13.lean`). The main theorem is one
run-level statement for the protocol as a state machine (`FinalV13.PProto`: stop, or take a panel
whose verified lower rate is at least T_n(g)/2; blocks of at most H panels): termination with a
first stop step T ≤ 256 K², the cost bound for every prefix, (ε, δ)-correctness, and progress (the
fallback panel exists). The confidence contract is required only at stopping checkpoints, P(the
run stops with ‖ξ̂ − ξ‖_G > b) ≤ δ, which the simultaneous event of `prop:panel-confidence`
implies. Hypotheses the manuscript leaves implicit: r ≥ 1, tr B_p ≤ L_B, a design with M_des ≻ 0,
and the explicit growth b_n² ≤ B_0 + B_1 log(1 + n). The count of physical assays and the
preparation and verification costs are not part of the statement. Companions: the run-level
statement in the panel observation model with recording errors (contract derived from
`prop_panel_confidence_recording`); correctness, cost and termination for a general verified gate
radius; the cost bound; the fallback panel; a concrete run (its probability space is a single
point). -/
theorem thm_panel_complete
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_2}
    [Fintype P]
    {Rt : Type u_3}
    {Ω : Type u_4}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Nonempty r]
    [Inhabited P]
    (S : FinalV13.PProto r P Rt)
    (mv : Ω → ℕ → FinalV13.Move P Empty)
    (ck : Ω → ℕ → FinalV13.PCk r P Rt)
    (hrun : ∀ (ω : Ω) (i : ℕ), (∀ j < i, mv ω j ≠ FinalV13.Move.stop) → S.LegalAt (mv ω) (ck ω) i)
    {δ : ℝ}
    (ξ : r → ℝ)
    (hconf : (μ : Set Ω → ENNReal)
    {ω |
      ∃ i,
        mv ω i = FinalV13.Move.stop ∧ (ck ω i).b < √((ξ - (ck ω i).ξh) ⬝ᵥ (S.runG (mv ω) i).mulVec (ξ - (ck ω i).ξh))} ≤
  ENNReal.ofReal δ) :
      (∀ (ω : Ω),
          ∃ T,
            mv ω T = FinalV13.Move.stop ∧
              (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧
                S.Enabled (ck ω T) FinalV13.Move.stop ∧
                  FinalV13.mcount (mv ω) T = T ∧
                    (↑T : ℝ) ≤ S.Nmax ∧
                      ∀ T' ≤ T,
                        ∀ (bbar : ℝ),
                          (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
                            ∑ s ∈ Finset.range T', FinalV13.Move.val S.cost 0 (mv ω s) ≤
                              2 * (↑S.H : ℝ) * S.cmax / S.cmin * (bbar ^ 2 * S.Γ / (3 * S.ε / 4) ^ 2 + S.cmax) *
                                ((↑(Fintype.card r) : ℝ) *
                                  Real.log
                                    (1 + (↑(FinalV13.mcount (mv ω) T') : ℝ) * S.LB / ((↑(Fintype.card r) : ℝ) * S.lam)))) ∧
        (μ : Set Ω → ENNReal)
              {ω |
                ∃ T,
                  mv ω T = FinalV13.Move.stop ∧
                    (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧ ∃ b', S.ε < (S.x b' - S.x (ck ω T).a) ⬝ᵥ ξ} ≤
            ENNReal.ofReal δ ∧
          ∀ (D : FinalV13.PCk r P Rt) (G : Matrix r r ℝ) (nm : ℕ),
            Coercive G S.lam → S.CkValid D G nm → S.Enabled D FinalV13.Move.stop ∨ ∃ p, S.Enabled D (FinalV13.Move.first p) :=
  @FinalV13.panel_run_complete r _ _ P _ Rt Ω m0 μ _ _ S mv ck hrun δ ξ hconf

/-- Companion to Theorem G.21 `thm:panel-complete`: the run-level statement in the panel observation
model with recording errors, the confidence contract derived. Lean: `FinalV13.panel_run_model`
(`JointRootCert/FinalV13.lean`). -/
theorem thm_panel_complete_model
    {Ω : Type u_1}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    {r : Type u_2}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_3}
    [Fintype P]
    {Rt : Type u_4}
    [Nonempty r]
    [Inhabited P]
    [MeasurableSpace P]
    [MeasurableSingletonClass P]
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : CloseV13.PanelCatG P r)
    (S : FinalV13.PProto r P Rt)
    (hSB : S.Bp = K.B)
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {δ : ℝ}
    {R : ℝ}
    (hδ : 0 < δ)
    (hR : 0 ≤ R)
    (mv : Ω → ℕ → FinalV13.Move P Empty)
    (ck : Ω → ℕ → FinalV13.PCk r P Rt)
    (hrun : ∀ (ω : Ω) (i : ℕ), (∀ j < i, mv ω j ≠ FinalV13.Move.stop) → S.LegalAt (mv ω) (ck ω) i)
    (hpt : ∀ (j : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) j] fun ω => FinalV13.mq (mv ω) j)
    (η : ℕ → Ω → ℕ → ℝ)
    (hη : ∀ (t i : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] fun ω => η t ω i)
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω),
  MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) t] A →
    ∫⁻ (ω : Ω) in A ∩ {ω | FinalV13.mq (mv ω) t = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω (↑i : ℕ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (u ⬝ᵥ (K.Cm p0).mulVec u / 2)) *
        (μ : Set Ω → ENNReal) (A ∩ {ω | FinalV13.mq (mv ω) t = p0}))
    (ξ : r → ℝ)
    (ξ0 : r → ℝ)
    (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2)
    (hoff : ℕ → Ω → ℝ)
    (e : ℕ → Ω → ℕ → ℝ)
    (hest : ∀ (ω : Ω) (i : ℕ),
  mv ω i = FinalV13.Move.stop →
    (ck ω i).ξh =
      K.est S.lam (fun j ω => FinalV13.mq (mv ω) j) (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff
        (FinalV13.mcount (mv ω) i) ω)
    (hrad : ∀ (ω : Ω) (i : ℕ),
  mv ω i = FinalV13.Move.stop →
    K.beta S.lam δ R (fun j ω => FinalV13.mq (mv ω) j) (FinalV13.mcount (mv ω) i) ω +
        √(FinalV13.recAllow K (fun j ω => FinalV13.mq (mv ω) j) e (FinalV13.mcount (mv ω) i) ω) ≤
      (ck ω i).b) :
      (∀ (ω : Ω),
          ∃ T,
            mv ω T = FinalV13.Move.stop ∧
              (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧
                S.Enabled (ck ω T) FinalV13.Move.stop ∧
                  FinalV13.mcount (mv ω) T = T ∧
                    (↑T : ℝ) ≤ S.Nmax ∧
                      ∀ T' ≤ T,
                        ∀ (bbar : ℝ),
                          (∀ i < T', (mv ω i).isFirst → (ck ω i).b ≤ bbar) →
                            ∑ s ∈ Finset.range T', FinalV13.Move.val S.cost 0 (mv ω s) ≤
                              2 * (↑S.H : ℝ) * S.cmax / S.cmin * (bbar ^ 2 * S.Γ / (3 * S.ε / 4) ^ 2 + S.cmax) *
                                ((↑(Fintype.card r) : ℝ) *
                                  Real.log
                                    (1 + (↑(FinalV13.mcount (mv ω) T') : ℝ) * S.LB / ((↑(Fintype.card r) : ℝ) * S.lam)))) ∧
        (μ : Set Ω → ENNReal)
            {ω |
              ∃ T,
                mv ω T = FinalV13.Move.stop ∧
                  (∀ j < T, mv ω j ≠ FinalV13.Move.stop) ∧ ∃ b', S.ε < (S.x b' - S.x (ck ω T).a) ⬝ᵥ ξ} ≤
          ENNReal.ofReal δ :=
  @FinalV13.panel_run_model Ω m0 μ r _ _ P _ Rt _ _ _ _ _ K S hSB ℱ δ R hδ hR mv ck hrun hpt η hη hsub ξ ξ0 hξ hoff e hest hrad

/-- Companion to Theorem G.21 `thm:panel-complete`: (ε, δ)-correctness, cost bound and termination for
a general verified gate radius b_n ≥ β_n including recording errors. Lean:
`FinalV13.panel_complete_gate` (`JointRootCert/FinalV13.lean`). -/
theorem thm_panel_complete_gate
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {P : Type u_2}
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [Nonempty r]
    [Fintype P]
    [MeasurableSpace P]
    [MeasurableSingletonClass P]
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : CloseV13.PanelCatG P r)
    (ℱ : MeasureTheory.Filtration ℕ m0)
    {lam : ℝ}
    {δ : ℝ}
    {R : ℝ}
    {ε : ℝ}
    {LB : ℝ}
    (hlam : 0 < lam)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hR : 0 ≤ R)
    (hLB0 : 0 ≤ LB)
    (hLB : ∀ (p : P), (K.B p).trace ≤ LB)
    (pt : ℕ → Ω → P)
    (hpt : ∀ (t : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) t] (pt t))
    (η : ℕ → Ω → ℕ → ℝ)
    (hη : ∀ (t i : ℕ), Measurable[(↑ℱ : ℕ → MeasurableSpace Ω) (t + 1)] fun ω => η t ω i)
    (hsub : ∀ (t : ℕ) (p0 : P) (u : Fin (K.msz p0) → ℝ) (A : Set Ω),
  MeasurableSet[(↑ℱ : ℕ → MeasurableSpace Ω) t] A →
    ∫⁻ (ω : Ω) in A ∩ {ω | pt t ω = p0}, ENNReal.ofReal (Real.exp (∑ i, u i * η t ω (↑i : ℕ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (u ⬝ᵥ (K.Cm p0).mulVec u / 2)) * (μ : Set Ω → ENNReal) (A ∩ {ω | pt t ω = p0}))
    (ξ : r → ℝ)
    (ξ0 : r → ℝ)
    (hξ : (ξ - ξ0) ⬝ᵥ (ξ - ξ0) ≤ R ^ 2)
    (hoff : ℕ → Ω → ℝ)
    (e : ℕ → Ω → ℕ → ℝ)
    {Rt : Type u_4}
    (x : Rt → r → ℝ)
    (stop : Ω → ℕ → Prop)
    (a : Ω → ℕ → Rt)
    (bn : Ω → ℕ → ℝ)
    (U : Ω → ℕ → Rt → ℝ)
    (hbn : ∀ (ω : Ω) (n : ℕ), stop ω n → K.beta lam δ R pt n ω + √(FinalV13.recAllow K pt e n ω) ≤ bn ω n)
    (hU : ∀ (ω : Ω) (n : ℕ),
  stop ω n →
    ∀ (b : Rt),
      (x b - x (a ω n)) ⬝ᵥ K.est lam pt (fun t ω i => η t ω i + e t ω i) ξ ξ0 hoff n ω +
          bn ω n * √(qinv (K.G lam pt n ω) (x b - x (a ω n))) ≤
        U ω n b)
    (hstop : ∀ (ω : Ω) (n : ℕ), stop ω n → ∀ (b : Rt), U ω n b ≤ ε) :
      (μ : Set Ω → ENNReal) {ω | ∃ n, stop ω n ∧ ∃ b, ε < (x b - x (a ω n)) ⬝ᵥ ξ} ≤ ENNReal.ofReal δ ∧
        (∀ (ω : Ω) (N : ℕ) (F : Finset ℕ) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (as bbar Γ : ℝ) (b Γg : ℕ → ℝ),
            F ⊆ Finset.range N →
              0 < cmin →
                (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
                  (∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H) →
                    0 < as →
                      (∀ f ∈ F, K.beta lam δ R pt f ω ≤ b f ∧ b f ≤ bbar) →
                        (∀ f ∈ F, 0 ≤ Γg f ∧ Γg f ≤ Γ) →
                          (∀ f ∈ F,
                              as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
                                Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) →
                            ∑ j ∈ Finset.range N, c j ≤
                              2 * (↑H : ℝ) * cmax / cmin * (bbar ^ 2 * Γ / as ^ 2 + cmax) *
                                ((↑(Fintype.card r) : ℝ) * Real.log (1 + (↑N : ℝ) * LB / ((↑(Fintype.card r) : ℝ) * lam)))) ∧
          (∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (as Γ B0 B1 : ℝ) (b Γg : ℕ → ℝ),
              0 < cmin →
                (∀ (j : ℕ), cmin ≤ c j ∧ c j ≤ cmax) →
                  (∀ (j : ℕ), first (g j) ∧ g j ≤ j ∧ j < g j + H) →
                    0 < as →
                      0 < B0 →
                        0 ≤ B1 →
                          (∀ (f : ℕ), first f → K.beta lam δ R pt f ω ≤ b f ∧ b f ^ 2 ≤ B0 + B1 * Real.log (1 + (↑f : ℝ))) →
                            (∀ (f : ℕ), first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
                              (∀ (f : ℕ),
                                  first f →
                                    as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
                                      Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) →
                                False) ∧
            ∀ (ω : Ω) (first : ℕ → Prop) (c : ℕ → ℝ) (cmin cmax : ℝ) (H : ℕ) (g : ℕ → ℕ) (as Γ S : ℝ) (b Γg : ℕ → ℝ),
              0 < cmin →
                (∀ (j : ℕ), cmin ≤ c j ∧ c j ≤ cmax) →
                  (∀ (j : ℕ), first (g j) ∧ g j ≤ j ∧ j < g j + H) →
                    0 < as →
                      (∀ (f : ℕ), first f → FinalV13.recAllow K pt e f ω ≤ S) →
                        (∀ (f : ℕ),
                            first f →
                              K.beta lam δ R pt f ω + √(FinalV13.recAllow K pt e f ω) ≤ b f ∧
                                b f ≤ K.beta lam δ R pt f ω + √(FinalV13.recAllow K pt e f ω) + 1) →
                          (∀ (f : ℕ), first f → 0 ≤ Γg f ∧ Γg f ≤ Γ) →
                            (∀ (f : ℕ),
                                first f →
                                  as ^ 2 / (b f ^ 2 * Γg f + cmax * as ^ 2) / 2 ≤
                                    Real.log ((K.G lam pt (f + 1) ω).det / (K.G lam pt f ω).det) / c f) →
                              False :=
  @FinalV13.panel_complete_gate r _ _ P Ω m0 μ _ _ _ _ _ K ℱ lam δ R ε LB hlam hδ0 hδ1 hR hLB0 hLB pt hpt η hη hsub ξ ξ0 hξ hoff e Rt x stop a bn U hbn hU hstop

/-- Companion to Theorem G.21 `thm:panel-complete`: the charged panel cost bound for a prefix grouped
in blocks of at most H panels. Lean: `NewV13b.panel_cost` (`JointRootCert/NewV13b.lean`). -/
theorem thm_panel_complete_cost
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {lam : ℝ}
    [Nonempty r]
    (hlam : 0 < lam)
    (B : ℕ → Matrix r r ℝ)
    (hB : ∀ (t : ℕ), (B t).PosSemidef)
    {LB : ℝ}
    (hLB : 0 ≤ LB)
    (N : ℕ)
    (htr : ∀ j < N, (B j).trace ≤ LB)
    (F : Finset ℕ)
    (hF : F ⊆ Finset.range N)
    (c : ℕ → ℝ)
    {cmin : ℝ}
    {cmax : ℝ}
    (hcmin : 0 < cmin)
    (hc : ∀ j < N, cmin ≤ c j ∧ c j ≤ cmax)
    (H : ℕ)
    (g : ℕ → ℕ)
    (hg : ∀ j < N, g j ∈ F ∧ g j ≤ j ∧ j < g j + H)
    {a : ℝ}
    {bbar : ℝ}
    {Γ : ℝ}
    (ha : 0 < a)
    (b : ℕ → ℝ)
    (Γg : ℕ → ℝ)
    (hb : ∀ f ∈ F, 0 < b f ∧ b f ≤ bbar)
    (hΓg : ∀ f ∈ F, 0 ≤ Γg f ∧ Γg f ≤ Γ)
    (hacc : ∀ f ∈ F,
  a ^ 2 / (b f ^ 2 * Γg f + cmax * a ^ 2) / 2 ≤
    Real.log ((NewV13b.pdsg lam B (f + 1)).det / (NewV13b.pdsg lam B f).det) / c f) :
      ∑ j ∈ Finset.range N, c j ≤
        2 * (↑H : ℝ) * cmax / cmin * (bbar ^ 2 * Γ / a ^ 2 + cmax) *
          ((↑(Fintype.card r) : ℝ) * Real.log (1 + (↑N : ℝ) * LB / ((↑(Fintype.card r) : ℝ) * lam))) :=
  @NewV13b.panel_cost r _ _ lam _ hlam B hB LB hLB N htr F hF c cmin cmax hcmin hc H g hg a bbar Γ ha b Γg hb hΓg hacc

/-- Companion to Theorem G.21 `thm:panel-complete`: if the root test fails for a contrast g, some
catalog panel has rate J_n(p) > T_n(g). Lean: `NewV13b.panel_fallback`
(`JointRootCert/NewV13b.lean`). -/
theorem thm_panel_complete_fallback
    {r : Type u_1}
    [Fintype r]
    [DecidableEq r]
    {G : Matrix r r ℝ}
    {lam : ℝ}
    {P : Type u_2}
    [Fintype P]
    (hG : Coercive G lam)
    (hlam : 0 < lam)
    (Bp : P → Matrix r r ℝ)
    (hB : ∀ (p : P), (Bp p).PosSemidef)
    (cost : P → ℝ)
    (w : P → ℝ)
    {cmax : ℝ}
    (hc : ∀ (p : P), 0 < cost p ∧ cost p ≤ cmax)
    (hw : ∀ (p : P), 0 ≤ w p)
    (hwc : ∑ p, w p * cost p = 1)
    {μ0 : ℝ}
    (hμ : 0 < μ0)
    (hM : Coercive (∑ p, w p • Bp p) μ0)
    (g : r → ℝ)
    {a : ℝ}
    {b : ℝ}
    (ha : 0 < a)
    (hact : a < b * √(qinv G g)) :
      ∃ p, a ^ 2 / (b ^ 2 * qinv (∑ p, w p • Bp p) g + cmax * a ^ 2) < Real.log ((G + Bp p).det / G.det) / cost p :=
  @NewV13b.panel_fallback r _ _ G lam P _ hG hlam Bp hB cost w cmax hc hw hwc μ0 hμ hM g a b ha hact

/-- Companion to Theorem G.21 `thm:panel-complete`: a concrete panel run satisfying every hypothesis
of the run-level statement. Lean: `FinalV13.demoPanel_complete` (`JointRootCert/FinalV13.lean`). -/
theorem thm_panel_complete_instance
    (μ : MeasureTheory.Measure Unit)
    (δ : ℝ) :
      (∃ T,
          FinalV13.demoPMv T = FinalV13.Move.stop ∧
            (∀ j < T, FinalV13.demoPMv j ≠ FinalV13.Move.stop) ∧
              FinalV13.demoP.Enabled (FinalV13.demoPCk T) FinalV13.Move.stop ∧
                T = 1 ∧ FinalV13.mcount FinalV13.demoPMv T = T) ∧
        (μ : Set Unit → ENNReal)
            {_ω |
              ∃ T,
                FinalV13.demoPMv T = FinalV13.Move.stop ∧
                  (∀ j < T, FinalV13.demoPMv j ≠ FinalV13.Move.stop) ∧
                    ∃ b',
                      FinalV13.demoP.ε < (FinalV13.demoP.x b' - FinalV13.demoP.x (FinalV13.demoPCk T).a) ⬝ᵥ FinalV13.demoξ} ≤
          ENNReal.ofReal δ :=
  @FinalV13.demoPanel_complete μ δ

/-! ### `thm:intrinsic-contrast-unified`: Proposition G.22 (Projected determinant gain and a conditional information floor) -/

/-- **Proposition G.22** `thm:intrinsic-contrast-unified`: Projected determinant gain and a conditional information floor.

Manuscript: Let V_t = λI + Σ_{s<t} φ_{x_s} φ_{x_s}ᵀ, let U_t span the revealed contrast space C_t,
I_{C,t} = (U_tᵀ V_t⁻¹ U_t)⁻¹, ν_x = φ_xᵀ V_t⁻¹ φ_x, w_x = U_tᵀ V_t⁻¹ φ_x, s_x = w_xᵀ I_{C,t} w_x
and r_x = ν_x − s_x. For a nonzero space the exact increment is Δ_{C_t}(x) = log(det I_{C_t,t+1} /
det I_{C_t,t}) = log(1 + s_x / (1 + r_x)), with r_x = min_v ‖φ_x − U_t v‖²_{V_t⁻¹}; for the zero
space the gain is zero. With C_* = span(∪_t C_t), k_* = dim C_* > 0, n measurements and ‖φ_x‖ ≤
L_φ: Σ_t Δ_{C_t}(x_t) ≤ k_* log(1 + n L_φ² / (λ k_*)). Suppose at each continuing measurement
checkpoint there are selectable endpoints z, y with decision contrast g_t = P_t(φ_z − φ_y), P_t
the V_t⁻¹-orthogonal projector onto C_t, ‖g_t‖_{V_t⁻¹} > ε/(2β_t), and residual leverages at most
κ_nuis. A gate selecting a query with gain per cost at least a fraction ϑ of the maximum, with 0 <
c_min ≤ c_x ≤ c_max, has for any such prefix n ≤ k_* log(1 + n L_φ² / (λ k_*)) / ((ϑ c_min /
c_max) log(1 + ε² / [16 β̄² (1 + κ_nuis)])), β̄ the maximum checkpoint radius.

Lean: `NewV13b.intrinsic_contrast_unified` (`JointRootCert/NewV13b.lean`). As written, the three
clauses in one theorem. `W_*` is a basis of a k_*-dimensional space containing every C_t, with k_*
> 0 (a hypothesis of the potential and sample bounds, as in the text). The sample bound counts the
gate-selected measurements only; the gate hypothesis is “gain per cost at least ϑ times that of
every selectable query”. The companion proves the same statement for a general symmetric prior
precision V_0 ⪰ λI, to which the printed proof (for λI) does not apply. -/
theorem thm_intrinsic_contrast_unified
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {lam : ℝ}
    [Nonempty k]
    (hlam : 0 < lam)
    {Lsq : ℝ}
    (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ)
    (N : ℕ)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ}
    (hWs : Function.Injective Ws.mulVec)
    (r : ℕ → ℕ)
    (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j < N, Function.Injective (W j).mulVec)
    (hsub : ∀ j < N, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) :
      (∀ j < N,
          ∀ (ψ : n → ℝ),
            NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) ψ =
                Real.log
                  ((NewV13b.sig (NewV13b.dsg (lam • 1) φ j + Matrix.vecMulVec ψ ψ) (W j))⁻¹.det /
                    (NewV13b.sig (NewV13b.dsg (lam • 1) φ j) (W j))⁻¹.det) ∧
              NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) ψ =
                  Real.log
                    (1 +
                      NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) ψ /
                        (1 + (qinv (NewV13b.dsg (lam • 1) φ j) ψ - NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) ψ))) ∧
                (∃ v,
                    qinv (NewV13b.dsg (lam • 1) φ j) (ψ - (W j).mulVec v) =
                      qinv (NewV13b.dsg (lam • 1) φ j) ψ - NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) ψ) ∧
                  ∀ (v : Fin (r j) → ℝ),
                    qinv (NewV13b.dsg (lam • 1) φ j) ψ - NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) ψ ≤
                      qinv (NewV13b.dsg (lam • 1) φ j) (ψ - (W j).mulVec v)) ∧
        ∑ j ∈ Finset.range N, NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) (φ j) ≤
            (↑(Fintype.card k) : ℝ) * Real.log (1 + (↑N : ℝ) * Lsq / (lam * (↑(Fintype.card k) : ℝ))) ∧
          ∀ (c : ℕ → ℝ) (cmin cmax ε βbar κ ϑ : ℝ) (β : ℕ → ℝ) (φz φy : ℕ → n → ℝ) (cz cy : ℕ → ℝ),
            0 < cmin →
              0 < ε →
                0 < ϑ →
                  0 ≤ κ →
                    (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
                      (∀ j < N, 0 < cz j ∧ cz j ≤ cmax) →
                        (∀ j < N, 0 < cy j ∧ cy j ≤ cmax) →
                          (∀ j < N, 0 < β j ∧ β j ≤ βbar) →
                            (∀ j < N, (ε / (2 * β j)) ^ 2 < NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) (φz j - φy j)) →
                              (∀ j < N,
                                  qinv (NewV13b.dsg (lam • 1) φ j) (φz j) -
                                        NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) (φz j) ≤
                                      κ ∧
                                    qinv (NewV13b.dsg (lam • 1) φ j) (φy j) -
                                        NewV13b.eta (NewV13b.dsg (lam • 1) φ j) (W j) (φy j) ≤
                                      κ) →
                                (∀ j < N,
                                    ϑ * (NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) (φz j) / cz j) ≤
                                        NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) (φ j) / c j ∧
                                      ϑ * (NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) (φy j) / cy j) ≤
                                        NewV13b.cinfo (NewV13b.dsg (lam • 1) φ j) (W j) (φ j) / c j) →
                                  (↑N : ℝ) ≤
                                    (↑(Fintype.card k) : ℝ) *
                                        Real.log (1 + (↑N : ℝ) * Lsq / (lam * (↑(Fintype.card k) : ℝ))) /
                                      (ϑ * cmin / cmax * Real.log (1 + ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)))) :=
  @NewV13b.intrinsic_contrast_unified n _ _ k _ _ lam _ hlam Lsq hL φ N hφ Ws hWs r W hW hsub

/-- Companion to Proposition G.22 `thm:intrinsic-contrast-unified`: the same three clauses for a
general symmetric V_0 ⪰ λI. Lean: `CloseV13.intrinsic_contrast_unified_general`
(`JointRootCert/CloseV13.lean`). -/
theorem thm_intrinsic_contrast_unified_general
    {n : Type u_1}
    [Fintype n]
    [DecidableEq n]
    {k : Type u_2}
    [Fintype k]
    [DecidableEq k]
    {V0 : Matrix n n ℝ}
    {lam : ℝ}
    [Nonempty k]
    (hV0 : Coercive V0 lam)
    (hlam : 0 < lam)
    {Lsq : ℝ}
    (hL : 0 ≤ Lsq)
    (φ : ℕ → n → ℝ)
    (N : ℕ)
    (hφ : ∀ j < N, φ j ⬝ᵥ φ j ≤ Lsq)
    {Ws : Matrix n k ℝ}
    (hWs : Function.Injective Ws.mulVec)
    (r : ℕ → ℕ)
    (W : (j : ℕ) → Matrix n (Fin (r j)) ℝ)
    (hW : ∀ j < N, Function.Injective (W j).mulVec)
    (hsub : ∀ j < N, Set.range (W j).mulVec ⊆ Set.range Ws.mulVec) :
      (∀ j < N,
          ∀ (ψ : n → ℝ),
            NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) ψ =
                Real.log
                  ((NewV13b.sig (NewV13b.dsg V0 φ j + Matrix.vecMulVec ψ ψ) (W j))⁻¹.det /
                    (NewV13b.sig (NewV13b.dsg V0 φ j) (W j))⁻¹.det) ∧
              NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) ψ =
                  Real.log
                    (1 +
                      NewV13b.eta (NewV13b.dsg V0 φ j) (W j) ψ /
                        (1 + (qinv (NewV13b.dsg V0 φ j) ψ - NewV13b.eta (NewV13b.dsg V0 φ j) (W j) ψ))) ∧
                (∃ v,
                    qinv (NewV13b.dsg V0 φ j) (ψ - (W j).mulVec v) =
                      qinv (NewV13b.dsg V0 φ j) ψ - NewV13b.eta (NewV13b.dsg V0 φ j) (W j) ψ) ∧
                  ∀ (v : Fin (r j) → ℝ),
                    qinv (NewV13b.dsg V0 φ j) ψ - NewV13b.eta (NewV13b.dsg V0 φ j) (W j) ψ ≤
                      qinv (NewV13b.dsg V0 φ j) (ψ - (W j).mulVec v)) ∧
        ∑ j ∈ Finset.range N, NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φ j) ≤
            (↑(Fintype.card k) : ℝ) * Real.log (1 + (↑N : ℝ) * Lsq / (lam * (↑(Fintype.card k) : ℝ))) ∧
          ∀ (c : ℕ → ℝ) (cmin cmax ε βbar κ ϑ : ℝ) (β : ℕ → ℝ) (φz φy : ℕ → n → ℝ) (cz cy : ℕ → ℝ),
            0 < cmin →
              0 < ε →
                0 < ϑ →
                  0 ≤ κ →
                    (∀ j < N, cmin ≤ c j ∧ c j ≤ cmax) →
                      (∀ j < N, 0 < cz j ∧ cz j ≤ cmax) →
                        (∀ j < N, 0 < cy j ∧ cy j ≤ cmax) →
                          (∀ j < N, 0 < β j ∧ β j ≤ βbar) →
                            (∀ j < N, (ε / (2 * β j)) ^ 2 < NewV13b.eta (NewV13b.dsg V0 φ j) (W j) (φz j - φy j)) →
                              (∀ j < N,
                                  qinv (NewV13b.dsg V0 φ j) (φz j) - NewV13b.eta (NewV13b.dsg V0 φ j) (W j) (φz j) ≤ κ ∧
                                    qinv (NewV13b.dsg V0 φ j) (φy j) - NewV13b.eta (NewV13b.dsg V0 φ j) (W j) (φy j) ≤ κ) →
                                (∀ j < N,
                                    ϑ * (NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φz j) / cz j) ≤
                                        NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φ j) / c j ∧
                                      ϑ * (NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φy j) / cy j) ≤
                                        NewV13b.cinfo (NewV13b.dsg V0 φ j) (W j) (φ j) / c j) →
                                  (↑N : ℝ) ≤
                                    (↑(Fintype.card k) : ℝ) *
                                        Real.log (1 + (↑N : ℝ) * Lsq / (lam * (↑(Fintype.card k) : ℝ))) /
                                      (ϑ * cmin / cmax * Real.log (1 + ε ^ 2 / (16 * βbar ^ 2 * (1 + κ)))) :=
  @CloseV13.intrinsic_contrast_unified_general n _ _ k _ _ V0 lam _ hV0 hlam Lsq hL φ N hφ Ws hWs r W hW hsub

/-! ### `v13-e-intersection`: Theorem G.23 (Structural intersection certificate) -/

/-- **Theorem G.23** `v13-e-intersection`: Structural intersection certificate.

Manuscript: Define the affine policy gaps A_{cj}(θ) = Δ_{cj}ᵀθ + ρ_{cj}, the cell failure sets H_c
= ∩_{j ≤ M_c} {θ : A_{cj}(θ) > ε} and H = ∪_{c ≤ K} H_c. Then the conditional probability that
action a has regret greater than ε is at most min{1, η_t + P(θ ∈ H | F_t)}. For any fixed cell
mixtures p_c ∈ Δ_{M_c}, P(θ ∈ H | F_t) ≤ Σ_c P(θ ∈ H_c | F_t) ≤ Σ_c P(Σ_j p_{cj} A_{cj}(θ) > ε |
F_t). The first probability is determined by the finite structural policy description, not by the
number of terminal completions in a cell; it is an upper bound on the true decision risk.

Lean: `NewV13e.structural_intersection_certificate` (`JointRootCert/NewV13e.lean`). As written. θ
and the residual are random; `m` is the history σ-algebra F_t; the structural contract and the
residual contract (on an event G with P(Gᶜ | F_t) ≤ η) are the hypotheses of the section
(`NewV13e.Portfolio`). Hypothesis the manuscript leaves implicit: measurability of the
wrong-action event (not needed in the unconditional companion). Conditional probabilities are
conditional expectations of indicators and the inequalities hold almost surely. -/
theorem v13_e_intersection
    {X : Type u_1}
    {ι : Type u_2}
    [Fintype ι]
    {Ω : Type u_3}
    {m : MeasurableSpace Ω}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (hm : m ≤ m0)
    (Pf : NewV13e.Portfolio X ι)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    {φ : X → ι → ℝ}
    (hst : Pf.Structural φ)
    {θ : Ω → ι → ℝ}
    (hθ : Measurable θ)
    {b : Ω → X → ℝ}
    {G : Set Ω}
    (hG : MeasurableSet G)
    (hres : ∀ ω ∈ G, Pf.ResidualOK ε φ (θ ω) (b ω))
    (hW : MeasurableSet {ω | Pf.Wrong ε (NewV13e.Fval φ (θ ω) (b ω))})
    {η : Ω → ℝ}
    (hη : NewV13e.condProb μ m Gᶜ ≤ᵐ[μ] η) :
      NewV13e.condProb μ m {ω | Pf.Wrong ε (NewV13e.Fval φ (θ ω) (b ω))} ≤ᵐ[μ] fun ω =>
        min 1 (η ω + NewV13e.condProb μ m (θ ⁻¹' Pf.H ε) ω) :=
  @NewV13e.structural_intersection_certificate X ι _ Ω m m0 μ _ hm Pf ε hε φ hst θ hθ b G hG hres hW η hη

/-- Companion to Theorem G.23 `v13-e-intersection`: the union and fixed-mixture bounds on P(θ ∈ H |
F_t). Lean: `NewV13e.structural_mixture_bound` (`JointRootCert/NewV13e.lean`). -/
theorem v13_e_intersection_mixture
    {X : Type u_1}
    {ι : Type u_2}
    [Fintype ι]
    {Ω : Type u_3}
    {m : MeasurableSpace Ω}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (Pf : NewV13e.Portfolio X ι)
    {ε : ℝ}
    {θ : Ω → ι → ℝ}
    (hθ : Measurable θ)
    (p : (c : Fin Pf.K) → Fin (Pf.M c) → ℝ)
    (hp : ∀ (c : Fin Pf.K) (j : Fin (Pf.M c)), 0 ≤ p c j)
    (hp1 : ∀ (c : Fin Pf.K), ∑ j, p c j = 1) :
      NewV13e.condProb μ m (θ ⁻¹' Pf.H ε) ≤ᵐ[μ] ∑ c, NewV13e.condProb μ m (θ ⁻¹' Pf.Hc ε c) ∧
        ∑ c, NewV13e.condProb μ m (θ ⁻¹' Pf.Hc ε c) ≤ᵐ[μ] ∑ c, NewV13e.condProb μ m (θ ⁻¹' Pf.Hmix ε c (p c)) :=
  @NewV13e.structural_mixture_bound X ι _ Ω m m0 μ _ Pf ε θ hθ p hp hp1

/-- Companion to Theorem G.23 `v13-e-intersection`: the unconditional form, with the posterior as the
measure. Lean: `NewV13e.structural_intersection_measure` (`JointRootCert/NewV13e.lean`). -/
theorem v13_e_intersection_measure
    {X : Type u_1}
    {ι : Type u_2}
    [Fintype ι]
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (Pf : NewV13e.Portfolio X ι)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    {φ : X → ι → ℝ}
    (hst : Pf.Structural φ)
    {θ : Ω → ι → ℝ}
    {b : Ω → X → ℝ}
    {G : Set Ω}
    (hres : ∀ ω ∈ G, Pf.ResidualOK ε φ (θ ω) (b ω))
    (p : (c : Fin Pf.K) → Fin (Pf.M c) → ℝ)
    (hp : ∀ (c : Fin Pf.K) (j : Fin (Pf.M c)), 0 ≤ p c j)
    (hp1 : ∀ (c : Fin Pf.K), ∑ j, p c j = 1) :
      (μ : Set Ω → ENNReal) {ω | Pf.Wrong ε (NewV13e.Fval φ (θ ω) (b ω))} ≤
          min 1 ((μ : Set Ω → ENNReal) Gᶜ + (μ : Set Ω → ENNReal) (θ ⁻¹' Pf.H ε)) ∧
        (μ : Set Ω → ENNReal) (θ ⁻¹' Pf.H ε) ≤ ∑ c, (μ : Set Ω → ENNReal) (θ ⁻¹' Pf.Hc ε c) ∧
          ∑ c, (μ : Set Ω → ENNReal) (θ ⁻¹' Pf.Hc ε c) ≤ ∑ c, (μ : Set Ω → ENNReal) (θ ⁻¹' Pf.Hmix ε c (p c)) :=
  @NewV13e.structural_intersection_measure X ι _ Ω m0 μ _ Pf ε hε φ hst θ b G hres p hp hp1

/-! ### `v13-e-stopping`: Corollary G.24 (Adaptive selected returns under the posterior model) -/

/-- **Corollary G.24** `v13-e-stopping`: Adaptive selected returns under the posterior model.

Manuscript: At each of a countable sequence of decision times, let Q̄_t be a validated upper bound
on min{1, η_t + P(θ ∈ H | F_t)}. All covers, policies and numerical refinements may be selected
from F_t. If the procedure returns only when Q̄_t ≤ δ, then P(wrong and return) ≤ δ P(return)
under the stated posterior-generating model, with or without a finite cap.

Lean: `NewV13e.adaptive_selected_returns` (`JointRootCert/NewV13e.lean`). As written. At time t
the procedure selects, as an F_t-measurable function, one structural description out of a
countable catalogue, each satisfying the contracts of `v13-e-intersection`; the return events are
F_t-measurable and disjoint across times (a finite cap is the case of empty return events for
large t). -/
theorem v13_e_stopping
    {X : Type u_1}
    {ι : Type u_2}
    [Fintype ι]
    {Ω : Type u_3}
    {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : ∀ (t : ℕ), ℱ t ≤ m0)
    {D : Type u_4}
    [Countable D]
    (Pf : ℕ → D → NewV13e.Portfolio X ι)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    {φ : X → ι → ℝ}
    (hst : ∀ (t : ℕ) (d : D), (Pf t d).Structural φ)
    {θ : Ω → ι → ℝ}
    (hθ : Measurable θ)
    {b : Ω → X → ℝ}
    (G : ℕ → D → Set Ω)
    (hG : ∀ (t : ℕ) (d : D), MeasurableSet (G t d))
    (hres : ∀ (t : ℕ) (d : D), ∀ ω ∈ G t d, (Pf t d).ResidualOK ε φ (θ ω) (b ω))
    (hW : ∀ (t : ℕ) (d : D), MeasurableSet {ω | (Pf t d).Wrong ε (NewV13e.Fval φ (θ ω) (b ω))})
    (η : ℕ → D → Ω → ℝ)
    (hη : ∀ (t : ℕ) (d : D), NewV13e.condProb μ (ℱ t) (G t d)ᶜ ≤ᵐ[μ] η t d)
    (sel : ℕ → Ω → D)
    (hsel : ∀ (t : ℕ) (d : D), MeasurableSet[ℱ t] {ω | sel t ω = d})
    (Ret : ℕ → Set Ω)
    (hRet : ∀ (t : ℕ), MeasurableSet[ℱ t] (Ret t))
    (hdisj : Pairwise (Function.onFun Disjoint Ret))
    (Qbar : ℕ → Ω → ℝ)
    (hQ : ∀ (t : ℕ) (d : D),
  ∀ᵐ (ω : Ω) ∂μ, ω ∈ Ret t → sel t ω = d → min 1 (η t d ω + NewV13e.condProb μ (ℱ t) (θ ⁻¹' (Pf t d).H ε) ω) ≤ Qbar t ω)
    {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hret : ∀ (t : ℕ), ∀ ω ∈ Ret t, Qbar t ω ≤ δ) :
      (μ : Set Ω → ENNReal) {ω | ∃ t, ω ∈ Ret t ∧ (Pf t (sel t ω)).Wrong ε (NewV13e.Fval φ (θ ω) (b ω))} ≤
        ENNReal.ofReal δ * (μ : Set Ω → ENNReal) (⋃ t, Ret t) :=
  @NewV13e.adaptive_selected_returns X ι _ Ω m0 μ _ ℱ hℱ D _ Pf ε hε φ hst θ hθ b G hG hres hW η hη sel hsel Ret hRet hdisj Qbar hQ δ hδ hret

/-! ### `v13-e-compression`: Proposition G.25 (Verified implication and event compression) -/

/-- **Proposition G.25** `v13-e-compression`: Verified implication and event compression.

Manuscript: Consider a nonempty finite list of strict inequalities v_iᵀz > h_i. If nonnegative
multipliers λ_i, not all zero, satisfy v_* = Σ_i λ_i v_i and h_* ≤ Σ_i λ_i h_i, then the list
implies v_*ᵀz > h_*. Consequently: (1) a row implied by the other rows of a cell may be removed;
(2) a cell H_c may be removed from the union if each row of another cell H_d is implied by the
rows of H_c (this proves H_c ⊆ H_d); (3) if Σ_i λ_i v_i = 0 and Σ_i λ_i h_i ≥ 0, the cell is
empty.

Lean: `NewV13e.certified_implies` (`JointRootCert/NewV13e.lean`). As written. The main theorem is
the implication; the companions are consequences (1), (2), (3). -/
theorem v13_e_compression
    {I : Type u_1}
    {κ : Type u_2}
    [Fintype κ]
    {s : Finset I}
    {v : I → κ → ℝ}
    {h : I → ℝ}
    {vs : κ → ℝ}
    {hs : ℝ}
    (hc : NewV13e.Certified s v h vs hs)
    {z : κ → ℝ}
    (hz : z ∈ NewV13e.cellSet s v h) :
      hs < vs ⬝ᵥ z :=
  @NewV13e.certified_implies I κ _ s v h vs hs hc z hz

/-- Companion to Proposition G.25 `v13-e-compression`: (1): removing a row implied by the other rows
leaves the cell event unchanged. Lean: `NewV13e.remove_implied_row`
(`JointRootCert/NewV13e.lean`). -/
theorem v13_e_compression_row
    {I : Type u_1}
    {κ : Type u_2}
    [Fintype κ]
    [DecidableEq I]
    {s : Finset I}
    {v : I → κ → ℝ}
    {h : I → ℝ}
    {r : I}
    (hc : NewV13e.Certified (s.erase r) v h (v r) (h r)) :
      NewV13e.cellSet s v h = NewV13e.cellSet (s.erase r) v h :=
  @NewV13e.remove_implied_row I κ _ _ s v h r hc

/-- Companion to Proposition G.25 `v13-e-compression`: (2): a cell whose rows imply every row of
another cell may be removed from the union. Lean: `NewV13e.remove_dominated_cell`
(`JointRootCert/NewV13e.lean`). -/
theorem v13_e_compression_cell
    {I : Type u_1}
    {κ : Type u_2}
    [Fintype κ]
    {C : Type u_3}
    (cells : C → Finset I)
    {v : I → κ → ℝ}
    {h : I → ℝ}
    {c : C}
    {d : C}
    (hcd : c ≠ d)
    (hc : ∀ i ∈ cells d, NewV13e.Certified (cells c) v h (v i) (h i)) :
      ⋃ c', NewV13e.cellSet (cells c') v h = ⋃ c' ∈ {c' | c' ≠ c}, NewV13e.cellSet (cells c') v h :=
  @NewV13e.remove_dominated_cell I κ _ C cells v h c d hcd hc

/-- Companion to Proposition G.25 `v13-e-compression`: (3): if Σ λ_i v_i = 0 and Σ λ_i h_i ≥ 0 the
cell is empty. Lean: `NewV13e.cell_empty_of_certified` (`JointRootCert/NewV13e.lean`). -/
theorem v13_e_compression_empty
    {I : Type u_1}
    {κ : Type u_2}
    [Fintype κ]
    {s : Finset I}
    {v : I → κ → ℝ}
    {h : I → ℝ}
    {lam : I → ℝ}
    (hlam : ∀ i ∈ s, 0 ≤ lam i)
    (hne : ∃ i ∈ s, lam i ≠ 0)
    (hv : ∑ i ∈ s, lam i • v i = 0)
    (hh : 0 ≤ ∑ i ∈ s, lam i * h i) :
      NewV13e.cellSet s v h = ∅ :=
  @NewV13e.cell_empty_of_certified I κ _ s v h lam hlam hne hv hh

/-! ### `v13-e-boxes`: Theorem G.26 (Certified box approximation) -/

/-- **Theorem G.26** `v13-e-boxes`: Certified box approximation.

Manuscript: Let q = P(Z ∈ H) for the processed Gaussian event, q_- the sum of the exact Gaussian
masses of inside boxes, and q_+ the sum of inside and undecided box masses plus the probability
outside [−R, R]^k. Then 0 ≤ q_- ≤ q ≤ q_+ ≤ 1 and q_+ − q_- ≤ 2k e^{−R²/2} + M h √k. For any
rational ζ > 0, finite choices of R, N and finite validated scalar integration yield rational
endpoints q̲ ≤ q ≤ q̄ with width at most ζ. The number of boxes is N^k; a direct classifier costs
O(M k N^k) arithmetic operations in addition to factorization, input reading, exact algebraic bit
work and scalar integration.

Lean: `NewV13e.certified_box_approximation` (`JointRootCert/NewV13e.lean`). The analytic statement
is as written: Z ~ N(0, I_k), H a finite union of intersections of strict inequalities with
nonzero rows (M rows in total), boxes of side h = 2R/N. Not formalised: the operation count O(M k
N^k) (it needs a cost model) and the validated scalar quadrature; in the companion the rational
endpoints are obtained by rational approximation of the exact box sums q_-, q_+, not by an
enclosure-propagating integration routine. -/
theorem v13_e_boxes
    {k : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    (rows : C → Finset I)
    (v : I → Fin k → ℝ)
    (h : I → ℝ)
    (hv : ∀ (i : I), v i ≠ 0)
    {R : ℝ}
    (hR : 0 < R)
    {N : ℕ}
    (hN : 0 < N) :
      NewV13e.qMinus rows v h R N ≤ (NewV13e.stdPi (Fin k) : Set (Fin k → ℝ) → ENNReal) (NewV13e.unionSet rows v h) ∧
        (NewV13e.stdPi (Fin k) : Set (Fin k → ℝ) → ENNReal) (NewV13e.unionSet rows v h) ≤ NewV13e.qPlus rows v h R N ∧
          NewV13e.qPlus rows v h R N ≤ 1 ∧
            NewV13e.qPlus rows v h R N ≤
              NewV13e.qMinus rows v h R N +
                ENNReal.ofReal
                  (2 * (↑k : ℝ) * Real.exp (-R ^ 2 / 2) + (↑(Fintype.card I) : ℝ) * (2 * R / (↑N : ℝ)) * √(↑k : ℝ)) :=
  @NewV13e.certified_box_approximation k I C _ rows v h hv R hR N hN

/-- Companion to Theorem G.26 `v13-e-boxes`: for every ζ > 0 there are a rational R, an integer N and
rational endpoints q̲ ≤ q_- ≤ q ≤ q_+ ≤ q̄ with q̄ − q̲ ≤ ζ. Lean: `NewV13e.certified_box_width`
(`JointRootCert/NewV13e.lean`). -/
theorem v13_e_boxes_width
    {k : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    (rows : C → Finset I)
    (v : I → Fin k → ℝ)
    (h : I → ℝ)
    (hv : ∀ (i : I), v i ≠ (0 : Fin k → ℝ))
    {ζ : ℝ}
    (hζ : (0 : ℝ) < ζ) :
      ∃ (R : ℚ) (N : ℕ) (qlo : ℚ) (qhi : ℚ),
        (0 : ℚ) < R ∧
          (0 : ℕ) < N ∧
            Fintype.card (Fin k → Fin N) = N ^ k ∧
              ENNReal.ofReal (↑qlo : ℝ) ≤ NewV13e.qMinus rows v h (↑R : ℝ) N ∧
                NewV13e.qMinus rows v h (↑R : ℝ) N ≤
                    (NewV13e.stdPi (Fin k) : Set (Fin k → ℝ) → ENNReal) (NewV13e.unionSet rows v h) ∧
                  (NewV13e.stdPi (Fin k) : Set (Fin k → ℝ) → ENNReal) (NewV13e.unionSet rows v h) ≤
                      NewV13e.qPlus rows v h (↑R : ℝ) N ∧
                    NewV13e.qPlus rows v h (↑R : ℝ) N ≤ ENNReal.ofReal (↑qhi : ℝ) ∧ (↑qhi : ℝ) - (↑qlo : ℝ) ≤ ζ :=
  @NewV13e.certified_box_width k I C _ rows v h hv ζ hζ

/-! ### `v13-e-separation`: Proposition G.27 (Intersection beats every fixed-mixture scalar tail) -/

/-- **Proposition G.27** `v13-e-separation`: Intersection beats every fixed-mixture scalar tail.

Manuscript: For every integer q ≥ 2, put M = q² and ε = 1/q. There is a finite public additive
prefix DAG with two root actions, 2^M excluded suffix outcomes, and M verified retained matching
policies such that, under its stated exact Gaussian posterior, P(root regret > ε) = Φ̄(1/q)^M ≤
2^{−M} ≤ 1/16, whereas every fixed-mixture Gaussian tail from these policies is at least Φ̄(1) >
1/10. Hence the intersection certificate certifies risk tolerance δ = 1/10, while none of the
single-mixture tail certificates does.

Lean: `NewV13e.v13e_separation` (`JointRootCert/NewV13e.lean`). As written, on the explicit DAG
`NewV13e.Term M` with posterior θ ~ N(0, I_{2M}); the theorem also states that the structural and
residual contracts hold and that the wrong-root event is exactly the failure intersection. -/
theorem v13_e_separation
    (q : ℕ)
    (hq : (2 : ℕ) ≤ q)
    (hM : (0 : ℕ) < q ^ (2 : ℕ)) :
      Fintype.card (Fin (q ^ (2 : ℕ)) → Bool) = (2 : ℕ) ^ q ^ (2 : ℕ) ∧
        (NewV13e.sepPf (q ^ (2 : ℕ)) hM).Structural NewV13e.sepφ ∧
          (∀ (θ : Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)) → ℝ),
              (NewV13e.sepPf (q ^ (2 : ℕ)) hM).ResidualOK ((1 : ℝ) / (↑q : ℝ)) NewV13e.sepφ θ
                (0 : NewV13e.Term (q ^ (2 : ℕ)) → ℝ)) ∧
            {θ : Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)) → ℝ |
                  (NewV13e.sepPf (q ^ (2 : ℕ)) hM).Wrong ((1 : ℝ) / (↑q : ℝ))
                    (NewV13e.Fval NewV13e.sepφ θ (0 : NewV13e.Term (q ^ (2 : ℕ)) → ℝ))} =
                (NewV13e.sepPf (q ^ (2 : ℕ)) hM).H ((1 : ℝ) / (↑q : ℝ)) ∧
              (NewV13e.stdPi (Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)))).real
                    {θ : Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)) → ℝ |
                      (NewV13e.sepPf (q ^ (2 : ℕ)) hM).Wrong ((1 : ℝ) / (↑q : ℝ))
                        (NewV13e.Fval NewV13e.sepφ θ (0 : NewV13e.Term (q ^ (2 : ℕ)) → ℝ))} =
                  NewV13e.Phibar ((1 : ℝ) / (↑q : ℝ)) ^ q ^ (2 : ℕ) ∧
                NewV13e.Phibar ((1 : ℝ) / (↑q : ℝ)) ^ q ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ q ^ (2 : ℕ) ∧
                  (1 / 2 : ℝ) ^ q ^ (2 : ℕ) ≤ (1 / 16 : ℝ) ∧
                    (∀ (p : Fin (q ^ (2 : ℕ)) → ℝ),
                        (∀ (j : Fin (q ^ (2 : ℕ))), (0 : ℝ) ≤ p j) →
                          ∑ j : Fin (q ^ (2 : ℕ)), p j = (1 : ℝ) →
                            NewV13e.Phibar (1 : ℝ) ≤
                              (NewV13e.stdPi (Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)))).real
                                ((NewV13e.sepPf (q ^ (2 : ℕ)) hM).Hmix ((1 : ℝ) / (↑q : ℝ)) (0 : Fin (1 : ℕ)) p)) ∧
                      (1 / 10 : ℝ) < NewV13e.Phibar (1 : ℝ) ∧
                        (NewV13e.stdPi (Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)))).real
                              ((NewV13e.sepPf (q ^ (2 : ℕ)) hM).H ((1 : ℝ) / (↑q : ℝ))) ≤
                            (1 / 10 : ℝ) ∧
                          ∀ (p : Fin (q ^ (2 : ℕ)) → ℝ),
                            (∀ (j : Fin (q ^ (2 : ℕ))), (0 : ℝ) ≤ p j) →
                              ∑ j : Fin (q ^ (2 : ℕ)), p j = (1 : ℝ) →
                                (1 / 10 : ℝ) <
                                  (NewV13e.stdPi (Fin (q ^ (2 : ℕ)) ⊕ Fin (q ^ (2 : ℕ)))).real
                                    ((NewV13e.sepPf (q ^ (2 : ℕ)) hM).Hmix ((1 : ℝ) / (↑q : ℝ)) (0 : Fin (1 : ℕ)) p) :=
  @NewV13e.v13e_separation q hq hM

/-! ### `prop:factor-conditional`: Proposition G.28 (Common-factor structural risk) -/

/-- **Proposition G.28** `prop:factor-conditional`: Common-factor structural risk.

Manuscript: Suppose the covariance has a verified factorization C = A Aᵀ + diag(s_i²), s_i ≥ 0, A
with r columns. Then X_i = μ_i + a_iᵀZ + s_i E_i in law, with Z ~ N(0, I_r) and E_i independent
standard normals independent of Z. For each cell write p_{ci}(z) = Φ̄((t_{ci} − μ_i − a_iᵀz)/s_i)
and P_c(z) = Π_{i ∈ I_c} p_{ci}(z), using the strict deterministic indicator when s_i = 0. Then
P(X ∈ H) ≤ Q := E[min(1, Σ_c P_c(Z))] ≤ min(1, Σ_c P(H_c)). For one clause the first inequality is
an equality.

Lean: `NewV13e.factor_conditional` (`JointRootCert/NewV13e.lean`). As written. The main theorem
also gives P(H_c) = E[P_c(Z)] for every clause; the companions are the one-clause equality and the
representation in law (X = μ + A Z + s ⊙ E has law N(μ, C)). -/
theorem prop_factor_conditional
    {r : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    [Fintype C]
    (μ : I → ℝ)
    (a : I → Fin r → ℝ)
    (s : I → ℝ)
    (rows : C → Finset I)
    (t : C → I → ℝ) :
      (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal) (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseUnion rows t) ≤
          NewV13e.factorQ μ a s rows t ∧
        NewV13e.factorQ μ a s rows t ≤
            min 1
              (∑ c,
                (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal)
                  (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseSet rows t c)) ∧
          ∀ (c : C),
            (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal)
                (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseSet rows t c) =
              ∫⁻ (z : Fin r → ℝ), NewV13e.cellProb μ a s rows t c z ∂NewV13e.stdPi (Fin r) :=
  @NewV13e.factor_conditional r I C _ _ μ a s rows t

/-- Companion to Proposition G.28 `prop:factor-conditional`: for a single clause P(X ∈ H) = Q. Lean:
`NewV13e.factor_conditional_single` (`JointRootCert/NewV13e.lean`). -/
theorem prop_factor_conditional_single
    {r : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    [Fintype C]
    [Unique C]
    (μ : I → ℝ)
    (a : I → Fin r → ℝ)
    (s : I → ℝ)
    (rows : C → Finset I)
    (t : C → I → ℝ) :
      (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal) (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseUnion rows t) =
        NewV13e.factorQ μ a s rows t :=
  @NewV13e.factor_conditional_single r I C _ _ _ μ a s rows t

/-- Companion to Proposition G.28 `prop:factor-conditional`: if C = A Aᵀ + diag(s_i²) then μ + A Z + s
⊙ E has law N(μ, C). Lean: `NewV13e.factorX_law` (`JointRootCert/NewV13e.lean`). -/
theorem prop_factor_conditional_law
    {I : Type u_2}
    [Fintype I]
    [DecidableEq I]
    {r : ℕ}
    (μ : I → ℝ)
    (a : I → Fin r → ℝ)
    (s : I → ℝ) :
      MeasureTheory.Measure.map (fun ω => WithLp.toLp 2 (NewV13e.factorX μ a s ω)) (NewV13e.factorP r I) =
        ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 μ)
          ((Matrix.of : (I → Fin r → ℝ) → Matrix I (Fin r) ℝ) a *
              ((Matrix.of : (I → Fin r → ℝ) → Matrix I (Fin r) ℝ) a).transpose +
            Matrix.diagonal fun i => s i ^ 2) :=
  @NewV13e.factorX_law I _ _ r μ a s

/-! ### `prop:factor-coupling`: Proposition G.29 (Verified one-sided Gaussian transfer) -/

/-- **Proposition G.29** `prop:factor-coupling`: Verified one-sided Gaussian transfer.

Manuscript: For any validated upper probability Q̄_b ≥ P(Y ∈ H̃_b) and ē ≥ min(1, Σ_i e_i), q_t(a)
≤ min{1, η + ē + Q̄_b}.

Lean: `NewV13e.factor_coupling` (`JointRootCert/NewV13e.lean`). As written, with the surrounding
definitions made explicit: the root risk satisfies q ≤ min{1, η + P(X ∈ H)}, the row differences
X_i − Y_i are N(d_i, v_i), and e_i are the one-sided difference tails of the thresholds b_i. The
companion derives the laws of the differences from a jointly Gaussian coupling (X, Y) with
positive semidefinite block covariance. -/
theorem prop_factor_coupling
    {Ω : Type u_1}
    {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω}
    {I : Type u_2}
    {C : Type u_3}
    [Fintype I]
    [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → I → ℝ)
    (Y : Ω → I → ℝ)
    (rows : C → Finset I)
    (t : C → I → ℝ)
    (b : I → ℝ)
    (d : I → ℝ)
    (v : I → NNReal)
    (hlaw : ∀ (i : I), ProbabilityTheory.HasLaw (fun ω => X ω i - Y ω i) (ProbabilityTheory.gaussianReal (d i) (v i)) P)
    {q : ENNReal}
    {η : ENNReal}
    {ebar : ENNReal}
    {Qbar : ENNReal}
    (hq : q ≤ min 1 (η + (P : Set Ω → ENNReal) (X ⁻¹' NewV13e.clauseUnion rows t)))
    (he : min 1
    (∑ i,
      if v i = 0 then if b i < d i then 1 else 0 else ENNReal.ofReal (NewV13e.Phibar ((b i - d i) / √(↑(v i) : ℝ)))) ≤
  ebar)
    (hQ : (P : Set Ω → ENNReal) (Y ⁻¹' NewV13e.clauseUnion rows fun c i => t c i - b i) ≤ Qbar) :
      q ≤ min 1 (η + ebar + Qbar) :=
  @NewV13e.factor_coupling Ω mΩ P I C _ _ X Y rows t b d v hlaw q η ebar Qbar hq he hQ

/-- Companion to Proposition G.29 `prop:factor-coupling`: the transfer for a verified joint Gaussian
coupling, with d_i, v_i and e_i computed from the block covariance. Lean:
`NewV13e.factor_coupling_gaussian` (`JointRootCert/NewV13e.lean`). -/
theorem prop_factor_coupling_gaussian
    {Ω : Type u_1}
    {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω}
    {I : Type u_2}
    {C : Type u_3}
    [Fintype I]
    [MeasureTheory.IsProbabilityMeasure P]
    [DecidableEq I]
    (X : Ω → I → ℝ)
    (Y : Ω → I → ℝ)
    (μ : I → ℝ)
    (μt : I → ℝ)
    (Cm : Matrix I I ℝ)
    (Ct : Matrix I I ℝ)
    (K0 : Matrix I I ℝ)
    (hS : (Matrix.fromBlocks Cm K0 K0.transpose Ct).PosSemidef)
    (hlaw : ProbabilityTheory.HasLaw (fun ω => WithLp.toLp 2 (Sum.elim (X ω) (Y ω)))
  (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (Sum.elim μ μt)) (Matrix.fromBlocks Cm K0 K0.transpose Ct)) P)
    (rows : C → Finset I)
    (t : C → I → ℝ)
    (b : I → ℝ)
    {q : ENNReal}
    {η : ENNReal}
    {ebar : ENNReal}
    {Qbar : ENNReal}
    (hq : q ≤ min 1 (η + (P : Set Ω → ENNReal) (X ⁻¹' NewV13e.clauseUnion rows t)))
    (he : min 1
    (∑ i,
      if (Cm i i + Ct i i - 2 * K0 i i).toNNReal = 0 then if b i < μ i - μt i then 1 else 0
      else ENNReal.ofReal (NewV13e.Phibar ((b i - (μ i - μt i)) / √(↑(Cm i i + Ct i i - 2 * K0 i i).toNNReal : ℝ)))) ≤
  ebar)
    (hQ : (P : Set Ω → ENNReal) (Y ⁻¹' NewV13e.clauseUnion rows fun c i => t c i - b i) ≤ Qbar) :
      q ≤ min 1 (η + ebar + Qbar) :=
  @NewV13e.factor_coupling_gaussian Ω mΩ P I C _ _ _ X Y μ μt Cm Ct K0 hS hlaw rows t b q η ebar Qbar hq he hQ

/-! ### `thm:factor-frontier`: Theorem G.30 (Exact conditional union and certified factor integration) -/

/-- **Theorem G.30** `thm:factor-frontier`: Exact conditional union and certified factor integration.

Manuscript: A deterministic diagram whose state at cut k is the subset of F_k of clauses whose
processed tests have all passed, together with an absorbing accepting state, evaluates U(z) = P(X
∈ H | Z = z) exactly by propagating independent row-bin probabilities. Its transition count,
excluding the absorbing state, is at most 𝓛 = Σ_i (q_i + 1) 2^{|F_{i−1}|} ≤ 2^w Σ_i (q_i + 1).
Each evaluation costs O(𝓛 + m) arithmetic operations. For a verified factor law, split [−R, R]^r
into boxes of side h with exact or validated masses w_B and outside mass w_tail, and evaluate U at
the coordinatewise minimum and maximum mean vectors of each box to obtain U_B^-, U_B^+. Then q_- =
Σ_B w_B U_B^- ≤ P(X ∈ H) ≤ q_+ = w_tail + Σ_B w_B U_B^+ and q_+ − q_- ≤ 2r e^{−R²/2} + h(Σ_{i :
s_i > 0} ‖a_i‖₁ / (s_i √(2π)) + T_0 √r), where T_0 = Σ_{i : s_i = 0} q_i counts the distinct
thresholds of zero-noise rows after constant rows are resolved. With verified scalar CDF and
box-mass enclosures, any positive bracket width is attainable at finite charged cost.

Lean: `NewV13e.frontier_exact` (`JointRootCert/NewV13e.lean`). The mathematical content is as
written. The main theorem is the exactness of the diagram for independent rows: the mass
propagated into the accepting state equals the probability of the union of the clause events.
Companions: the transition count as a cardinality; the bracket; the width (zero-noise rows are
assumed nonconstant, a_i ≠ 0 when s_i = 0, as “after constant rows are resolved”); attainability
of any width with a rational R and an integer N; and the Σ_i r_i bound for validated lower
bin-mass enclosures (from the paragraph after the theorem). Not formalised: the operation count
O(𝓛 + m) and the charged cost (they need a cost model), and validated quadrature enclosures for
the box masses. -/
theorem thm_factor_frontier
    {C : Type u_1}
    [Fintype C]
    {Ω : Type u_2}
    {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    (rows : C → Finset ℕ)
    (t : C → ℕ → ℝ)
    (f : C → ℕ)
    (l : C → ℕ)
    (hf : ∀ (c : C), ∀ i ∈ rows c, f c ≤ i)
    (hl : ∀ (c : C), ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ (c : C), f c ≤ l c)
    {m : ℕ}
    (hm : ∀ (c : C), l c < m)
    (X : ℕ → Ω → ℝ)
    (hX : ∀ (i : ℕ), Measurable (X i))
    (hind : ∀ k < m, ProbabilityTheory.IndepFun (fun (ω : Ω) (i : ↥(Finset.range k)) => X (↑i : ℕ) ω) (X k) P) :
      NewV13e.fdp rows t f l (fun (i : ℕ) => MeasureTheory.Measure.map (X i) P) m none =
        (P : Set Ω → ENNReal) {ω : Ω | ∃ (c : C), ∀ i ∈ rows c, t c i < X i ω} :=
  @NewV13e.frontier_exact C _ Ω mΩ P _ rows t f l hf hl hfl m hm X hX hind

/-- Companion to Theorem G.30 `thm:factor-frontier`: the set of executed transitions, excluding the
absorbing state, has cardinality at most 𝓛 ≤ 2^w Σ_i (q_i + 1). Lean:
`CloseV13.transition_count_card` (`JointRootCert/CloseV13.lean`). -/
theorem thm_factor_frontier_count
    {C : Type u_1}
    [Fintype C]
    {rows : C → Finset ℕ}
    {t : C → ℕ → ℝ}
    {f : C → ℕ}
    {l : C → ℕ}
    (hf : ∀ (c : C), ∀ i ∈ rows c, f c ≤ i)
    (hl : ∀ (c : C), ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ (c : C), f c ≤ l c)
    (m : ℕ)
    {w : ℕ}
    (hw : ∀ i < m, Finset.card (NewV13e.frontier f l i) ≤ w) :
      (CloseV13.execTransAll rows t f l m).Finite ∧
        (CloseV13.execTransAll rows t f l m).ncard ≤
            ∑ i ∈ Finset.range m, (Finset.card (CloseV13.thrN rows t i) + 1) * 2 ^ Finset.card (NewV13e.frontier f l i) ∧
          ∑ i ∈ Finset.range m, (Finset.card (CloseV13.thrN rows t i) + 1) * 2 ^ Finset.card (NewV13e.frontier f l i) ≤
            2 ^ w * ∑ i ∈ Finset.range m, (Finset.card (CloseV13.thrN rows t i) + 1) :=
  @CloseV13.transition_count_card C _ rows t f l hf hl hfl m w hw

/-- Companion to Theorem G.30 `thm:factor-frontier`: the bracket q_- ≤ P(X ∈ H) ≤ q_+. Lean:
`NewV13e.factor_box_bracket` (`JointRootCert/NewV13e.lean`). -/
theorem thm_factor_frontier_bracket
    {r : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    [Fintype C]
    (μ : I → ℝ)
    (a : I → Fin r → ℝ)
    (s : I → ℝ)
    (rows : C → Finset I)
    (t : C → I → ℝ)
    {R : ℝ}
    (hR : 0 < R)
    {N : ℕ}
    (hN : 0 < N) :
      NewV13e.qfMinus μ a s rows t R N ≤
          (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal)
            (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseUnion rows t) ∧
        (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal) (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseUnion rows t) ≤
          NewV13e.qfPlus μ a s rows t R N :=
  @NewV13e.factor_box_bracket r I C _ _ μ a s rows t R hR N hN

/-- Companion to Theorem G.30 `thm:factor-frontier`: the width bound for q_+ − q_-. Lean:
`NewV13e.factor_box_width` (`JointRootCert/NewV13e.lean`). -/
theorem thm_factor_frontier_width
    {r : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    [Fintype C]
    (μ : I → ℝ)
    (a : I → Fin r → ℝ)
    (s : I → ℝ)
    (rows : C → Finset I)
    (t : C → I → ℝ)
    (hs : ∀ (i : I), 0 ≤ s i)
    (ha : ∀ (i : I), s i = 0 → a i ≠ 0)
    {R : ℝ}
    (hR : 0 < R)
    {N : ℕ}
    (hN : 0 < N) :
      NewV13e.qfPlus μ a s rows t R N ≤
        NewV13e.qfMinus μ a s rows t R N +
          ENNReal.ofReal
            (2 * (↑r : ℝ) * Real.exp (-R ^ 2 / 2) +
              2 * R / (↑N : ℝ) *
                (∑ i with 0 < s i, (∑ k, |a i k|) / (s i * √(2 * Real.pi)) + (↑(NewV13e.T0 s rows t) : ℝ) * √(↑r : ℝ))) :=
  @NewV13e.factor_box_width r I C _ _ μ a s rows t hs ha R hR N hN

/-- Companion to Theorem G.30 `thm:factor-frontier`: any positive bracket width is attained by a
rational R and an integer N. Lean: `NewV13e.factor_box_width_attainable`
(`JointRootCert/NewV13e.lean`). -/
theorem thm_factor_frontier_attainable
    {r : ℕ}
    {I : Type u_1}
    {C : Type u_2}
    [Fintype I]
    [Fintype C]
    (μ : I → ℝ)
    (a : I → Fin r → ℝ)
    (s : I → ℝ)
    (rows : C → Finset I)
    (t : C → I → ℝ)
    (hs : ∀ (i : I), (0 : ℝ) ≤ s i)
    (ha : ∀ (i : I), s i = (0 : ℝ) → a i ≠ (0 : Fin r → ℝ))
    {ζ : ℝ}
    (hζ : (0 : ℝ) < ζ) :
      ∃ (R : ℚ) (N : ℕ),
        (0 : ℚ) < R ∧
          (0 : ℕ) < N ∧
            Fintype.card (Fin r → Fin N) = N ^ r ∧
              NewV13e.qfMinus μ a s rows t (↑R : ℝ) N ≤
                  (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal)
                    (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseUnion rows t) ∧
                (NewV13e.factorP r I : Set ((Fin r → ℝ) × (I → ℝ)) → ENNReal)
                      (NewV13e.factorX μ a s ⁻¹' NewV13e.clauseUnion rows t) ≤
                    NewV13e.qfPlus μ a s rows t (↑R : ℝ) N ∧
                  NewV13e.qfPlus μ a s rows t (↑R : ℝ) N ≤ NewV13e.qfMinus μ a s rows t (↑R : ℝ) N + ENNReal.ofReal ζ :=
  @NewV13e.factor_box_width_attainable r I C _ _ μ a s rows t hs ha ζ hζ

/-- Companion to Theorem G.30 `thm:factor-frontier`: with validated lower bin masses normalised by
their residuals r_i, the diagram value differs from P(X ∈ H) by at most Σ_i r_i. Lean:
`CloseV13.frontier_enclosure_bound` (`JointRootCert/CloseV13.lean`). -/
theorem thm_factor_frontier_enclosure
    {C : Type u_1}
    [Fintype C]
    {Ω : Type u_2}
    {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    (rows : C → Finset ℕ)
    (t : C → ℕ → ℝ)
    (f : C → ℕ)
    (l : C → ℕ)
    (hf : ∀ (c : C), ∀ i ∈ rows c, f c ≤ i)
    (hl : ∀ (c : C), ∀ i ∈ rows c, i ≤ l c)
    (hfl : ∀ (c : C), f c ≤ l c)
    {m : ℕ}
    (hm : ∀ (c : C), l c < m)
    (X : ℕ → Ω → ℝ)
    (hX : ∀ (i : ℕ), Measurable (X i))
    (hind : ∀ k < m, ProbabilityTheory.IndepFun (fun (ω : Ω) (i : ↥(Finset.range k)) => X (↑i : ℕ) ω) (X k) P)
    (lo : ℕ → ℕ → ℝ)
    (j0 : ℕ → ℕ)
    (hj0 : ∀ (i : ℕ), j0 i ≤ Finset.card (CloseV13.thrN rows t i))
    (hlo0 : ∀ (i j : ℕ), (0 : ℝ) ≤ lo i j)
    (hlo : ∀ (i j : ℕ), lo i j ≤ ((P : Set Ω → ENNReal) {ω : Ω | CloseV13.binIdx rows t i (X i ω) = j}).toReal) :
      (∀ (i : ℕ), (0 : ℝ) ≤ (1 : ℝ) - ∑ j ∈ Finset.range (Finset.card (CloseV13.thrN rows t i) + (1 : ℕ)), lo i j) ∧
        |((P : Set Ω → ENNReal) {ω : Ω | ∃ (c : C), ∀ i ∈ rows c, t c i < X i ω}).toReal -
              CloseV13.fdpBin rows t f l
                (fun (i j : ℕ) =>
                  lo i j +
                    if j = j0 i then (1 : ℝ) - ∑ j' ∈ Finset.range (Finset.card (CloseV13.thrN rows t i) + (1 : ℕ)), lo i j'
                    else (0 : ℝ))
                m none| ≤
          ∑ i ∈ Finset.range m, ((1 : ℝ) - ∑ j ∈ Finset.range (Finset.card (CloseV13.thrN rows t i) + (1 : ℕ)), lo i j) :=
  @CloseV13.frontier_enclosure_bound C _ Ω mΩ P _ rows t f l hf hl hfl m hm X hX hind lo j0 hj0 hlo0 hlo

/-! ### `prop:structural-intersection-risk`: Proposition G.31 (Verified Multi-Policy Structural Intersection Posterior-Risk Bound) -/

/-- **Proposition G.31** `prop:structural-intersection-risk`: Verified Multi-Policy Structural Intersection Posterior-Risk Bound.

Manuscript: Let θ | D_t ~ N(m_t, Σ_t) and let B_t(a) be the excluded frontier boundary of root
action a in a growing prefix-DAG. For any excluded cell P: (1) if a dual-certified
capacity-exchange set E(P) = {e_1, …, e_M} maps every absent-site completion z ∈ L(P) ∖ L(a) into
M distinct feasible retained completions in L(a) with contrast rows G_P = [φ(e_j) − φ(a)]_j (plus
an optional wrong-variant branch bound p_wrong(P)), then for every subset S of the rows, P(∃ z ∈
L(P) : φ(z)ᵀθ − max_{y ∈ L(a)} φ(y)ᵀθ > ε | D_t) ≤ p_wrong(P) + min{q_QP(G_{P,S}, ε), P(G_{P,S} θ
> ε1 | D_t)}, where q_QP is the minimal scalar mixture tail; (2) even when E(P) = ∅, with c_P the
accumulated prefix feature, s̄_P a deterministic bound on the remaining completion bonus failing
with posterior probability at most α_sl, and W_S materialized retained witnesses with rows G_W =
[c_P − φ(y)]_{y ∈ W_S}, the cell risk is at most α_sl + min{q_QP(G_W, ε − s̄_P), P(G_W θ > (ε −
s̄_P)1 | D_t)}; (3) a validated upper enclosure of each probability may be summed over the
excluded cover, clipping the result at one and charging any structural failure probability, and a
partial nonnegative sum exceeding δ can reject the proposed certificate early.

Lean: `NewV13e.exchange_intersection_bound` (`JointRootCert/NewV13e.lean`). The main theorem is
(1) in abstract form: the posterior is any law `ν` of θ (not necessarily Gaussian), and the
exchange maps and the wrong-variant bound are hypotheses, as in the text. The companions
`_commuting` and `_commuting_witness` instantiate (1) and (2) on the commuting-upgrade DAG of
`thm:ev9-ev12-symbolic`: (1) for every cell, with p_wrong(P) the explicit sum over wrong variants
in P and feasible future wrong variants, and (2) with α_sl the per-move union bound. In (1) the
minimum is redundant for a nonempty row subset (the orthant probability is at most every mixture
tail). Clause (3) is formalised for its mathematical content; the remarks on the numerical
integration used in the experiments are not statements. -/
theorem prop_structural_intersection_risk
    {Ω : Type u_1}
    {mΩ : MeasurableSpace Ω}
    {ν : MeasureTheory.Measure Ω}
    {Z : Type u_2}
    {ι : Type u_3}
    [Fintype ι]
    {J : Type u_4}
    (θ : Ω → ι → ℝ)
    (φ : Z → ι → ℝ)
    (La : Finset Z)
    (hLa : La.Nonempty)
    (Lmain : Set Z)
    (Lw : Set Z)
    (g : J → ι → ℝ)
    (e : J → Z → Z)
    (hmem : ∀ (j : J), ∀ z ∈ Lmain, z ∉ La → e j z ∈ La)
    (hcon : ∀ (j : J), ∀ z ∈ Lmain, z ∉ La → φ z - φ (e j z) = g j)
    {ε : ℝ}
    (hε : 0 ≤ ε)
    {pw : ENNReal}
    (hpw : (ν : Set Ω → ENNReal) {ω | ∃ z ∈ Lw, ε < φ z ⬝ᵥ θ ω - La.sup' hLa fun y => φ y ⬝ᵥ θ ω} ≤ pw)
    (S : Finset J) :
      (ν : Set Ω → ENNReal) {ω | ∃ z ∈ Lmain ∪ Lw, ε < φ z ⬝ᵥ θ ω - La.sup' hLa fun y => φ y ⬝ᵥ θ ω} ≤
        pw + min (NewV13e.qQP ν S (fun j ω => g j ⬝ᵥ θ ω) ε) ((ν : Set Ω → ENNReal) {ω | ∀ j ∈ S, ε < g j ⬝ᵥ θ ω}) :=
  @NewV13e.exchange_intersection_bound Ω mΩ ν Z ι _ J θ φ La hLa Lmain Lw g e hmem hcon ε hε pw hpw S

/-- Companion to Proposition G.31 `prop:structural-intersection-risk`: (2) in abstract form: the
materialized-witness intersection bound. Lean: `NewV13e.witness_intersection_bound`
(`JointRootCert/NewV13e.lean`). -/
theorem prop_structural_intersection_risk_witness
    {Ω : Type u_1}
    {mΩ : MeasurableSpace Ω}
    {ν : MeasureTheory.Measure Ω}
    {Z : Type u_2}
    {ι : Type u_3}
    [Fintype ι]
    (θ : Ω → ι → ℝ)
    (φ : Z → ι → ℝ)
    (La : Finset Z)
    (hLa : La.Nonempty)
    (LP : Set Z)
    (cP : ι → ℝ)
    (sbar : ℝ)
    (B : Set Ω)
    (hB : ∀ ω ∈ B, ∀ z ∈ LP, φ z ⬝ᵥ θ ω ≤ cP ⬝ᵥ θ ω + sbar)
    {α : ENNReal}
    (hα : (ν : Set Ω → ENNReal) Bᶜ ≤ α)
    (W : Finset Z)
    (hW : W ⊆ La)
    (ε : ℝ) :
      (ν : Set Ω → ENNReal) {ω | ∃ z ∈ LP, ε < φ z ⬝ᵥ θ ω - La.sup' hLa fun y => φ y ⬝ᵥ θ ω} ≤
        α +
          min (NewV13e.qQP ν W (fun y ω => (cP - φ y) ⬝ᵥ θ ω) (ε - sbar))
            ((ν : Set Ω → ENNReal) {ω | ∀ y ∈ W, ε - sbar < (cP - φ y) ⬝ᵥ θ ω}) :=
  @NewV13e.witness_intersection_bound Ω mΩ ν Z ι _ θ φ La hLa LP cP sbar B hB α hα W hW ε

/-- Companion to Proposition G.31 `prop:structural-intersection-risk`: (3): validated enclosures may
be summed, clipped at one and charged η; a partial sum exceeding δ rejects. Lean:
`NewV13e.safe_numerical_direction` (`JointRootCert/NewV13e.lean`). -/
theorem prop_structural_intersection_risk_numerical
    {Ω : Type u_1}
    {mΩ : MeasurableSpace Ω}
    {ν : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ν]
    {B : Type u_4}
    [Fintype B]
    (Wrong : Set Ω)
    (G : Set Ω)
    (Fail : B → Set Ω)
    (hcov : Wrong ∩ G ⊆ ⋃ P, Fail P)
    {η : ENNReal}
    (hη : (ν : Set Ω → ENNReal) Gᶜ ≤ η)
    (ub : B → ENNReal)
    (hub : ∀ (P : B), (ν : Set Ω → ENNReal) (Fail P) ≤ ub P) :
      (ν : Set Ω → ENNReal) Wrong ≤ min 1 (η + ∑ P, ub P) ∧ ∀ (T : Finset B), ∀ δ < ∑ P ∈ T, ub P, δ < η + ∑ P, ub P :=
  @NewV13e.safe_numerical_direction Ω mΩ ν _ B _ Wrong G Fail hcov η hη ub hub

/-- Companion to Proposition G.31 `prop:structural-intersection-risk`: (1) for every cell of the
commuting-upgrade DAG, with the explicit wrong-variant term. Lean:
`FinalST.commuting_exchange_intersection_all` (`JointRootCert/FinalST.lean`). -/
theorem prop_structural_intersection_risk_commuting
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    {n : Type u_4}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype n]
    [Fintype M]
    [Fintype Site]
    {Ω : Type u_5}
    {mΩ : MeasurableSpace Ω}
    {ν : MeasureTheory.Measure Ω}
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (D : ℕ)
    (g : M → n → ℝ)
    (hc : ∀ (m : M) (k : K), 0 ≤ c m k)
    (θ : Ω → n → ℝ)
    (a : M)
    (P : Finset M)
    (hLa : (CloseST.retained site c Bcap D a).Nonempty)
    (Uw : K → ℝ)
    (hUw : CloseST.ValidEnv site c Bcap D P (CloseST.unusedSites site P) Uw)
    (Uabs : K → ℝ)
    (hUabs : CloseST.ValidEnv site c Bcap D P ((CloseST.unusedSites site P).erase (site a)) Uabs)
    (Uβ : M → K → ℝ)
    (hUβ : ∀ (β : M),
  site β = site a → CloseST.ValidEnv site c Bcap D (insert β P) ((CloseST.unusedSites site P).erase (site a)) (Uβ β))
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (S : Finset ↥(CloseST.eligible c Bcap a P Uabs)) :
      (ν : Set Ω → ENNReal)
          {ω |
            ∃ Z,
              CloseST.Legal site c Bcap D Z ∧
                P ⊆ Z ∧
                  ε <
                    CloseST.feat g Z ⬝ᵥ θ ω - (CloseST.retained site c Bcap D a).sup' hLa fun Y => CloseST.feat g Y ⬝ᵥ θ ω} ≤
        ((∑ b ∈ P with site b = site a ∧ b ≠ a,
              if ∀ (k : K), Uw k + c a k - c b k ≤ Bcap k then (ν : Set Ω → ENNReal) {ω | ε < (g b - g a) ⬝ᵥ θ ω}
              else (ν : Set Ω → ENNReal) Set.univ) +
            ∑ β ∈ CloseST.wrongVariants site c Bcap D a P,
              if ∀ (k : K), Uβ β k + c a k - c β k ≤ Bcap k then (ν : Set Ω → ENNReal) {ω | ε < (g β - g a) ⬝ᵥ θ ω}
              else (ν : Set Ω → ENNReal) Set.univ) +
          min (NewV13e.qQP ν S (fun j ω => (g (↑j : M) - g a) ⬝ᵥ θ ω) ε)
            ((ν : Set Ω → ENNReal) {ω | ∀ j ∈ S, ε < (g (↑j : M) - g a) ⬝ᵥ θ ω}) :=
  @FinalST.commuting_exchange_intersection_all M Site K n _ _ _ _ _ _ Ω mΩ ν site c Bcap D g hc θ a P hLa Uw hUw Uabs hUabs Uβ hUβ ε hε S

/-- Companion to Proposition G.31 `prop:structural-intersection-risk`: (2) on the commuting-upgrade
DAG, with α_sl the per-move union bound. Lean: `CloseST.commuting_witness_intersection`
(`JointRootCert/CloseST.lean`). -/
theorem prop_structural_intersection_risk_commuting_witness
    {M : Type u_1}
    {Site : Type u_2}
    {K : Type u_3}
    {n : Type u_4}
    [Fintype K]
    [DecidableEq M]
    [DecidableEq Site]
    [Fintype n]
    [Fintype M]
    [Fintype Site]
    {Ω : Type u_5}
    {mΩ : MeasurableSpace Ω}
    {ν : MeasureTheory.Measure Ω}
    (site : M → Site)
    (c : M → K → ℝ)
    (Bcap : K → ℝ)
    (D : ℕ)
    (g : M → n → ℝ)
    (θ : Ω → n → ℝ)
    (a : M)
    (P : Finset M)
    (hLa : (CloseST.retained site c Bcap D a).Nonempty)
    (u : M → ℝ)
    (sbar : ℝ)
    (hsbar : ∀ (R : Finset M),
  Finset.card R = D - Finset.card P →
    Set.InjOn site (↑R : Set M) → (∀ m ∈ R, site m ∈ CloseST.unusedSites site P) → ∑ m ∈ R, u m ≤ sbar)
    (W : Finset (Finset M))
    (hW : W ⊆ CloseST.retained site c Bcap D a)
    (ε : ℝ) :
      (ν : Set Ω → ENNReal)
          {ω |
            ∃ Z,
              CloseST.Legal site c Bcap D Z ∧
                P ⊆ Z ∧
                  ε <
                    CloseST.feat g Z ⬝ᵥ θ ω - (CloseST.retained site c Bcap D a).sup' hLa fun Y => CloseST.feat g Y ⬝ᵥ θ ω} ≤
        ∑ m ∈ CloseST.unusedMoves site P, (ν : Set Ω → ENNReal) {ω | u m < g m ⬝ᵥ θ ω} +
          min (NewV13e.qQP ν W (fun Y ω => (CloseST.feat g P - CloseST.feat g Y) ⬝ᵥ θ ω) (ε - sbar))
            ((ν : Set Ω → ENNReal) {ω | ∀ Y ∈ W, ε - sbar < (CloseST.feat g P - CloseST.feat g Y) ⬝ᵥ θ ω}) :=
  @CloseST.commuting_witness_intersection M Site K n _ _ _ _ _ _ Ω mΩ ν site c Bcap D g θ a P hLa u sbar hsbar W hW ε

end JointRootCert.Manuscript
