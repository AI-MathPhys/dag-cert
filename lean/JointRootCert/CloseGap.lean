/-
Glue for audit round 3: `thm:c11-single-cost` (proved in `CloseC10`) discharges the single input
`CloseC12.C11SingleCost` of the gap-exact chain, so `thm:c12-cost`, `lem:c13-epoch-cost`,
`thm:c13-total`, `cor:c13-exact` (and with them the main-text `thm:main-gap-exact`) hold with no
cost hypothesis.
-/
import JointRootCert.CloseC10
import JointRootCert.CloseC12

universe u

namespace JointRootCert.CloseGap

open MeasureTheory Lean Elab Command Meta

theorem Dr_eq (s r : ℝ) : CloseC12.Dr s r = CloseC10.Dr s r := rfl

theorem Br_eq (η s r : ℝ) : CloseC12.Br η s r = CloseC10.Br η s r := rfl

/-- `thm:c11-single-cost`, in the form the C12/C13 composition consumes. -/
theorem c11SingleCost : CloseC12.C11SingleCost.{u} := by
  intro Ω m0 μ _ 𝒞 ℱ Yc Ye θ s r η T stop H hr hr16 hη hη1 hs hs4 hθ hT h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10 h11
  rw [Br_eq]
  exact CloseC10.c11_single_cost 𝒞 ℱ Yc Ye θ s r η T stop H hr hr16 hη hη1 hs hs4 hθ hT h1 h2 h3 h4
    h5 h6 h7 h8 h9 h10 h11

/-- `discharge_cost new old`: restate the theorem `old`, which takes a hypothesis
`CloseC12.C11SingleCost`, with that hypothesis filled in by `c11SingleCost`.  All other binders
are kept, so `new` is `old` with one hypothesis fewer. -/
elab "discharge_cost " n:ident o:ident : command => do
  let oName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo o
  let info ← getConstInfo oName
  let lvls := info.levelParams
  liftTermElabM do
    let cst := mkConst oName (lvls.map mkLevelParam)
    let (val, ty) ← forallTelescope info.type fun xs _ => do
      let mut keep : Array Expr := #[]
      let mut args : Array Expr := #[]
      let mut found := false
      for x in xs do
        let xt ← inferType x
        if !found && xt.getAppFn.isConstOf ``CloseC12.C11SingleCost then
          let us := xt.getAppFn.constLevels!
          args := args.push (mkConst ``c11SingleCost us)
          found := true
        else
          keep := keep.push x
          args := args.push x
      unless found do throwError "no C11SingleCost hypothesis in {oName}"
      let body := mkAppN cst args
      let bty ← inferType body
      return (← mkLambdaFVars keep body, ← mkForallFVars keep bty)
    let val ← instantiateMVars val
    let ty ← instantiateMVars ty
    addDecl <| Declaration.thmDecl
      { name := (← getCurrNamespace) ++ n.getId, levelParams := lvls, type := ty, value := val }

-- `thm:c12-cost` (both lines of `eq:c12-cost`), with no cost hypothesis.
discharge_cost c12_cost CloseC12.c12_cost_concrete
-- `thm:c12-cost`, order form `eq:c12-order`, with no cost hypothesis.
discharge_cost c12_cost_order CloseC12.c12_cost_order_concrete
-- `lem:c13-epoch-cost`, with no cost hypothesis.
discharge_cost c13_epoch_cost CloseC12.c13_epoch_cost_concrete
-- `thm:c13-total` (`eq:c13-total`), with no cost hypothesis.
discharge_cost c13_total CloseC12.c13_total_concrete
-- `thm:c13-total`, order form `eq:c13-order` (the cost clause of the main-text
-- `thm:main-gap-exact`), with no cost hypothesis.
discharge_cost c13_total_order CloseC12.c13_total_order_concrete
-- `cor:c13-exact` in full, with no cost hypothesis.
discharge_cost c13_exact CloseC12.c13_exact_concrete
-- `eq:c13-total` on the explicit Bernoulli product space, with no hypothesis beyond the
-- parameters.
discharge_cost c13_total_bernoulli CloseC12.c13_total_bernoulli


end JointRootCert.CloseGap
