import NumLeanAD.Tactic.FwdDeriv.Projection

namespace NumLean.Tactic.FwdDeriv.Test

open Lean Meta

axiom identityFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ => z) x x (x, dx) out

axiom constantFixture (x dx k : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun _ : ℝ => k) x k (x, dx) out

axiom oneFixture (a b c da db dc : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun z : ℝ × (ℝ × ℝ) => z.2.1)
    (a, (b, c)) b ((a, (b, c)), (da, (db, dc))) out

axiom sparseFixture (a b c d e da db dc dd de : ℝ)
    (out : (ℝ × ℝ) × (ℝ × ℝ)) :
  HasFwdDeriv ℝ (fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) => (z.1, z.2.2.2.1))
    (a, (b, (c, (d, e)))) (a, d)
    ((a, (b, (c, (d, e)))), (da, (db, (dc, (dd, de))))) out

private partial def synthStructural (goal : Goal) : FwdDerivM Result := do
  let some result ← dispatchStructural goal synthStructural
    | throwError "structural test callback reached a non-structural goal"
  pure result

private def runFixture (name : Name) (expected : Array Expr → MetaM Expr)
    (expectedProjections : Nat) : MetaM Unit := do
  let info ← getConstInfo name
  forallTelescope info.type fun xs target => do
    let targetArgs := target.getAppArgs
    let outputType ← inferType targetArgs.back!
    let run (mode : ProofMode) := do
      let output ← mkFreshExprSyntheticOpaqueMVar outputType
      let candidateTarget := mkAppN target.getAppFn
        (targetArgs.set! (targetArgs.size - 1) output)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar candidateTarget
      let decl ← recognize proofGoal.mvarId!
      let (result, state) ← ((synthStructural decl.goal).run
        { config := { proof := mode } }).run {}
      pure (decl, result, state)
    let (decl, result, state) ← run .full
    let (_, synthetic, syntheticState) ← run .synthetic
    let expectedOutput ← expected xs
    unless ← isDefEq result.ydy expectedOutput do
      throwError "{name}: generated output{indentExpr result.ydy}\ndoes not match{indentExpr expectedOutput}"
    let some proof := result.proof | throwError "{name}: no full proof was generated"
    unless ← isDefEq (← inferType proof) (mkApp decl.goal.abstractedTarget result.ydy) do
      throwError "{name}: generated proof has the wrong type"
    unless state.statistics.projectionCount == expectedProjections do
      throwError "{name}: expected {expectedProjections} projection dispatches, got {state.statistics.projectionCount}"
    unless ← isDefEq result.ydy synthetic.ydy do
      throwError "{name}: full and synthetic projection outputs differ"
    if synthetic.proof.isSome then throwError "{name}: synthetic projection retained a proof"
    unless syntheticState.statistics.projectionCount == expectedProjections do
      throwError "{name}: synthetic mode selected a different structural path"

run_meta runFixture ``identityFixture (fun xs => mkAppM ``Prod.mk #[xs[0]!, xs[1]!]) 0
run_meta do
  runFixture ``constantFixture (fun xs => do
    let zeroInst ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``Zero) (← inferType xs[2]!))
    let zero := mkApp2 (← mkConstWithFreshMVarLevels ``Zero.zero) (← inferType xs[2]!) zeroInst
    mkAppM ``Prod.mk #[xs[2]!, zero]) 0
run_meta do
  runFixture ``oneFixture (fun xs => mkAppM ``Prod.mk #[xs[1]!, xs[4]!]) 1
run_meta do
  runFixture ``sparseFixture (fun xs => do
    let primal ← mkAppM ``Prod.mk #[xs[0]!, xs[3]!]
    let tangent ← mkAppM ``Prod.mk #[xs[5]!, xs[8]!]
    mkAppM ``Prod.mk #[primal, tangent]) 1

end NumLean.Tactic.FwdDeriv.Test
