import NumLeanAD.Tactic.FwdDeriv.Structural

namespace NumLean.Tactic.FwdDeriv.Test

open Lean Meta

axiom simpleLetFixture (x dx : ℝ) (out : ℝ × ℝ) :
  HasFwdDeriv ℝ (fun x : ℝ => let y := x; y) x (let y := x; y) (x, dx) out

axiom dependentLetFixture (x dx : ℝ) (out : (ℝ × ℝ) × (ℝ × ℝ)) :
  HasFwdDeriv ℝ (fun x : ℝ => let y := x; (y, x)) x
    (let y := x; (y, x)) (x, dx) out

axiom nestedLetFixture (x dx : ℝ)
    (out : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :
  HasFwdDeriv ℝ
    (fun x : ℝ => let y := x; let z := (y, x); (z, (y, x))) x
    (let y := x; let z := (y, x); (z, (y, x))) (x, dx) out

axiom piFixture (x dx : ℝ) (out : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
  HasFwdDeriv ℝ (fun x : ℝ => fun _ : Fin 3 => x) x (fun _ : Fin 3 => x) (x, dx) out

private partial def synthStructural (goal : Goal) : FwdDerivM Result := do
  if let some result ← dispatchStructural goal synthStructural then return result
  if let some result ← dispatchBinderStructural goal synthStructural then return result
  throwError "binder structural test callback reached a non-structural goal\nx:{indentExpr goal.x}\ny:{indentExpr goal.y}"

private def runFixture (name : Name) (expected : Array Expr → MetaM Expr) : MetaM Unit := do
  let info ← getConstInfo name
  forallTelescope info.type fun xs target => do
    let args := target.getAppArgs
    let outputType ← inferType args.back!
    let output ← mkFreshExprSyntheticOpaqueMVar outputType
    let proofGoal ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN target.getAppFn (args.set! (args.size - 1) output))
    let decl ← recognize proofGoal.mvarId!
    let (result, _) ← ((synthStructural decl.goal).run {}).run {}
    let syntheticOutput ← mkFreshExprSyntheticOpaqueMVar outputType
    let syntheticGoal ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN target.getAppFn (args.set! (args.size - 1) syntheticOutput))
    let syntheticDecl ← recognize syntheticGoal.mvarId!
    let (synthetic, _) ← ((synthStructural syntheticDecl.goal).run
      { config := { proof := .synthetic } }).run {}
    let expectedOutput ← expected xs
    unless ← isDefEq result.ydy expectedOutput do
      throwError "{name}: generated output{indentExpr result.ydy}\ndoes not match{indentExpr expectedOutput}"
    let some proof := result.proof | throwError "{name}: no full proof was generated"
    unless ← isDefEq (← inferType proof) (mkApp decl.goal.abstractedTarget result.ydy) do
      throwError "{name}: generated proof has the wrong type"
    unless ← isDefEq result.ydy synthetic.ydy do
      throwError "{name}: full and synthetic structural outputs differ"
    if synthetic.proof.isSome then
      throwError "{name}: synthetic structural result retained a proof"

run_meta runFixture ``simpleLetFixture fun xs => mkAppM ``Prod.mk #[xs[0]!, xs[1]!]

run_meta runFixture ``dependentLetFixture fun xs => do
  let primal ← mkAppM ``Prod.mk #[xs[0]!, xs[0]!]
  let tangent ← mkAppM ``Prod.mk #[xs[1]!, xs[1]!]
  mkAppM ``Prod.mk #[primal, tangent]

run_meta runFixture ``nestedLetFixture fun xs => do
  let pair ← mkAppM ``Prod.mk #[xs[0]!, xs[0]!]
  let dpair ← mkAppM ``Prod.mk #[xs[1]!, xs[1]!]
  mkAppM ``Prod.mk #[← mkAppM ``Prod.mk #[pair, pair], ← mkAppM ``Prod.mk #[dpair, dpair]]

run_meta runFixture ``piFixture fun xs => do
  let indexType ← mkAppM ``Fin #[mkNatLit 3]
  withLocalDeclD `i indexType fun i => do
    let primal ← mkLambdaFVars #[i] xs[0]!
    let tangent ← mkLambdaFVars #[i] xs[1]!
    mkAppM ``Prod.mk #[primal, tangent]

end NumLean.Tactic.FwdDeriv.Test
