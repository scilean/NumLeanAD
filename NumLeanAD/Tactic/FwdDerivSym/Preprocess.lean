import NumLeanAD.Tactic.FwdDerivSym.Types

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

structure Preprocessed where
  target : Expr
  targetArgs : Array Expr
  scalar : Expr
  sourceTangent : Expr
  targetTangent : Expr
  sourcePoint : Expr
  targetPoint : Expr
  structures : CalculusStructures
  fn : Expr
  x : Expr
  y : Expr
  xdx : Expr
  outputType : Expr
  outputMVar : MVarId
  localContext : LocalContext

private def rejectMVars (label : String) (expr : Expr) : MetaM Unit := do
  if expr.hasExprMVar || expr.hasLevelMVar then
    throwError "fwd_deriv_sym: unresolved metavariable in {label}{indentExpr expr}"

private def preprocessCore (goal : MVarId) (_config : Config) : MetaM Preprocessed := goal.withContext do
  goal.checkNotAssigned `fwdDerivSym
  let target ← instantiateMVars (← goal.getType)
  let target ← withTransparency .reducible <| whnf target
  if target.hasLevelMVar then
    throwError "fwd_deriv_sym: unresolved universe metavariable in target"
  let args := target.getAppArgs
  unless RelationLayout.isRelationApp target do
    throwError "fwd_deriv_sym: expected a goal headed by NumLean.HasFwdDeriv, got{indentExpr target}"
  let outputIndex := RelationLayout.outputIndex args
  let output := args[outputIndex]!
  let .mvar outputMVar := output
    | throwError "fwd_deriv_sym: the HasFwdDeriv output must be a generated metavariable"
  if ← outputMVar.isAssigned then
    throwError "fwd_deriv_sym: the HasFwdDeriv output must be unassigned"
  let outputType ← instantiateMVars (← inferType output)
  let stable := ((Array.range outputIndex).map fun i =>
    (s!"HasFwdDeriv argument {i}", args[i]!)).push
    ("output type", outputType)
  for (label, expr) in stable do rejectMVars label expr
  let mvars := (target.collectMVars {}).result
  unless mvars.all (· == outputMVar) do
    throwError "fwd_deriv_sym: target contains an unresolved metavariable other than its output"
  let some structures := CalculusStructures.ofHasFwdDerivArgs args
    | throwError "fwd_deriv_sym: malformed HasFwdDeriv calculus arguments"
  let xdxIndex := RelationLayout.dualInputIndex args
  let functionIndex := RelationLayout.functionIndex args
  let x ← RelationLayout.point args[xdxIndex]!
  let y ← RelationLayout.body args[functionIndex]! x
  pure {
    target, targetArgs := args, scalar := args[0]!, sourceTangent := args[1]!,
    targetTangent := args[2]!, sourcePoint := args[3]!, targetPoint := args[4]!, structures,
    fn := args[functionIndex]!, x, y,
    xdx := args[xdxIndex]!, outputType, outputMVar,
    localContext := (← getLCtx)
  }

/-- Recognize and sanitize a forward-derivative goal in its caller's transaction. -/
def preprocess (goal : MVarId) (config : Config := {}) : MetaM Preprocessed :=
  preprocessCore goal config

end NumLean.Tactic.FwdDerivSym
