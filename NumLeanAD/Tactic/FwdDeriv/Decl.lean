import NumLeanAD.AD.HasFwdDeriv
import NumLeanAD.Tactic.FwdDeriv.Types

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

private partial def closeLevelMVars (level : Level) : MetaM Level := do
  match ← instantiateLevelMVars level with
  | .mvar _ => pure .zero
  | .succ level => return .succ (← closeLevelMVars level)
  | .max left right => return .max (← closeLevelMVars left) (← closeLevelMVars right)
  | .imax left right => return .imax (← closeLevelMVars left) (← closeLevelMVars right)
  | level => pure level

private partial def closeExprLevelMVarsAux : Expr → MetaM Expr
  | .const name levels => return .const name (← levels.mapM closeLevelMVars)
  | .sort level => return .sort (← closeLevelMVars level)
  | .app fn arg => return .app (← closeExprLevelMVarsAux fn) (← closeExprLevelMVarsAux arg)
  | .lam name type body info =>
      return .lam name (← closeExprLevelMVarsAux type) (← closeExprLevelMVarsAux body) info
  | .forallE name type body info =>
      return .forallE name (← closeExprLevelMVarsAux type) (← closeExprLevelMVarsAux body) info
  | .letE name type value body nondep =>
      return .letE name (← closeExprLevelMVarsAux type) (← closeExprLevelMVarsAux value)
        (← closeExprLevelMVarsAux body) nondep
  | .mdata data body => return .mdata data (← closeExprLevelMVarsAux body)
  | .proj name index body => return .proj name index (← closeExprLevelMVarsAux body)
  | expr => pure expr

/-- Instantiate constrained universe metavariables and close genuinely unconstrained ones at `0`. -/
def closeExprLevelMVars (expr : Expr) : MetaM Expr := do
  for levelMVarId in (collectLevelMVars {} expr).result do
    match ← instantiateLevelMVars (.mvar levelMVarId) with
    | .mvar unresolved => assignLevelMVar unresolved .zero
    | _ => pure ()
  closeExprLevelMVarsAux expr

def hasUnresolvedLevelMVars (expr : Expr) : MetaM Bool := do
  for levelMVarId in (collectLevelMVars {} expr).result do
    if (← instantiateLevelMVars (.mvar levelMVarId)).isMVar then return true
  return false

/-- A recognized caller goal. The search-facing `goal` does not retain `output`. -/
structure Decl where
  mvarId : MVarId
  goal : Goal
  output : Expr

private def throwNotFwdDeriv (target : Expr) : MetaM α :=
  throwError "expected a goal headed by NumLean.HasFwdDeriv, got{indentExpr target}"

/-- Recognize a fully applied `NumLean.HasFwdDeriv` goal and abstract only its final output argument. -/
def recognize (mvarId : MVarId) : MetaM Decl := mvarId.withContext do
  mvarId.checkNotAssigned `recognize
  let target ← instantiateMVars (← mvarId.getType)
  let target ← whnf target
  unless RelationLayout.isRelationApp target do
    throwNotFwdDeriv target
  let head := target.getAppFn
  let args := target.getAppArgs
  let output := args[RelationLayout.outputIndex]!
  let outputType ← inferType output
  let abstractedTarget ← withLocalDeclD `ydy outputType fun ydy => do
    let body := mkAppN head (args.set! RelationLayout.outputIndex ydy)
    mkLambdaFVars #[ydy] body
  let xdx := args[RelationLayout.dualInputIndex]!
  let x ← whnf (← mkAppM ``Prod.fst #[xdx])
  let f := args[RelationLayout.functionIndex]!
  let y ← RelationLayout.body f x
  return {
    mvarId
    output
    goal := {
      abstractedTarget
      𝕜 := args[RelationLayout.scalarIndex]!
      f
      x
      y
      xdx
    }
  }

/-- Create an output metavariable and target isolated from the caller's output metavariable. -/
def Goal.mkFreshCandidate (goal : Goal) : MetaM NumLean.Tactic.FwdDeriv.Candidate := do
  let targetType ← inferType goal.abstractedTarget
  let targetType ← whnf targetType
  let .forallE _ outputType _ _ := targetType
    | throwError "invalid abstracted HasFwdDeriv target{indentExpr goal.abstractedTarget}"
  let ydy ← mkFreshExprMVar (some outputType) .natural `ydy
  return { ydy, target := mkApp goal.abstractedTarget ydy }

/--
Commit a fully validated result to the caller. Validation and both assignments are transactional;
in particular, a failed commit cannot leave the caller's output assigned. Full mode assigns the
validated proof; profiling-only synthetic mode assigns a closed synthetic sorry after output
unification.
-/
def Decl.commit (decl : Decl) (result : Result) (mode : ProofMode := .full) : MetaM Unit := decl.mvarId.withContext do
  decl.mvarId.checkNotAssigned `Decl.commit
  let savedState ← saveState
  try
    if result.ydy.hasExprMVar || result.ydy.hasLevelMVar ||
        result.proof.any fun proof => proof.hasExprMVar || proof.hasLevelMVar then
      throwError "cannot commit a forward-derivative result with unresolved metavariables"
    let expectedTarget := mkApp decl.goal.abstractedTarget result.ydy
    withAssignableSyntheticOpaque do
      unless ← isDefEq decl.output result.ydy do
        throwError "forward-derivative result output is incompatible with the caller output"
    match mode with
    | .full =>
      let some proof := result.proof
        | throwError "cannot commit a forward-derivative result without a full proof"
      unless ← isDefEq (← inferType proof) expectedTarget do
        throwError "forward-derivative result proof has type{indentExpr (← inferType proof)}\nbut expected{indentExpr expectedTarget}"
      decl.mvarId.assign proof
    | .synthetic =>
      -- Profiling only and intentionally unsound: search validated the proposition, but the caller
      -- receives a closed synthetic sorry so no unresolved metavariable escapes into elaboration.
      decl.mvarId.assign (← mkSorry expectedTarget true)
  catch ex =>
    restoreState savedState
    throw ex

end NumLean.Tactic.FwdDeriv
