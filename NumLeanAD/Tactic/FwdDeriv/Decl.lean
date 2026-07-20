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

private partial def instantiateMVarsDAGAux (expr : Expr) (cache : ExprMap Expr) :
    MetaM (Expr × ExprMap Expr) := do
  if let some result := cache[expr]? then return (result, cache)
  let (result, cache) ← match expr with
    | .mvar mvarId =>
      match ← getExprMVarAssignment? mvarId with
      | some value => instantiateMVarsDAGAux value cache
      | none => pure (expr, cache)
    | .const name levels => pure (.const name (← levels.mapM instantiateLevelMVars), cache)
    | .sort level => pure (.sort (← instantiateLevelMVars level), cache)
    | .app fn arg =>
      let (fn, cache) ← instantiateMVarsDAGAux fn cache
      let (arg, cache) ← instantiateMVarsDAGAux arg cache
      pure (.app fn arg, cache)
    | .lam name type body info =>
      let (type, cache) ← instantiateMVarsDAGAux type cache
      let (body, cache) ← instantiateMVarsDAGAux body cache
      pure (.lam name type body info, cache)
    | .forallE name type body info =>
      let (type, cache) ← instantiateMVarsDAGAux type cache
      let (body, cache) ← instantiateMVarsDAGAux body cache
      pure (.forallE name type body info, cache)
    | .letE name type value body nondep =>
      let (type, cache) ← instantiateMVarsDAGAux type cache
      let (value, cache) ← instantiateMVarsDAGAux value cache
      let (body, cache) ← instantiateMVarsDAGAux body cache
      pure (.letE name type value body nondep, cache)
    | .mdata data body =>
      let (body, cache) ← instantiateMVarsDAGAux body cache
      pure (.mdata data body, cache)
    | .proj name index body =>
      let (body, cache) ← instantiateMVarsDAGAux body cache
      pure (.proj name index body, cache)
    | expr => pure (expr, cache)
  return (result, cache.insert expr result)

/-- Instantiate assigned metavariables once per shared expression node. -/
def instantiateMVarsDAG (expr : Expr) : MetaM Expr :=
  return (← instantiateMVarsDAGAux expr {}).1

private partial def closeExprLevelMVarsAux (expr : Expr) (cache : ExprMap Expr) :
    MetaM (Expr × ExprMap Expr) := do
  if let some result := cache[expr]? then return (result, cache)
  let (result, cache) ← match expr with
    | .const name levels => pure (.const name (← levels.mapM closeLevelMVars), cache)
    | .sort level => pure (.sort (← closeLevelMVars level), cache)
    | .app fn arg =>
      let (fn, cache) ← closeExprLevelMVarsAux fn cache
      let (arg, cache) ← closeExprLevelMVarsAux arg cache
      pure (.app fn arg, cache)
    | .lam name type body info =>
      let (type, cache) ← closeExprLevelMVarsAux type cache
      let (body, cache) ← closeExprLevelMVarsAux body cache
      pure (.lam name type body info, cache)
    | .forallE name type body info =>
      let (type, cache) ← closeExprLevelMVarsAux type cache
      let (body, cache) ← closeExprLevelMVarsAux body cache
      pure (.forallE name type body info, cache)
    | .letE name type value body nondep =>
      let (type, cache) ← closeExprLevelMVarsAux type cache
      let (value, cache) ← closeExprLevelMVarsAux value cache
      let (body, cache) ← closeExprLevelMVarsAux body cache
      pure (.letE name type value body nondep, cache)
    | .mdata data body =>
      let (body, cache) ← closeExprLevelMVarsAux body cache
      pure (.mdata data body, cache)
    | .proj name index body =>
      let (body, cache) ← closeExprLevelMVarsAux body cache
      pure (.proj name index body, cache)
    | expr => pure (expr, cache)
  return (result, cache.insert expr result)

/-- Instantiate constrained universe metavariables and close genuinely unconstrained ones at `0`. -/
def closeExprLevelMVars (expr : Expr) : MetaM Expr := do
  for levelMVarId in (collectLevelMVars {} expr).result do
    match ← instantiateLevelMVars (.mvar levelMVarId) with
    | .mvar unresolved => assignLevelMVar unresolved .zero
    | _ => pure ()
  return (← closeExprLevelMVarsAux expr {}).1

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
