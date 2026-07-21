import NumLeanAD.Tactic.FwdDeriv2.Core

namespace NumLean.Tactic.FwdDeriv2

open Lean Meta Elab Tactic Parser.Tactic

declare_config_elab elabConfig Config

private def profileMessage (statistics : Statistics) : MessageData :=
  let value (phase : Name) := (statistics.phaseNs.get? phase).getD 0
  let calls (phase : Name) := (statistics.phaseCalls.get? phase).getD 0
  let rules := statistics.phaseCalls.toList.filter fun (name, _) =>
    name.toString.startsWith "ruleMatch."
  m!"fwd_deriv2 profile: totalNs={value `total}, databaseBuildNs={value `databaseBuild}, keyConstructionNs={value `keyConstruction}/{calls `keyConstruction}, discriminationTreeNs={value `discriminationTree}/{calls `discriminationTree}, candidateLookupNs={value `candidateLookup}/{calls `candidateLookup}, structuralDispatchInclusiveNs={value `structuralDispatch}/{calls `structuralDispatch}, projectionValidationNs={value `projectionValidation}/{calls `projectionValidation}, localLookupNs={value `localLookup}/{calls `localLookup}, theoremPreparationNs={value `theoremPreparation}/{calls `theoremPreparation}, theoremConstructionNs={value `theoremConstruction}/{calls `theoremConstruction}, theoremFullMatchNs={value `theoremFullMatch}/{calls `theoremFullMatch}, premiseDischargeInclusiveNs={value `premiseDischarge}/{calls `premiseDischarge}, theoremValidationNs={value `theoremValidation}/{calls `theoremValidation}, outputNormalizationNs={value `outputNormalization}/{calls `outputNormalization}, normalizationInitialCoreNs={value `normalizationInitialCore}, normalizationDsimpNs={value `normalizationDsimp}, normalizationSecondCoreNs={value `normalizationSecondCore}, normalizationLiftLetsNs={value `normalizationLiftLets}, normalizationDedupNs={value `normalizationFirstDedup}, normalizationFinalCoreNs={value `normalizationFinalCore}, normalizationSimpNs={value `normalizationSimp}, normalizationPostSimpCoreNs={value `normalizationPostSimpCore}, normalizationSecondDedupNs={value `normalizationSecondDedup}, commitNs={value `commit}, goals={statistics.goalsEntered}, candidates={statistics.candidatesAttempted}, cacheHits={statistics.cacheHits}, normalizationCacheHits={statistics.normalizationCacheHits}, steps={statistics.stepsUsed}, maxDepth={statistics.maxDepth}, rules={rules}"

/-- Synthesize and commit a checked forward- or reverse-derivative proof. -/
syntax (name := fwdDeriv2) "fwd_deriv2" optConfig : tactic

elab_rules : tactic
  | `(tactic| fwd_deriv2 $cfg:optConfig) => do
      let config ← elabConfig cfg
      let goals ← getUnsolvedGoals
      unless goals.length == 1 do
        throwError "fwd_deriv2 expects exactly one goal, but found {goals.length}"
      let (_, statistics) ← goals[0]!.withContext <| synthesizeMVar goals[0]! config
      if config.profile then logInfo (profileMessage statistics)
      replaceMainGoal []

private def explicitArguments (expr : Expr) : MetaM (Option (Name × Array Expr)) := do
  let .const name levels := expr.getAppFn.consumeMData | return none
  let info ← getConstInfo name
  let mut type := info.type.instantiateLevelParams info.levelParams levels
  let mut explicit := #[]
  for argument in expr.getAppArgs do
    let .forallE _ _ body binderInfo ← whnf type | return none
    if binderInfo.isExplicit then explicit := explicit.push argument
    type := body.instantiate1 argument
  pure <| some (name, explicit)

private partial def surfaceAlphaEq (left right : Expr) : MetaM Bool := do
  let left := left.consumeMData
  let right := right.consumeMData
  match left, right with
  | .bvar i, .bvar j => pure (i == j)
  | .fvar i, .fvar j => pure (i == j)
  | .mvar i, .mvar j => pure (i == j)
  | .sort u, .sort v => pure (u == v)
  | .const leftName leftLevels, .const rightName rightLevels =>
    pure (leftName == rightName && leftLevels == rightLevels)
  | .lit left, .lit right => pure (left == right)
  | .letE _ leftType leftValue leftBody _, .letE _ rightType rightValue rightBody _ => do
    let typesEqual ← surfaceAlphaEq leftType rightType
    let valuesEqual ← surfaceAlphaEq leftValue rightValue
    let bodiesEqual ← surfaceAlphaEq leftBody rightBody
    pure (typesEqual && valuesEqual && bodiesEqual)
  | .lam _ leftType leftBody leftInfo, .lam _ rightType rightBody rightInfo
  | .forallE _ leftType leftBody leftInfo, .forallE _ rightType rightBody rightInfo => do
    let typesEqual ← surfaceAlphaEq leftType rightType
    let bodiesEqual ← surfaceAlphaEq leftBody rightBody
    pure (leftInfo == rightInfo && typesEqual && bodiesEqual)
  | .proj leftType leftIndex leftValue, .proj rightType rightIndex rightValue => do
    let valuesEqual ← surfaceAlphaEq leftValue rightValue
    pure (leftType == rightType && leftIndex == rightIndex && valuesEqual)
  | .app .., .app .. =>
    match ← explicitArguments left, ← explicitArguments right with
    | some (leftName, leftArgs), some (rightName, rightArgs) =>
      if leftName != rightName || leftArgs.size != rightArgs.size then return false
      for i in [:leftArgs.size] do
        unless ← surfaceAlphaEq leftArgs[i]! rightArgs[i]! do return false
      pure true
    | _, _ => do
      let functionsEqual ← surfaceAlphaEq left.appFn! right.appFn!
      let argumentsEqual ← surfaceAlphaEq left.appArg! right.appArg!
      pure (functionsEqual && argumentsEqual)
  | _, _ => pure false

/-- Close an equality only when both sides have alpha-equivalent surface syntax. Inferred implicit
and instance arguments, metadata, binder names, and the `let`/`have` flag are ignored. -/
elab "syntactic_rfl" : tactic => do
  let goals ← getUnsolvedGoals
  unless goals.length == 1 do
    throwError "syntactic_rfl expects exactly one goal, but found {goals.length}"
  let goal := goals[0]!
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := target.eq?
      | throwError "syntactic_rfl expected an equality goal"
    unless ← surfaceAlphaEq lhs rhs do
      throwError "syntactic_rfl failed; expressions are not surface alpha-equivalent\nleft:{indentExpr lhs}\nright:{indentExpr rhs}"
    goal.assign (← mkEqRefl lhs)
  replaceMainGoal []

end NumLean.Tactic.FwdDeriv2
