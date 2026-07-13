import NumLeanAD.Tactic.FwdDeriv.Structural
import NumLeanAD.Tactic.FwdDeriv.Rules
import NumLeanAD.Tactic.FwdDeriv.Database
import Mathlib.Tactic.FunProp.Decl

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

private def modifyStats (f : Statistics → Statistics) : FwdDerivM Unit :=
  modify fun s => { s with statistics := f s.statistics }

private def isFwdDerivType (type : Expr) : MetaM Bool := do
  let type ← whnf type
  pure (type.getAppFn.constName? == some ``NumLean.HasFwdDeriv && type.getAppArgs.size == 19)

private def localProof? (target : Expr) (transparency : TransparencyMode) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  for decl in lctx do
    unless decl.isImplementationDetail do
      let saved ← getMCtx
      let isMatch ← if transparency == .reducible then
        withTransparency .instances <| isDefEq decl.type target
      else withTransparency transparency <| isDefEq decl.type target
      if isMatch then return some decl.toExpr
      setMCtx saved
  pure none

private structure PreparedTheorem where
  application : Expr
  arguments : Array Expr
  binderInfo : Array BinderInfo
  conclusion : Expr

private def prepareTheorem (info : TheoremInfo) (target : Expr)
    (transparency : TransparencyMode) : MetaM PreparedTheorem := do
  let theoremConst ← mkConstWithFreshMVarLevels info.name
  let theoremType ← inferType theoremConst
  let (arguments, binderInfo, conclusion) ← forallMetaTelescope theoremType
  let application := mkAppN theoremConst arguments
  unless arguments.size == info.numBinders do
    throwError "registered binder count for {info.name} is stale"
  unless ← withTransparency transparency <| isDefEq conclusion target do
    throwError "the conclusion of {info.name} does not match the requested derivative"
  pure { application, arguments, binderInfo, conclusion }

private def commitValidatedChild (decl : Decl) (result : Result) (mode : ProofMode) : MetaM Unit := do
  if result.ydy.hasExprMVar || result.proof.any (·.hasExprMVar) then
    throwError "validated recursive result contains unresolved expression metavariables"
  withAssignableSyntheticOpaque do
    unless ← isDefEq decl.output result.ydy do
      throwError "validated recursive result has an incompatible output"
  match mode with
  | .full =>
    let some proof := result.proof
      | throwError "validated recursive result did not retain its proof"
    decl.mvarId.assign proof
  | .synthetic =>
    decl.mvarId.assign (← mkSorry (mkApp decl.goal.abstractedTarget result.ydy) true)

private def assignArgument (arg value : Expr) : MetaM Unit := do
  let .mvar mvarId := arg | return
  unless ← mvarId.isAssigned do mvarId.assign value

private def tryRecursive (arg : Expr) (recurse : Recurse) : FwdDerivM Bool := do
  let .mvar mvarId := arg | return false
  if ← mvarId.isAssigned then return false
  let type ← whnf (← instantiateMVars (← mvarId.getType))
  unless ← isFwdDerivType type do return false
  if let some proof ← localProof? type (← read).config.transparency then
    mvarId.assign proof
    return true
  try
    let decl ← recognize mvarId
    let result ← recurse decl.goal
    commitValidatedChild decl result (← read).config.proof
    return true
  catch _ =>
    modifyStats fun s => { s with recursivePremiseFailures := s.recursivePremiseFailures + 1 }
    throwError "recursive forward-derivative premise failed"

private def tryForallRecursive (arg : Expr) (recurse : Recurse) : FwdDerivM Bool := do
  let .mvar mvarId := arg | return false
  if ← mvarId.isAssigned then return false
  let type ← whnf (← instantiateMVars (← mvarId.getType))
  unless type.isForall do return false
  let proof? ← forallTelescope type fun locals body => do
    unless ← isFwdDerivType body do return none
    try
      let childMVar ← mkFreshExprSyntheticOpaqueMVar body
      let decl ← recognize childMVar.mvarId!
      let result ← recurse decl.goal
      commitValidatedChild decl result (← read).config.proof
      let some bodyProof ← getExprMVarAssignment? childMVar.mvarId!
        | throwError "recursive forall premise was not committed"
      pure (some (← mkLambdaFVars locals (← instantiateMVars bodyProof)))
    catch _ =>
      modifyStats fun s =>
        { s with recursivePremiseFailures := s.recursivePremiseFailures + 1 }
      throwError "recursive forall-bound forward-derivative premise failed"
  let some proof := proof? | return false
  mvarId.assign proof
  return true

private def tryInstance (arg : Expr) (bi : BinderInfo) : FwdDerivM Bool := do
  let .mvar mvarId := arg | return false
  if ← mvarId.isAssigned then return false
  if !bi.isInstImplicit then return false
  let type ← instantiateMVars (← mvarId.getType)
  try
    assignArgument arg (← synthInstance type)
    return true
  catch _ =>
    modifyStats fun s => { s with typeClassFailures := s.typeClassFailures + 1 }
    throwError "type-class argument synthesis failed"

private def tryAutoParam (arg : Expr) : FwdDerivM Bool := do
  let .mvar mvarId := arg | return false
  if ← mvarId.isAssigned then return false
  let type ← instantiateMVars (← mvarId.getType)
  let some (.const tacticDecl ..) := type.getAutoParamTactic? | return false
  let tacticSyntax ← match Lean.Elab.evalSyntaxConstant (← getEnv) (← getOptions) tacticDecl with
    | .error err => throwError err
    | .ok tacticSyntax => pure tacticSyntax
  let proposition := type.appFn!.appArg!
  unless ← isProp proposition do
    throwError "autoParam argument is not a proposition"
  let discharge := Mathlib.Meta.FunProp.tacticToDischarge ⟨tacticSyntax⟩
  let some proof ← discharge proposition
    | throwError "autoParam tactic did not prove its argument"
  mvarId.assignIfDefEq proof
  return true

private def tryProposition (arg : Expr) : FwdDerivM Bool := do
  let .mvar mvarId := arg | return false
  if ← mvarId.isAssigned then return false
  let type ← instantiateMVars (← mvarId.getType)
  unless ← isProp type do return false
  if ← isFwdDerivType type then return false
  if type.getAutoParamTactic?.isSome then return false
  if let some proof ← localProof? type (← read).config.transparency then
    assignArgument arg proof
    return true
  if let some proof ← (← read).discharger type then
    assignArgument arg proof
    return true
  modifyStats fun s => { s with sideConditionFailures := s.sideConditionFailures + 1 }
  throwError "could not discharge theorem side condition"

private def dischargeArguments (prepared : PreparedTheorem) (recurse : Recurse) : FwdDerivM Unit := do
  let mut progress := true
  while progress do
    progress := false
    for arg in prepared.arguments do
      if ← tryRecursive arg recurse then progress := true
    for arg in prepared.arguments do
      if ← tryForallRecursive arg recurse then progress := true
    for h : i in [:prepared.arguments.size] do
      if ← tryInstance prepared.arguments[i] prepared.binderInfo[i]! then progress := true
    for arg in prepared.arguments do
      if ← tryAutoParam arg then progress := true
    for arg in prepared.arguments do
      if ← tryProposition arg then progress := true
  for arg in prepared.arguments do
    if let .mvar mvarId := arg then
      unless ← mvarId.isAssigned do
        throwError "theorem application left an unresolved required argument"

private inductive AttemptOutcome where
  | success (result : Result)
  | stableReject
  | transientReject

private def attemptTheorem (goal : Goal) (info : TheoremInfo)
    (recurse : Recurse) : FwdDerivM AttemptOutcome := do
  let savedMCtx ← getMCtx
  let savedSearch ← get
  if savedSearch.numSteps >= (← read).config.maxSteps then
    throwError "forward-derivative maximum steps exceeded"
  modify fun s => { s with numSteps := s.numSteps + 1, statistics := {
    s.statistics with candidatesAttempted := s.statistics.candidatesAttempted + 1 } }
  let candidate ← goal.mkFreshCandidate
  let prepared? ← try
    pure (some (← withPhaseTiming `theoremApplication <|
      prepareTheorem info candidate.target (← read).config.transparency))
  catch _ =>
    setMCtx savedMCtx
    modifyStats fun s => { s with conclusionUnificationFailures :=
      s.conclusionUnificationFailures + 1 }
    pure none
  let some prepared := prepared? | return .stableReject
  try
    dischargeArguments prepared recurse
    let result ← withPhaseTiming `theoremApplication do
      unless ← withTransparency (← read).config.transparency <|
          isDefEq (← instantiateMVars prepared.conclusion) (← whnf candidate.target) do
        throwError "the discharged theorem conclusion does not match the requested derivative"
      let ydy ← instantiateMVars candidate.ydy
      let proof ← instantiateMVars prepared.application
      if ydy.hasExprMVar || ((← read).config.proof == .full && proof.hasExprMVar) then
        throwError "theorem application produced unresolved metavariables"
      let retainedProof := if (← read).config.proof == .full then some proof else none
      pure { ydy, proof := retainedProof }
    modifyStats fun s =>
      let count := (s.successfulRules.get? info.name).getD 0
      { s with successfulRules := s.successfulRules.insert info.name (count + 1) }
    return .success result
  catch _ =>
    setMCtx savedMCtx
    -- Work inside the failed `try` is rolled back by StateT. Only the candidate step/attempt made
    -- before it is retained here; recursive child counters from the failed attempt are not retained.
    let current ← get
    let statistics := { current.statistics with sideConditionFailures :=
      current.statistics.sideConditionFailures + 1 }
    set { savedSearch with numSteps := current.numSteps, statistics }
    pure .transientReject

private def tryLocalAssumption (goal : Goal) : FwdDerivM (Option Result) := do
  let saved ← getMCtx
  let candidate ← goal.mkFreshCandidate
  if let some proof ← localProof? candidate.target (← read).config.transparency then
    let ydy ← instantiateMVars candidate.ydy
    let proof ← instantiateMVars proof
    if !ydy.hasExprMVar && !proof.hasExprMVar then
      let retainedProof := if (← read).config.proof == .full then some proof else none
      return some { ydy, proof := retainedProof }
  setMCtx saved
  pure none

/-- Non-throwing stable-failure API. Transient exceptions still propagate. -/
partial def synthesizeAttempt (goal : Goal) : FwdDerivM SearchOutcome := do
  let recurse : Recurse := fun child => do
    match ← synthesizeAttempt child with
    | .success result => pure result
    | .failure => throwError "no forward-derivative rule completed for the symbolic output"
  let ctx ← read
  let state ← get
  if state.depth >= ctx.config.maxDepth then throwError "forward-derivative maximum depth exceeded"
  if state.numSteps >= ctx.config.maxSteps then throwError "forward-derivative maximum steps exceeded"
  let key ← instantiateMVars goal.abstractedTarget
  let cacheable := !key.hasExprMVar
  if cacheable && ctx.config.proof == .synthetic then
    if let some ydy := state.syntheticSuccessCache[key]? then
      if !ydy.hasExprMVar then
        modifyStats fun s => { s with successCacheHits := s.successCacheHits + 1 }
        return .success { ydy, proof := none }
  if cacheable && ctx.config.proof == .full then
    if let some result := state.successCache[key]? then
      let valid ← try
        let some proof := result.proof | pure false
        pure (!result.ydy.hasExprMVar && !proof.hasExprMVar &&
          (← isDefEq (← inferType proof) (mkApp goal.abstractedTarget result.ydy)))
      catch _ => pure false
      if valid then
        modifyStats fun s => { s with successCacheHits := s.successCacheHits + 1 }
        return .success result
    if state.failureCache.contains key then
      modifyStats fun s => { s with failureCacheHits := s.failureCacheHits + 1 }
      return .failure
    if state.inProgress.contains key then
      throwError "cyclic forward-derivative synthesis"
  let depth := state.depth + 1
  modify fun s => { s with
    numSteps := s.numSteps + 1
    depth
    inProgress := if cacheable then s.inProgress.insert key else s.inProgress
    statistics := {
    s.statistics with
      goalsEntered := s.statistics.goalsEntered + 1
      maxRecursionDepth := max s.statistics.maxRecursionDepth depth } }
  try
    let outcome ←
      if let some result ← dispatchStructural goal recurse then pure result
      else if let some result ← dispatchBinderStructural goal recurse then pure result
      else if let some result ← tryLocalAssumption goal then pure result
      else do
        let candidates ← withPhaseTiming `theoremDatabase (lookupM goal)
        let mut found : Option Result := none
        let mut transientFailure := false
        for info in candidates do
          if found.isNone then
            match ← attemptTheorem goal info recurse with
            | .success result => found := some result
            | .stableReject => pure ()
            | .transientReject => transientFailure := true
        match found with
        | some result => pure result
        | none =>
          modify fun s => { s with
            depth := depth - 1
            inProgress := if cacheable then s.inProgress.erase key else s.inProgress
            failureCache := if cacheable && !transientFailure then s.failureCache.insert key
              else s.failureCache }
          return .failure
    let ydy ← instantiateMVars outcome.ydy
    let proof ← outcome.proof.mapM instantiateMVars
    if ydy.hasExprMVar || proof.any (·.hasExprMVar) then
      throwError "forward-derivative synthesis produced unresolved metavariables"
    let outcome := { ydy, proof }
    modify fun s => { s with
      depth := depth - 1
      inProgress := if cacheable then s.inProgress.erase key else s.inProgress
      successCache := if ctx.config.proof == .full && cacheable && !outcome.ydy.hasExprMVar &&
          outcome.proof.all (fun proof => !proof.hasExprMVar) then
        s.successCache.insert key outcome else s.successCache
      syntheticSuccessCache := if ctx.config.proof == .synthetic && cacheable &&
          !outcome.ydy.hasExprMVar then s.syntheticSuccessCache.insert key outcome.ydy
        else s.syntheticSuccessCache }
    pure (.success outcome)
  catch ex =>
    modify fun s => { s with
      depth := depth - 1
      inProgress := if cacheable then s.inProgress.erase key else s.inProgress }
    throw ex

/-- Full-proof recursive Step 9 search API. The caller's output remains untouched until `Decl.commit`. -/
partial def synthesize (goal : Goal) : FwdDerivM Result := do
  match ← synthesizeAttempt goal with
  | .success result => pure result
  | .failure => throwError "no forward-derivative rule completed for the symbolic output"

/-- Recognize, search, and transactionally commit a full proof to a metavariable goal. -/
def synthesizeMVar (mvarId : MVarId) (context : Context := {}) : MetaM (Result × State) := do
  let decl ← recognize mvarId
  let (result, state) ← ((synthesize decl.goal).run context).run {}
  let ydy ← closeExprLevelMVars (← instantiateMVars result.ydy)
  let proof ← result.proof.mapM fun proof => do
    closeExprLevelMVars (← instantiateMVars proof)
  let result := { ydy, proof }
  decl.commit result context.config.proof
  pure (result, state)

end NumLean.Tactic.FwdDeriv
