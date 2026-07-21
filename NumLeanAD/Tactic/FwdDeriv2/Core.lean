import NumLeanAD.Tactic.FwdDeriv2.Database
import Mathlib.Tactic.FunProp.Decl

meta section

namespace NumLean.Tactic.FwdDeriv2

open Lean Meta

private def isFatal (ex : Exception) : Bool :=
  ex.isInterrupt || ex.isMaxRecDepth || ex.isMaxHeartbeat || ex.isRuntime ||
    (match ex with | .internal .. => true | _ => false)

private def localProof? (target : Expr) (transparency : TransparencyMode) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let couldMatch (target type : Expr) : Bool :=
    match target.getAppFn.constName?, type.getAppFn.constName? with
    | some targetHead, some typeHead => targetHead == typeHead
    | _, _ => true
  let exactLocal? (target : Expr) : MetaM (Option Expr) := do
    for decl in lctx do
      unless decl.isImplementationDetail || !couldMatch target decl.type do
        let saved ← saveState
        let matched ← withTransparency transparency <| isDefEq decl.type target
        if matched then return some decl.toExpr
        restoreState saved
    pure none
  if let some proof ← exactLocal? target then return some proof
  for decl in lctx do
    unless decl.isImplementationDetail || !decl.type.isForall do
      let saved ← saveState
      let (arguments, binderInfo, conclusion) ← forallMetaTelescope decl.type
      if !arguments.isEmpty && (← withTransparency transparency <| isDefEq conclusion target) then
        let mut complete := true
        for i in [:arguments.size] do
          let .mvar id := arguments[i]! | continue
          unless ← id.isAssigned do
            let type ← instantiateMVars (← id.getType)
            if binderInfo[i]!.isInstImplicit then
              try id.assign (← synthInstance type)
              catch ex =>
                if isFatal ex then throw ex
                complete := false
            else if ← isProp type then
              match ← exactLocal? type with
              | some proof => id.assign proof
              | none => complete := false
            else
              complete := false
        if complete && (← arguments.allM fun
            | .mvar id => id.isAssigned
            | _ => pure true) then
          return some (mkAppN decl.toExpr arguments)
      restoreState saved
  pure none

private structure PreparedTheorem where
  application : Expr
  arguments : Array Expr
  binderInfo : Array BinderInfo
  conclusion : Expr

private def prepareTheorem (name : Name) (target : Expr)
    (fixed : Name → Option Expr := fun _ => none) : DerivM PreparedTheorem := do
  let (application, arguments, binderInfo, type) ← withPhaseTiming `theoremConstruction do
    let mut application ← mkConstWithFreshMVarLevels name
    let mut type ← inferType application
    let mut arguments := #[]
    let mut binderInfo := #[]
    while type.isForall do
      let .forallE binderName binderType body info := type | unreachable!
      let argument ← match fixed binderName with
        | some value => pure value
        | none => mkFreshExprMVar (some binderType) .natural binderName
      arguments := arguments.push argument
      binderInfo := binderInfo.push info
      application := mkApp application argument
      type := body.instantiate1 argument
    pure (application, arguments, binderInfo, type)
  let relationMatches ← withPhaseTiming `theoremFullMatch <| withPhaseTiming (`ruleMatch ++ name) <|
    withTransparency (← read).config.transparency <| isDefEq type target
  unless relationMatches do
    throwError "fwd_deriv2: theorem {name} does not match"
  pure {
    application
    arguments
    binderInfo
    conclusion := type }

private def solveInstance (arg : Expr) (binderInfo : BinderInfo) : DerivM Bool := do
  let .mvar id := arg | return false
  if (← id.isAssigned) || !binderInfo.isInstImplicit then return false
  id.assign (← synthInstance (← instantiateMVars (← id.getType)))
  pure true

private def solveAutoParam (arg : Expr) : DerivM Bool := do
  let .mvar id := arg | return false
  if ← id.isAssigned then return false
  let type ← instantiateMVars (← id.getType)
  let some (.const tacticDecl ..) := type.getAutoParamTactic? | return false
  let tacticSyntax ← match Lean.Elab.evalSyntaxConstant (← getEnv) (← getOptions) tacticDecl with
    | .error error => throwError error
    | .ok tacticSyntax => pure tacticSyntax
  let proposition := type.appFn!.appArg!
  let discharge := Mathlib.Meta.FunProp.tacticToDischarge ⟨tacticSyntax⟩
  let some proof ← discharge proposition
    | throwError "fwd_deriv2: autoParam tactic failed"
  id.assignIfDefEq proof
  pure true

private def solveProposition (arg : Expr) : DerivM Bool := do
  let .mvar id := arg | return false
  if ← id.isAssigned then return false
  let type ← instantiateMVars (← id.getType)
  unless ← isProp type do return false
  if type.getAutoParamTactic?.isSome then return false
  if (← ParsedRelation.ofExpr? type).isSome then return false
  if let some proof ← localProof? type (← read).config.transparency then
    id.assign proof
    return true
  if let some proof ← (← read).discharger type then
    id.assign proof
    return true
  throwError "fwd_deriv2: theorem side condition could not be discharged"

private def variableOccurs (vars : Array Expr) (e : Expr) : Bool :=
  vars.any fun var => e.containsFVar var.fvarId!

private def projectionSource? (name : Name) (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .proj ``Prod 0 source => if name == ``Prod.fst then some source else none
  | .proj ``Prod 1 source => if name == ``Prod.snd then some source else none
  | e => if e.getAppFn.constName? == some name then e.getAppArgs.back? else none

private partial def projectionPath? (root expr : Expr) (reversed : Array Nat := #[]) :
    Option (Array Nat) :=
  if expr == root then some reversed.reverse
  else if let some source := projectionSource? ``Prod.fst expr then
    projectionPath? root source (reversed.push 0)
  else if let some source := projectionSource? ``Prod.snd expr then
    projectionPath? root source (reversed.push 1)
  else none

private structure ProjectionRules where
  fst : Name
  snd : Name
  comp : Name
  inputBinder : Name
  intermediatePoint : Expr → MetaM Expr := pure

private def projectionRules? (relation : Name) : Option ProjectionRules :=
  if relation == ``NumLean.HasFwdDeriv then some {
    fst := ``NumLean.hasFwdDeriv_fst
    snd := ``NumLean.hasFwdDeriv_snd
    comp := ``NumLean.hasFwdDeriv_comp
    inputBinder := `xydxy }
  else none

private def applyFixedTheorem (name : Name) (fixed : Name → Option Expr) :
    DerivM (Expr × Expr) := do
  let mut application ← mkConstWithFreshMVarLevels name
  let mut type ← inferType application
  let mut instanceArgs := #[]
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let argument ← match fixed binderName with
      | some value =>
        unless ← isDefEq (← inferType value) binderType do
          throwError "fwd_deriv2: fixed projection argument {binderName} has an incompatible type"
        pure value
      | none =>
        let argument ← mkFreshExprMVar (some binderType) .natural binderName
        if binderInfo.isInstImplicit then instanceArgs := instanceArgs.push argument
        pure argument
    application := mkApp application argument
    type := body.instantiate1 argument
  for argument in instanceArgs do
    if let .mvar id := argument then
      unless ← id.isAssigned do
        id.assign (← synthInstance (← instantiateMVars (← id.getType)))
  let finalApplication ← instantiateMVars application
  let finalType ← instantiateMVars type
  if finalApplication.hasExprMVar || finalApplication.hasLevelMVar ||
      finalType.hasExprMVar || finalType.hasLevelMVar then
    throwError "fwd_deriv2: direct projection proof contains unresolved metavariables"
  pure (finalApplication, finalType)

private def transportNormalizedProof (proof : Expr) (equality? : Option Expr) : MetaM Expr := do
  let some equality := equality? | return proof
  let proofType ← whnf (← inferType proof)
  let arguments := proofType.getAppArgs
  let some oldOutput := arguments.back? | throwError "fwd_deriv2: proof type has no output argument"
  let relation := mkAppN proofType.getAppFn (arguments.pop)
  let outputType ← inferType oldOutput
  withLocalDeclD `output outputType fun output => do
    let motive ← mkLambdaFVars #[output] (mkApp relation output)
    let targetEquality ← mkCongrArg motive equality
    withTransparency .all <| mkEqMP targetEquality proof

/-- Put the generated output in normalized let form and transport its proof across simp equalities. -/
private def normalizeResult (result : DerivResult) : DerivM DerivResult := do
  let context ← read
  let useDefEqCse := (← get).depth == 1
  let rawOutput ← instantiateMVars result.output
  if !useDefEqCse then if let some normalized := (← context.normalizationResultCache.get).get? rawOutput then
    modifyStatistics fun statistics => {
      statistics with normalizationCacheHits := statistics.normalizationCacheHits + 1 }
    return {
      output := normalized.expr
      proof := ← transportNormalizedProof result.proof normalized.proof? }
  let (normalized, normalization) ← normalizeOutputWithStatistics context.normalizationCoreCache
    context.normalizationArgumentCache context.normalizationCseKeyCache rawOutput context.config.profile
    useDefEqCse
  if (← read).config.profile then
    recordPhaseMeasurement `normalizationInitialCore normalization.initialCoreNs
    recordPhaseMeasurement `normalizationDsimp normalization.dsimpNs
    recordPhaseMeasurement `normalizationSecondCore normalization.secondCoreNs
    recordPhaseMeasurement `normalizationLiftLets normalization.liftLetsNs
    recordPhaseMeasurement `normalizationFirstDedup normalization.firstDedupNs
    recordPhaseMeasurement `normalizationFinalCore normalization.finalCoreNs
    recordPhaseMeasurement `normalizationSimp normalization.simpNs
    recordPhaseMeasurement `normalizationPostSimpCore normalization.postSimpCoreNs
    recordPhaseMeasurement `normalizationSecondDedup normalization.secondDedupNs
  context.normalizationResultCache.modify (·.insert rawOutput normalized)
  pure {
    output := normalized.expr
    proof := ← transportNormalizedProof result.proof normalized.proof? }

private def synthesizeProjectionPath (input : DerivInput) (path : Array Nat) :
    DerivM DerivResult := do
  if input.derivName == `NumLean.HasRevDeriv then
    let some domainTangent := input.parameters[1]?
      | throwError "fwd_deriv2: reverse derivative relation has no domain tangent parameter"
    let (initialProof, statement) ← applyFixedTheorem `NumLean.hasRevDeriv_id fun
      | `𝕜 => some input.field
      | `TX => some domainTangent
      | `x => some input.xdx
      | _ => none
    let mut proof := initialProof
    let mut output := statement.getAppArgs.back!
    for index in path do
      let rule := if index == 0 then
        `NumLean.hasRevDeriv_comp_fst else `NumLean.hasRevDeriv_comp_snd
      let (nextProof, nextStatement) ← applyFixedTheorem rule fun
        | `𝕜 => some input.field
        | `hg => some proof
        | _ => none
      proof := nextProof
      output := nextStatement.getAppArgs.back!
    unless ← withPhaseTiming `projectionValidation <|
        withTransparency (← read).config.transparency <|
          isDefEq (← inferType proof) (← input.statement output) do
      throwError "fwd_deriv2: direct reverse projection proof has an incompatible type"
    return ← withPhaseTiming `outputNormalization (normalizeResult { output, proof })
  let some rules := projectionRules? input.derivName
    | throwError "fwd_deriv2: no direct projection rules for {input.derivName}"
  let some first := path[0]? | throwError "fwd_deriv2: empty projection path"
  let projectionRule (index : Nat) :=
    if index == 0 then rules.fst else rules.snd
  let (initialProof, statement) ← applyFixedTheorem (projectionRule first) fun
    | `𝕜 => some input.field
    | name => if name == rules.inputBinder then some input.xdx else none
  let mut proof := initialProof
  let mut output := statement.getAppArgs.back!
  for index in path.extract 1 path.size do
    let point ← rules.intermediatePoint output
    let (outerProof, outerStatement) ← applyFixedTheorem (projectionRule index) fun
      | `𝕜 => some input.field
      | name => if name == rules.inputBinder then some point else none
    let (composedProof, _) ← applyFixedTheorem rules.comp fun
      | `𝕜 => some input.field
      | `hg => some proof
      | `hf => some outerProof
      | _ => none
    proof := composedProof
    output := outerStatement.getAppArgs.back!
  unless ← withPhaseTiming `projectionValidation <|
      withTransparency (← read).config.transparency <|
        isDefEq (← inferType proof) (← input.statement output) do
    throwError "fwd_deriv2: direct projection proof has an incompatible type"
  withPhaseTiming `outputNormalization (normalizeResult { output, proof })

mutual

  private partial def synthesizeInput (input : DerivInput) : DerivM DerivResult := do
    let cacheKey ← input.cacheKey
    if let some result := (← get).results.get? cacheKey then
      modifyStatistics fun statistics => { statistics with cacheHits := statistics.cacheHits + 1 }
      return result
    let context ← read
    let state ← get
    if state.depth >= context.config.maxDepth then
      throwError "fwd_deriv2: maximum recursion depth exceeded"
    if state.steps >= context.config.maxSteps then
      throwError "fwd_deriv2: maximum search steps exceeded"
    modify fun state => { state with depth := state.depth + 1, steps := state.steps + 1 }
    modifyStatistics fun statistics => { statistics with
      goalsEntered := statistics.goalsEntered + 1
      maxDepth := statistics.maxDepth.max (state.depth + 1) }
    try
      let result ← input.funData.withDerivContext do
        if let some result ← withPhaseTiming `structuralDispatch (tryStructural input) then
          return result
        if let some result ← withPhaseTiming `localLookup (tryLocal input) then return result
        let candidates ← withPhaseTiming `candidateLookup (getCandidates input)
        for info in candidates do
          if let some result ← attemptTheorem input info.name then return result
        throwError "fwd_deriv2: no derivative rule matched expression{indentExpr input.funData.e}\ncandidates: {candidates.map (·.name)}"
      let cacheKey ← input.cacheKey
      modify fun state => {
        state with
        depth := state.depth - 1
        results := state.results.insert cacheKey result }
      pure result
    catch ex =>
      modify fun state => { state with depth := state.depth - 1 }
      throw ex

  private partial def solveRecursive (arg : Expr) : DerivM Bool := do
    let .mvar id := arg | return false
    if ← id.isAssigned then return false
    let type ← whnf (← instantiateMVars (← id.getType))
    let some parsed ← ParsedRelation.ofExpr? type | return false
    if let some proof ← localProof? type (← read).config.transparency then
      id.assign proof
      return true
    let result ← synthesizeInput parsed.input
    unless ← withAssignableSyntheticOpaque <| withTransparency (← read).config.transparency <|
        isDefEq parsed.output result.output do
      throwError "fwd_deriv2: recursive output has an incompatible type"
    id.assign result.proof
    pure true

  private partial def solveForallRecursive (arg : Expr) : DerivM Bool := do
    let .mvar id := arg | return false
    if ← id.isAssigned then return false
    let type ← whnf (← instantiateMVars (← id.getType))
    unless type.isForall do return false
    let proof? ← forallTelescope type fun locals body => do
      let some parsed ← ParsedRelation.ofExpr? body | return none
      let result ← synthesizeInput parsed.input
      unless ← withAssignableSyntheticOpaque <| withTransparency (← read).config.transparency <|
          isDefEq parsed.output result.output do
        throwError "fwd_deriv2: forall-recursive output has an incompatible type"
      pure <| some (← mkLambdaFVars locals result.proof)
    let some proof := proof? | return false
    id.assign proof
    pure true

  private partial def dischargeArguments (prepared : PreparedTheorem) : DerivM Unit := do
    let mut progress := true
    while progress do
      progress := false
      for arg in prepared.arguments do
        if ← solveRecursive arg then progress := true
      for arg in prepared.arguments do
        if ← solveForallRecursive arg then progress := true
      for i in [:prepared.arguments.size] do
        if ← solveInstance prepared.arguments[i]! prepared.binderInfo[i]! then progress := true
      for arg in prepared.arguments do
        if ← solveAutoParam arg then progress := true
      for arg in prepared.arguments do
        if ← solveProposition arg then progress := true
    for arg in prepared.arguments do
      if let .mvar id := arg then
        unless ← id.isAssigned do
          throwError "fwd_deriv2: theorem application left an unresolved argument"

  private partial def attemptTheorem (input : DerivInput) (name : Name)
      (fixed : Name → Option Expr := fun _ => none) :
      DerivM (Option DerivResult) := do
    let savedMeta ← Meta.saveState
    let savedSearch ← get
    if (← get).steps >= (← read).config.maxSteps then
      throwError "fwd_deriv2: maximum search steps exceeded"
    modify fun state => { state with steps := state.steps + 1 }
    modifyStatistics fun statistics => { statistics with
      candidatesAttempted := statistics.candidatesAttempted + 1 }
    let candidate ← input.freshCandidate
    let prepared? ← try
      some <$> withPhaseTiming `theoremPreparation
        (prepareTheorem name candidate.target fixed)
    catch ex =>
      let current ← get
      savedMeta.restore
      set {
        savedSearch with
        steps := current.steps
        statistics := current.statistics
        relationTrees := current.relationTrees }
      if isFatal ex then throw ex else pure none
    let some prepared := prepared? | return none
    try
      withPhaseTiming `premiseDischarge (dischargeArguments prepared)
      let result ← withPhaseTiming `theoremValidation do
        let output ← instantiateMVars candidate.output
        let proof ← instantiateMVars prepared.application
        if output.hasExprMVar || proof.hasExprMVar || output.hasLevelMVar || proof.hasLevelMVar then
          throwError "fwd_deriv2: theorem {name} application produced unresolved metavariables"
        pure { output, proof }
      if result.output == input.xdx then
        pure (some result)
      else
        some <$> withPhaseTiming `outputNormalization (normalizeResult result)
    catch ex =>
      let current ← get
      savedMeta.restore
      set {
        savedSearch with
        steps := current.steps
        statistics := current.statistics
        relationTrees := current.relationTrees }
      if isFatal ex then throw ex else pure none

  private partial def tryLocal (input : DerivInput) : DerivM (Option DerivResult) := do
    let saved ← Meta.saveState
    let candidate ← input.freshCandidate
    if let some proof ← localProof? candidate.target (← read).config.transparency then
      let output ← instantiateMVars candidate.output
      let proof ← instantiateMVars proof
      if !output.hasExprMVar && !proof.hasExprMVar then
        return some { output, proof }
    saved.restore
    pure none

  private partial def tryStructural (input : DerivInput) : DerivM (Option DerivResult) := do
    let data := input.funData
    let isReverse := input.derivName == `NumLean.HasRevDeriv
    let idRule := if isReverse then `NumLean.hasRevDeriv_id else ``NumLean.hasFwdDeriv_id
    let compRule := if isReverse then `NumLean.hasRevDeriv_comp else ``NumLean.hasFwdDeriv_comp
    let constRule := if isReverse then `NumLean.hasRevDeriv_const else ``NumLean.hasFwdDeriv_const
    if data.vars.size == 1 then
      if (projectionRules? input.derivName).isSome || isReverse then
        if let some path := projectionPath? data.vars[0]! data.e then
          unless path.isEmpty do return some (← synthesizeProjectionPath input path)
      if data.e.consumeMData == data.vars[0]!.consumeMData then
        if let some result ← attemptTheorem input idRule then return some result
      else
        let saved ← Meta.saveState
        if ← withTransparency (← read).config.transparency <| isDefEq data.e data.vars[0]! then
          if let some result ← attemptTheorem input idRule then return some result
        saved.restore
    for projection in #[``Prod.fst, ``Prod.snd] do
      if let some source := projectionSource? projection data.e then
        if !(data.vars.size == 1 && source == data.vars[0]!) then
          let g ← mkLambdaFVars data.vars source
          let sourceType ← inferType source
          let f ← withLocalDeclD `p sourceType fun p => do
            mkLambdaFVars #[p] (← mkAppM projection #[p])
          if let some result ← attemptTheorem input compRule fun
              | `𝕜 => some input.field
              | `g => some g
              | `f => some f
              | `xdx => some input.xdx
              | `x => some input.xdx
              | _ => none then
            return some result
    if !variableOccurs data.vars data.e then
      if let some result ← attemptTheorem input constRule
          (fun | `y => some data.e | _ => none) then return some result
    match data.e.consumeMData with
    | .letE name type value body _ =>
      let g ← mkLambdaFVars data.vars value
      withLocalDeclD name type fun letVar => do
        let body := body.instantiate1 letVar
        if isReverse then
          let inner ← mkLambdaFVars data.vars body
          let f ← mkLambdaFVars #[letVar] inner
          attemptTheorem input `NumLean.hasRevDeriv_let (fun
            | `𝕜 => some input.field
            | `g => some g
            | `f => some f
            | `x => some input.xdx
            | _ => none)
        else if !variableOccurs data.vars body then
          let f ← mkLambdaFVars #[letVar] body
          attemptTheorem input ``NumLean.hasFwdDeriv_comp fun
            | `𝕜 => some input.field
            | `g => some g
            | `f => some f
            | `xdx => some input.xdx
            | _ => none
        else
          let inner ← mkLambdaFVars data.vars body
          let f ← mkLambdaFVars #[letVar] inner
          attemptTheorem input ``NumLean.hasFwdDeriv_let (fun
            | `𝕜 => some input.field
            | `g => some g
            | `f => some f
            | `xdx => some input.xdx
            | _ => none)
    | .lam .. =>
      if isReverse then pure none
      else
        let f ← input.toFunction
        let x ← whnf (← mkAppM ``Prod.fst #[input.xdx])
        let e ← functionBody f x
        attemptTheorem input ``NumLean.hasFwdDeriv_pi fun
          | `𝕜 => some input.field
          | `f => some f
          | `x => some x
          | `e => some e
          | `xdx => some input.xdx
          | _ => none
    | _ => pure none

end

/-- Synthesize a complete proof and return optional profiling statistics. -/
def synthesizeWithStatistics (input : DerivInput) (config : Config := {})
    (discharger : Expr → MetaM (Option Expr) := fun _ => pure none) :
    MetaM (DerivResult × Statistics) := do
  let databaseStart ← if config.profile then IO.monoNanosNow else pure 0
  let database ← buildRuleDatabase
  let databaseNs ← if config.profile then (· - databaseStart) <$> IO.monoNanosNow else pure 0
  let statistics : Statistics := if config.profile then {
    phaseNs := ({} : Std.HashMap Name Nat).insert `databaseBuild databaseNs
    phaseCalls := ({} : Std.HashMap Name Nat).insert `databaseBuild 1 } else {}
  let initialState : State := { relationTrees := database.relations }
  let initialState := { initialState with statistics }
  let normalizationCoreCache ← IO.mkRef ({} : ExprMap Expr)
  let normalizationArgumentCache ← IO.mkRef ({} : ExprMap (Array Expr))
  let normalizationCseKeyCache ← IO.mkRef ({} : ExprMap Expr)
  let normalizationResultCache ← IO.mkRef ({} : ExprMap Simp.Result)
  let totalStart ← if config.profile then IO.monoNanosNow else pure 0
  let context : Context := {
    config, database, discharger, normalizationCoreCache, normalizationArgumentCache,
    normalizationCseKeyCache, normalizationResultCache }
  let (result, state) ← ((synthesizeInput input).run context).run initialState
  let output ← instantiateMVars result.output
  let proof ← instantiateMVars result.proof
  if output.hasExprMVar || proof.hasExprMVar || output.hasLevelMVar || proof.hasLevelMVar then
    throwError "fwd_deriv2: final result contains unresolved metavariables"
  let statistics ← if config.profile then
    let totalNs := (← IO.monoNanosNow) - totalStart + databaseNs
    pure { state.statistics with
      stepsUsed := state.steps
      phaseNs := state.statistics.phaseNs.insert `total totalNs
      phaseCalls := state.statistics.phaseCalls.insert `total 1 }
  else pure { state.statistics with stepsUsed := state.steps }
  pure ({ output, proof }, statistics)

/-- Synthesize a complete proof directly from a structured derivative input. -/
def synthesize (input : DerivInput) (config : Config := {})
    (discharger : Expr → MetaM (Option Expr) := fun _ => pure none) : MetaM DerivResult :=
  Prod.fst <$> synthesizeWithStatistics input config discharger

/-- Parse, synthesize, validate, and transactionally commit a complete proof to a tactic goal. -/
def synthesizeMVar (goal : MVarId) (config : Config := {}) :
    MetaM (DerivResult × Statistics) := goal.withContext do
  goal.checkNotAssigned `synthesizeMVar
  let saved ← saveState
  try
    let target ← instantiateMVars (← goal.getType)
    let some parsed ← ParsedRelation.ofExpr? target
      | throwError "fwd_deriv2: expected a derivative relation goal"
    let .mvar outputId := parsed.output.getAppFn
      | throwError "fwd_deriv2: expected an unassigned generated output"
    if ← outputId.isAssigned then
      throwError "fwd_deriv2: expected an unassigned generated output"
    let (result, statistics) ← synthesizeWithStatistics parsed.input config
    let commitStart ← if config.profile then IO.monoNanosNow else pure 0
    let outputMatches ← withAssignableSyntheticOpaque <|
      withTransparency config.transparency <| isDefEq parsed.output result.output
    unless outputMatches do
      throwError "fwd_deriv2: generated output does not match the caller output"
    let proofType ← inferType result.proof
    let goalType ← goal.getType
    let proofMatches ← withTransparency config.transparency <| isDefEq proofType goalType
    let proofMatches ← if proofMatches then pure true else
      withTransparency .all <| isDefEq proofType goalType
    unless proofMatches do
      throwError "fwd_deriv2: final proof has the wrong type\nproof:{indentExpr proofType}\ngoal:{indentExpr goalType}"
    goal.assign result.proof
    let statistics ← if config.profile then
      let commitNs := (← IO.monoNanosNow) - commitStart
      pure { statistics with
        phaseNs := statistics.phaseNs.insert `commit commitNs |>
          (·.insert `total ((statistics.phaseNs.get? `total).getD 0 + commitNs))
        phaseCalls := statistics.phaseCalls.insert `commit 1 }
    else pure statistics
    pure (result, statistics)
  catch ex =>
    restoreState saved
    throw ex

end NumLean.Tactic.FwdDeriv2
