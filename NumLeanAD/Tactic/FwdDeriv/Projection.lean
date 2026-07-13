import NumLeanAD.AD.ProductProjection
import NumLeanAD.Tactic.FwdDeriv.Decl
import NumLeanAD.Tactic.FwdDeriv.Dependency

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

initialize registerTraceClass `NumLeanAD.fwdDeriv.productProjection


/-- The recursive entry point used after structural context reduction. -/
abbrev Recurse := Goal → FwdDerivM Result

private def mkRightAssociated (xs : Array Expr) : MetaM Expr := do
  if xs.isEmpty then throwError "cannot construct an empty projected context"
  let mut result := xs.back!
  for i in [0:xs.size - 1] do
    result ← mkAppM ``Prod.mk #[xs[xs.size - 2 - i]!, result]
  pure result

private def projectIndex (root : Expr) (size index : Nat) : MetaM Expr := do
  let mut value := root
  for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
  if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value

private def replaceLeaves
    (leaves replacements : Array Expr) (e : Expr) : Expr :=
  e.replace fun subterm =>
    match leaves.findIdx? (· == subterm) with
    | some i => some replacements[i]!
    | none => none

private def mkRfl (type : Expr) : MetaM Expr :=
  mkAppM ``Eq.refl #[type]


private def productArgs? (type : Expr) : Option (Expr × Expr) :=
  let args := type.getAppArgs
  if type.isAppOfArity ``Prod 2 then some (args[0]!, args[1]!) else none

private def activeLocalInstances : MetaM (Array Expr) := do
  return (← getLocalInstances).map (·.fvar)

private def cachedFVarsAreAvailable (result : Expr) : MetaM Bool := do
  let fvars := (← result.collectFVars.run {}).2.fvarIds
  let lctx ← getLCtx
  return fvars.all lctx.contains

private partial def synthesizeStructuralInstanceAux (requested : Expr) : FwdDerivM Expr := do
  let requested ← instantiateMVars requested
  let closed := !requested.hasExprMVar && !requested.hasLevelMVar
  let localInstances ← activeLocalInstances
  if closed then
    if let some entry := (← get).structuralInstanceCache.get? requested then
      if entry.localInstances == localInstances && (← cachedFVarsAreAvailable entry.result) then
        modify fun state => { state with statistics := { state.statistics with
          structuralInstanceCacheHits := state.statistics.structuralInstanceCacheHits + 1 } }
        return entry.result
  let args := requested.getAppArgs
  let constructor? :=
    if requested.getAppFn.isConstOf ``NumLean.FiberedAddTorsor then
      some ``NumLean.FiberedAddTorsor.instProd
    else if requested.getAppFn.isConstOf
        ``NumLean.FiberedAddTorsor.TopologicalFiberedAddTorsor then
      some ``NumLean.FiberedAddTorsor.instTopologicalFiberedAddTorsorProd
    else none
  let productShape? := constructor?.bind fun constructor =>
    if args.size < 2 then none else
      return (constructor, ← productArgs? args[0]!, ← productArgs? args[1]!)
  let result ← match productShape? with
    | some (constructor, (g₁, g₂), (p₁, p₂)) => do
      let mut application ← mkConstWithFreshMVarLevels constructor
      let mut type ← inferType application
      while type.isForall do
        let .forallE binderName binderType body binderInfo := type | unreachable!
        let arg ← match binderName with
          | `G => pure g₁ | `H => pure g₂ | `P => pure p₁ | `Q => pure p₂
          | _ =>
            if binderInfo.isInstImplicit then synthesizeStructuralInstanceAux binderType
            else throwError "unexpected binder {binderName} in structural instance constructor {constructor}"
        unless ← isDefEq (← inferType arg) binderType do
          throwError "invalid prerequisite while constructing structural instance{indentExpr requested}"
        application := mkApp application arg
        type := body.instantiate1 arg
      modify fun state => { state with statistics := { state.statistics with
        structuralInstanceConstructorBuilds := state.statistics.structuralInstanceConstructorBuilds + 1 } }
      pure application
    | none => do
      modify fun state => { state with statistics := { state.statistics with
        structuralInstanceOrdinarySynthCalls := state.statistics.structuralInstanceOrdinarySynthCalls + 1 } }
      synthInstance requested
  let result ← instantiateMVars result
  unless ← isDefEq (← inferType result) requested do
    throwError "synthesized structural instance has type{indentExpr (← inferType result)}\nbut expected{indentExpr requested}"
  if closed && !result.hasExprMVar && !result.hasLevelMVar then
    modify fun state => { state with structuralInstanceCache :=
      state.structuralInstanceCache.insert requested { result, localInstances } }
  pure result

private def synthesizeStructuralInstance (requested : Expr) : FwdDerivM Expr :=
  withPhaseTiming `structuralInstanceSynthesis (synthesizeStructuralInstanceAux requested)

private def synthesizeExprInstances (expr : Expr) : FwdDerivM Expr := do
  for mvarId in (expr.collectMVars {}).result do
    unless ← mvarId.isAssigned do
      let type ← instantiateMVars (← mvarId.getType)
      if (← isClass? type).isSome then
        mvarId.assign (← synthesizeStructuralInstance type)
  instantiateMVars expr

namespace Internal

/-- Internal test access; not part of the supported tactic API. -/
def synthesizeStructuralInstanceForTest (requested : Expr) : FwdDerivM Expr :=
  synthesizeStructuralInstance requested


end Internal

private def mkScalarApp (name : Name) (𝕜 : Expr) (args : Array Expr) : MetaM Expr := do
  let mut application ← mkConstWithFreshMVarLevels name
  let mut type ← inferType application
  let mut nextArg := 0
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let arg ← if binderName == `𝕜 || binderName.toString.startsWith "R" then
      pure 𝕜
    else if binderInfo.isExplicit then
      if h : nextArg < args.size then
        let arg := args[nextArg]
        nextArg := nextArg + 1
        unless ← isDefEq (← inferType arg) binderType do
          throwError "explicit argument has the wrong type while applying {name}"
        pure arg
      else
        break
    else mkFreshExprMVar binderType .natural
    application := mkApp application arg
    type := body.instantiate1 arg
  unless nextArg == args.size do
    throwError "too many explicit arguments while applying {name}"
  pure application

private def mkExplicitApp (name : Name) (args : Array Expr) : MetaM Expr := do
  let mut application ← mkConstWithFreshMVarLevels name
  let mut type ← inferType application
  let mut nextArg := 0
  while type.isForall do
    let .forallE _ binderType body binderInfo := type | unreachable!
    let arg ← if binderInfo.isExplicit then
      if h : nextArg < args.size then
        let arg := args[nextArg]
        nextArg := nextArg + 1
        unless ← isDefEq (← inferType arg) binderType do
          throwError "explicit argument has the wrong type while applying {name}"
        pure arg
      else
        break
    else mkFreshExprMVar binderType .natural
    application := mkApp application arg
    type := body.instantiate1 arg
  unless nextArg == args.size do throwError "too many explicit arguments while applying {name}"
  pure application

private def mkProjectionTheorem
    (goal child : Goal) (plan : ProjectionPlan) (result : Result)
    (hp hg hu hf : Expr) : FwdDerivM Expr := withPhaseTiming `projectionCertificate do
  let mut application ← mkConstWithFreshMVarLevels ``NumLean.hasFwdDeriv_proj
  let mut type ← inferType application
  let xType ← inferType goal.x
  let txType ← inferType (← mkAppM ``Prod.snd #[goal.xdx])
  let yType ← inferType goal.y
  let tyType ← inferType (← mkAppM ``Prod.snd #[result.ydy])
  let projectedXType ← inferType plan.projectedX
  let projectedTXType ← inferType (← mkAppM ``Prod.snd #[plan.projectedXdx])
  let explicit := #[hp, hg, hu, hf]
  let mut nextArg := 0
  let mut instanceArgs : Array Expr := #[]
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some goal.𝕜 | `TX => some txType | `TY => some tyType
      | `X => some xType | `Y => some yType | `TX₁ => some projectedTXType
      | `X₁ => some projectedXType | `f => some goal.f | `g => some child.f
      | `p₁ => some plan.p₁ | `dp₁ => some plan.dp₁ | `x => some goal.x
      | `u => some plan.projectedX | `e => some goal.y | `xdx => some goal.xdx
      | `ydy => some result.ydy | _ => none
    let arg ← match fixed? with
      | some arg => do
        unless ← isDefEq (← inferType arg) binderType do
          throwError "failed to constrain a projection theorem argument"
        pure arg
      | none => do
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else
          let arg ← mkFreshExprMVar binderType .natural
          if binderInfo.isInstImplicit then instanceArgs := instanceArgs.push arg
          pure arg
    application := mkApp application arg
    type := body.instantiate1 arg
  let _ ← inferType application
  for arg in instanceArgs do
    arg.mvarId!.assign (← synthesizeStructuralInstance (← instantiateMVars (← inferType arg)))
  instantiateMVars application

private def mkProductProjectionTheorem
    (goal child : Goal) (result : Result) (projection childProof hu hf : Expr) : FwdDerivM Expr :=
    withPhaseTiming `productProjectionBridgeApplication do
  let mut application ← mkConstWithFreshMVarLevels ``NumLean.hasFwdDeriv_productProjection
  let mut type ← inferType application
  let outputPointType ← inferType goal.y
  let outputTangentType ← inferType (← mkAppM ``Prod.snd #[result.ydy])
  -- This preserves the legacy tactic's current instance boundary.  If these captured output
  -- structures do not match the child certificate exactly, theorem application fails honestly.
  let outputSpace ← synthesizeExprInstances
    (← mkScalarApp ``NumLean.ProductSpace.of goal.𝕜 #[outputTangentType, outputPointType])
  let explicit := #[projection, childProof, hu, hf]
  let mut nextArg := 0
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some goal.𝕜 | `PZ => some outputSpace
      | `f => some goal.f | `g => some child.f
      | `x => some goal.x | `y => some child.x | `e => some goal.y
      | `xdx => some goal.xdx | `ydy => some result.ydy | _ => none
    let arg ← match fixed? with
      | some arg => pure arg
      | none =>
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else mkFreshExprMVar binderType .natural
    unless ← isDefEq (← inferType arg) binderType do
      throwError "failed to constrain ProductProjection bridge argument {binderName}"
    application := mkApp application arg
    type := body.instantiate1 arg
  synthesizeExprInstances application

private def mkTDerivComp
    (𝕜 point fn clm projectionFn outer outerProof innerProof : Expr) : FwdDerivM Expr :=
    withPhaseTiming `hasTDerivCertificate do
  let mut application ← mkConstWithFreshMVarLevels
    ``NumLean.FiberedAddTorsor.HasTDerivAt.comp
  let mut type ← inferType application
  let explicit := #[outerProof, innerProof]
  let mut nextArg := 0
  let mut instanceArgs : Array Expr := #[]
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some 𝕜 | `f => some fn | `f' => some clm | `x => some point
      | `g => some projectionFn | `g' => some outer | _ => none
    let arg ← match fixed? with
      | some arg => do
        unless ← isDefEq (← inferType arg) binderType do
          throwError "failed to constrain a composed derivative argument"
        pure arg
      | none => do
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else
          let arg ← mkFreshExprMVar binderType .natural
          if binderInfo.isInstImplicit then instanceArgs := instanceArgs.push arg
          pure arg
    application := mkApp application arg
    type := body.instantiate1 arg
  let _ ← inferType application
  for arg in instanceArgs do
    arg.mvarId!.assign (← synthesizeStructuralInstance (← instantiateMVars (← inferType arg)))
  instantiateMVars application

private def mkTDerivProd
    (𝕜 point leftFn leftClm rightFn rightClm leftProof rightProof : Expr) : FwdDerivM Expr :=
    withPhaseTiming `hasTDerivCertificate do
  let mut application ← mkConstWithFreshMVarLevels
    ``NumLean.FiberedAddTorsor.HasTDerivAt.prodMk
  let mut type ← inferType application
  let explicit := #[leftProof, rightProof]
  let mut nextArg := 0
  let mut instanceArgs : Array Expr := #[]
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some 𝕜 | `f => some leftFn | `f' => some leftClm
      | `g => some rightFn | `g' => some rightClm | `x => some point | _ => none
    let arg ← match fixed? with
      | some arg => do
        unless ← isDefEq (← inferType arg) binderType do
          throwError "failed to constrain a product derivative argument"
        pure arg
      | none => do
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else
          let arg ← mkFreshExprMVar binderType .natural
          if binderInfo.isInstImplicit then instanceArgs := instanceArgs.push arg
          pure arg
    application := mkApp application arg
    type := body.instantiate1 arg
  let _ ← inferType application
  for arg in instanceArgs do
    arg.mvarId!.assign (← synthesizeStructuralInstance (← instantiateMVars (← inferType arg)))
  instantiateMVars application

private structure LeafProjection where
  fn : Expr
  clm : Expr
  proof : Expr
deriving Inhabited

private structure ReflectedProjectionPlan where
  projection : Expr
  p₁ : Expr
  projectedX : Expr
  projectedXdx : Expr
deriving Inhabited

private def mkProductSpace (𝕜 pointType tangentType : Expr) : FwdDerivM Expr := do
  synthesizeExprInstances (← mkScalarApp ``NumLean.ProductSpace.of 𝕜 #[tangentType, pointType])

private def mkProductSpaceProd (left right : Expr) : FwdDerivM Expr := do
  synthesizeExprInstances (← mkExplicitApp ``NumLean.ProductSpace.prod #[left, right])

private partial def mkParallelProductSpaces (𝕜 : Expr) (points tangents : Array Expr) :
    FwdDerivM (Expr × Array Expr) := do
  unless points.size == tangents.size && !points.isEmpty do
    throwError "parallel product-space descriptors have inconsistent dimensions"
  let mut leaves := #[]
  for i in [:points.size] do
    leaves := leaves.push (← mkProductSpace 𝕜 (← inferType points[i]!) (← inferType tangents[i]!))
  let mut result := leaves.back!
  for i in [0:leaves.size - 1] do
    result ← mkProductSpaceProd leaves[leaves.size - 2 - i]! result
  pure (result, leaves)

private partial def mkReflectedLeafProjection
    (spaces : Array Expr) (index : Nat) : FwdDerivM Expr := do
  if spaces.size == 1 then
    return ← synthesizeExprInstances (← mkExplicitApp ``NumLean.ProductProjection.id #[spaces[0]!])
  let restSpaces := spaces.extract 1 spaces.size
  let (rest, _) ← mkParallelProductSpacesFromSpaces restSpaces
  if index == 0 then
    synthesizeExprInstances (← mkExplicitApp ``NumLean.ProductProjection.fst #[spaces[0]!, rest])
  else
    let snd ← synthesizeExprInstances
      (← mkExplicitApp ``NumLean.ProductProjection.snd #[spaces[0]!, rest])
    let selected ← mkReflectedLeafProjection restSpaces (index - 1)
    synthesizeExprInstances (← mkExplicitApp ``NumLean.ProductProjection.comp #[selected, snd])
where
  mkParallelProductSpacesFromSpaces (spaces : Array Expr) : FwdDerivM (Expr × Array Expr) := do
    let mut result := spaces.back!
    for i in [0:spaces.size - 1] do
      result ← mkProductSpaceProd spaces[spaces.size - 2 - i]! result
    pure (result, spaces)

/-- Reflect the dependency mask into a compact mathematical product-projection program. -/
private def buildReflectedProjectionPlan (𝕜 xdx : Expr) (context : ContextDescriptor)
    (dependencies : Dependencies) : FwdDerivM ReflectedProjectionPlan :=
    withPhaseTiming `reflectedProgramConstructionInclusive do
  let point ← mkAppM ``Prod.fst #[xdx]
  let tangent ← mkAppM ``Prod.snd #[xdx]
  let mut tangentLeaves := #[]
  for i in [:context.leaves.size] do
    tangentLeaves := tangentLeaves.push (← projectIndex tangent context.leaves.size i)
  let (_, spaces) ← mkParallelProductSpaces 𝕜 context.leaves tangentLeaves
  let mut selected := #[]
  let mut selectedPoints := #[]
  for i in [:context.leaves.size] do
    if dependencies[i]! then
      selected := selected.push (← mkReflectedLeafProjection spaces i)
      selectedPoints := selectedPoints.push context.leaves[i]!
  if selected.isEmpty then throwError "cannot build a projection for an empty dependency set"
  let mut projection := selected.back!
  for i in [0:selected.size - 1] do
    projection ← synthesizeExprInstances (← mkExplicitApp ``NumLean.ProductProjection.prodMk
      #[selected[selected.size - 2 - i]!, projection])
  let projectedX ← mkRightAssociated selectedPoints
  let p₁ ← mkAppM ``NumLean.ProductProjection.primal #[projection]
  let dp₁ ← mkAppM ``NumLean.ProductProjection.tangent #[projection]
  let projectedXdx ← mkAppM ``Prod.mk
    #[← mkAppM' p₁ #[point], ← mkAppM' (← mkAppM ``DFunLike.coe #[dp₁]) #[tangent]]
  pure { projection, p₁, projectedX, projectedXdx }

private def buildLeafProjection
    (𝕜 point tangent : Expr) (size index : Nat) : FwdDerivM LeafProjection :=
    withPhaseTiming `legacyProjectionExpressionConstructionLeaf do
  let domain ← inferType point
  let tangentType ← inferType tangent
  withLocalDeclD `z domain fun z => do
    let fn ← mkLambdaFVars #[z] z
    let clm ← mkScalarApp ``ContinuousLinearMap.id 𝕜 #[tangentType]
    let identityProof ← mkScalarApp ``NumLean.FiberedAddTorsor.hasTDerivAt_id 𝕜 #[point]
    let identityType ← mkScalarApp ``NumLean.FiberedAddTorsor.HasTDerivAt 𝕜 #[fn, clm, point]
    unless ← isDefEq (← inferType identityProof) identityType do
      throwError "failed to constrain the structural identity derivative"
    let identityProof ← synthesizeExprInstances identityProof
    let mut result : LeafProjection :=
      { fn, clm, proof := identityProof }
    let mut codomain := tangentType
    for step in [:index + if index + 1 < size then 1 else 0] do
      let useFst := step == index && index + 1 < size
      let value ← mkAppM' result.fn #[point]
      let projection := if useFst then ``Prod.fst else ``Prod.snd
      let derivTheorem := if useFst then ``NumLean.FiberedAddTorsor.hasTDerivAt_fst
        else ``NumLean.FiberedAddTorsor.hasTDerivAt_snd
      let clmProjection := if useFst then ``ContinuousLinearMap.fst else ``ContinuousLinearMap.snd
      let currentTangentArgs := codomain.getAppArgs
      unless codomain.isAppOfArity ``Prod 2 && currentTangentArgs.size == 2 do
        throwError "projection path expected a product tangent space{indentExpr codomain}"
      let leftTangent := currentTangentArgs[0]!
      let rightTangent := currentTangentArgs[1]!
      let outer ← mkScalarApp clmProjection 𝕜 #[leftTangent, rightTangent]
      let outerProof ← mkScalarApp derivTheorem 𝕜 #[value]
      let valueType ← inferType value
      let projectionFn ← withLocalDeclD `v valueType fun v => do
        mkLambdaFVars #[v] (← mkAppM projection #[v])
      let outerProofType ← mkScalarApp ``NumLean.FiberedAddTorsor.HasTDerivAt 𝕜
        #[projectionFn, outer, value]
      unless ← isDefEq (← inferType outerProof) outerProofType do
        throwError "failed to constrain a structural projection derivative"
      let outerProof ← synthesizeExprInstances outerProof
      let nextFn ← withLocalDeclD `w domain fun w => do
        let nextFn ← mkLambdaFVars #[w] (← mkAppM projection #[← mkAppM' result.fn #[w]])
        pure nextFn
      if step == 0 then
        result := { fn := nextFn, clm := outer, proof := outerProof }
      else
        let nextClm ← mkScalarApp ``ContinuousLinearMap.comp 𝕜 #[outer, result.clm]
        let nextProof ← mkTDerivComp 𝕜 point result.fn result.clm projectionFn outer
          outerProof result.proof
        result := { fn := nextFn, clm := nextClm, proof := nextProof }
      codomain := if useFst then leftTangent else rightTangent
    result := { result with proof := ← synthesizeExprInstances result.proof }
    let resultType ← mkScalarApp ``NumLean.FiberedAddTorsor.HasTDerivAt 𝕜
      #[result.fn, result.clm, point]
    unless ← isDefEq (← inferType result.proof) resultType do
      throwError "failed to constrain the completed structural derivative"
    pure result

/-- Build and cache the complete one-shot projection plan for a dependency subset. -/
def buildProjectionPlan
    (𝕜 xdx : Expr) (context : ContextDescriptor)
    (dependencies : Dependencies) : FwdDerivM ProjectionPlan :=
    withPhaseTiming `legacyStructuralProjectionPlanningLeaf do
  let x ← mkAppM ``Prod.fst #[xdx]
  let key : ProjectionKey := { 𝕜, x, xdx, context := context.expression, dependencies }
  if !𝕜.hasExprMVar && !x.hasExprMVar && !xdx.hasExprMVar && !context.expression.hasExprMVar then
    if let some plan := (← get).projectionCache.get? key then return plan
  let point ← mkAppM ``Prod.fst #[xdx]
  let tangent ← mkAppM ``Prod.snd #[xdx]
  let mut selected : Array LeafProjection := #[]
  for i in [:context.leaves.size] do
    if dependencies[i]! then
      selected := selected.push (← buildLeafProjection 𝕜 point tangent context.leaves.size i)
  if selected.isEmpty then throwError "cannot build a projection for an empty dependency set"
  let mut combined := selected.back!
  for i in [0:selected.size - 1] do
    let left := selected[selected.size - 2 - i]!
    let domain ← inferType point
    let next ← withLocalDeclD `z domain fun z => do
      let body ← mkAppM ``Prod.mk #[← mkAppM' left.fn #[z], ← mkAppM' combined.fn #[z]]
      let fn ← mkLambdaFVars #[z] body
      let clm ← mkScalarApp ``ContinuousLinearMap.prod 𝕜 #[left.clm, combined.clm]
      let proof ← mkTDerivProd 𝕜 point left.fn left.clm combined.fn combined.clm
        left.proof combined.proof
      pure { fn, clm, proof }
    combined := next
  let mut usedLeaves : Array Expr := #[]
  for i in [:context.leaves.size] do
    if dependencies[i]! then usedLeaves := usedLeaves.push context.leaves[i]!
  let projectedX ← mkRightAssociated usedLeaves
  let dpFunction ← mkAppM ``DFunLike.coe #[combined.clm]
  let projectedXdx ← mkAppM ``Prod.mk
    #[← mkAppM' combined.fn #[point], mkApp dpFunction tangent]
  let plan : ProjectionPlan :=
    { p₁ := combined.fn
      dp₁ := combined.clm
      hp₁ := combined.proof
      projectedX := projectedX
      projectedXdx := projectedXdx }
  if !𝕜.hasExprMVar && !x.hasExprMVar && !xdx.hasExprMVar && !context.expression.hasExprMVar &&
      !plan.p₁.hasExprMVar && !plan.dp₁.hasExprMVar && !plan.hp₁.hasExprMVar &&
      !plan.projectedX.hasExprMVar && !plan.projectedXdx.hasExprMVar then
    modify fun s => { s with projectionCache := s.projectionCache.insert key plan }
  pure plan

private def isFatalProjectionException (ex : Exception) : Bool :=
  ex.isMaxHeartbeat || ex.isMaxRecDepth || ex.isRuntime || ex.isInterrupt ||
    (match ex with | .internal .. => true | _ => false)

private def transactional (attempt : FwdDerivM (Option α)) : FwdDerivM (Option α) := do
  let metaState ← getMCtx
  let searchState ← get
  try
    return ← attempt
  catch ex =>
    setMCtx metaState
    set searchState
    if isFatalProjectionException ex then throw ex else pure none

namespace Internal

def isFatalProjectionExceptionForTest (ex : Exception) : Bool :=
  isFatalProjectionException ex

def transactionalForTest (attempt : FwdDerivM (Option α)) : FwdDerivM (Option α) :=
  transactional attempt

end Internal

private def tryReflectedProjectionPlan (𝕜 xdx : Expr) (context : ContextDescriptor)
    (dependencies : Dependencies) : FwdDerivM (Option ReflectedProjectionPlan) := do
  let metaState ← getMCtx
  let searchState ← get
  try
    if (← read).config.transparency != .reducible then
      throwError "ProductProjection reflection requires reducible descriptor transparency"
    return some (← buildReflectedProjectionPlan 𝕜 xdx context dependencies)
  catch ex =>
    if isFatalProjectionException ex then
      throw ex
    setMCtx metaState
    set searchState
    let diagnostic := ex.toMessageData
    modify fun state => { state with statistics := { state.statistics with
      productProjectionFailures := state.statistics.productProjectionFailures + 1
      productProjectionLastFailure := some diagnostic } }
    trace[NumLeanAD.fwdDeriv.productProjection]
      "reflected construction failed; using legacy projection: {diagnostic}"
    pure none

private def identity (goal : Goal) : FwdDerivM (Option Result) := transactional do
  let proof ← mkScalarApp ``NumLean.hasFwdDeriv_id goal.𝕜 #[goal.x, goal.xdx]
  unless ← isDefEq (← inferType proof) (mkApp goal.abstractedTarget goal.xdx) do return none
  let proof ← closeExprLevelMVars (← synthesizeExprInstances proof)
  let retainedProof := if (← read).config.proof == .full then some proof else none
  pure <| some { ydy := goal.xdx, proof := retainedProof }

private def constant (goal : Goal) : FwdDerivM (Option Result) := transactional do
  let outputType ← whnf (← inferType (← goal.mkFreshCandidate).ydy)
  let .app (.app (.const ``Prod ..) _) tangentType := outputType
    | return none
  let zeroInst ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``Zero) tangentType)
  let zero := mkApp2 (← mkConstWithFreshMVarLevels ``Zero.zero) tangentType zeroInst
  let ydy ← mkAppM ``Prod.mk #[goal.y, zero]
  let proof ← mkScalarApp ``NumLean.hasFwdDeriv_const goal.𝕜 #[goal.x, goal.xdx, goal.y]
  unless ← isDefEq (← inferType proof) (mkApp goal.abstractedTarget ydy) do return none
  let ydy ← closeExprLevelMVars (← synthesizeExprInstances ydy)
  let proof ← closeExprLevelMVars (← synthesizeExprInstances proof)
  let retainedProof := if (← read).config.proof == .full then some proof else none
  pure <| some { ydy, proof := retainedProof }

/-- Dispatch structural rules. Proper subsets use reflected projections by default and fall back to
the legacy MetaM construction when reflection is ordinarily inapplicable. -/
def dispatchStructural (goal : Goal) (recurse : Recurse) : FwdDerivM (Option Result) := do
  let (context, analysis) ← withPhaseTiming `recognitionDependency do
    let context ← flattenContext goal.x
    return (context, ← analyzeDependencies context goal.y)
  if ← isDefEq goal.x goal.y then
    if let some result ← identity goal then return some result
  match analysis.kind with
  | .none => constant goal
  | .all => pure none
  | .proper => withOptions (fun options => synthInstance.maxSize.set options
      (max (synthInstance.maxSize.get options) (context.leaves.size * 1024))) <| transactional do
    let useProductProjection := (← read).config.productProjection
    let reflected? ← if useProductProjection then
      tryReflectedProjectionPlan goal.𝕜 goal.xdx context analysis.dependencies
    else pure none
    let legacy? ← if reflected?.isSome then pure none else do
      if useProductProjection then
        modify fun state => { state with statistics := { state.statistics with
          productProjectionLegacyFallbacks := state.statistics.productProjectionLegacyFallbacks + 1 } }
      modify fun state => { state with statistics := { state.statistics with
        legacyCertificateConstructions := state.statistics.legacyCertificateConstructions + 1 } }
      some <$> withPhaseTiming `legacyCertificateConstructionInclusive
        (buildProjectionPlan goal.𝕜 goal.xdx context analysis.dependencies)
    let p₁ := reflected?.map (·.p₁) |>.getD legacy?.get!.p₁
    let projectedX := reflected?.map (·.projectedX) |>.getD legacy?.get!.projectedX
    let projectedXdx := reflected?.map (·.projectedXdx) |>.getD legacy?.get!.projectedXdx
    let compressedType ← inferType projectedX
    withLocalDeclD `u compressedType fun u => do
      let mut replacements : Array Expr := #[]
      let mut usedLeaves : Array Expr := #[]
      let usedCount := analysis.dependencies.count true
      for i in [:context.leaves.size] do
        if analysis.dependencies[i]! then
          usedLeaves := usedLeaves.push context.leaves[i]!
          replacements := replacements.push (← projectIndex u usedCount replacements.size)
      let restrictedBody := replaceLeaves
        usedLeaves replacements goal.y
      let g ← mkLambdaFVars #[u] restrictedBody
      let outputType ← inferType (← goal.mkFreshCandidate).ydy
      let abstractedTarget ← withLocalDeclD `ydy outputType fun ydy => do
        let body ← mkAppM ``NumLean.HasFwdDeriv #[goal.𝕜, g, projectedX, goal.y, projectedXdx, ydy]
        mkLambdaFVars #[ydy] body
      let child : Goal :=
        { abstractedTarget := abstractedTarget
          𝕜 := goal.𝕜
          f := g
          x := projectedX
          y := goal.y
          xdx := projectedXdx }
      let childResult ← recurse child
      let childProof ← match childResult.proof with
        | some proof => pure proof
        | none => mkSorry (mkApp child.abstractedTarget childResult.ydy) true
      let huType ← mkAppM ``Eq #[projectedX, ← mkAppM' p₁ #[goal.x]]
      let hu ← mkRfl projectedX
      unless ← isDefEq (← inferType hu) huType do throwError "projection input equality failed"
      let factor ← withLocalDeclD `z (← inferType goal.x) fun z => do
        mkLambdaFVars #[z] (← mkAppM' g #[← mkAppM' p₁ #[z]])
      let hfType ← mkAppM ``Eq #[goal.f, factor]
      let hf ← mkRfl goal.f
      unless ← isDefEq (← inferType hf) hfType do throwError "projection function equality failed"
      let proof ← match (reflected?, legacy?) with
        | (some reflected, none) =>
          let proof ← mkProductProjectionTheorem goal child childResult
            reflected.projection childProof hu hf
          modify fun state => { state with statistics := { state.statistics with
            productProjectionSuccesses := state.statistics.productProjectionSuccesses + 1 } }
          pure proof
        | (none, some plan) =>
          withPhaseTiming `legacyCertificateConstructionInclusive
            (mkProjectionTheorem goal child plan childResult plan.hp₁ childProof hu hf)
        | (some _, some _) | (none, none) =>
          throwError "invalid projection implementation selection"
      let ydy ← closeExprLevelMVars (← instantiateMVars childResult.ydy)
      let proof ← closeExprLevelMVars (← instantiateMVars proof)
      if ydy.hasExprMVar || proof.hasExprMVar || (← hasUnresolvedLevelMVars ydy) ||
          (← hasUnresolvedLevelMVars proof) then
        throwError "projection produced unresolved metavariables"
      modify fun state => { state with statistics := { state.statistics with
        projectionCount := state.statistics.projectionCount + 1
        projectionOriginalDimensions := state.statistics.projectionOriginalDimensions + context.leaves.size
        projectionCompressedDimensions := state.statistics.projectionCompressedDimensions + usedCount } }
      let retainedProof := if (← read).config.proof == .full then some proof else none
      pure <| some { ydy, proof := retainedProof }

end NumLean.Tactic.FwdDeriv
