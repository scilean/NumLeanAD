import NumLeanAD.AD.HasFwdDeriv
import NumLeanAD.Tactic.FwdDeriv.Decl
import NumLeanAD.Tactic.FwdDeriv.Dependency

meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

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
    else
      mkFreshExprMVar binderType .natural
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
    else
      mkFreshExprMVar binderType .natural
    application := mkApp application arg
    type := body.instantiate1 arg
  unless nextArg == args.size do throwError "too many explicit arguments while applying {name}"
  pure application

private def mkProjectionTheorem
    (goal child : Goal) (plan : ProjectionPlan) (result : Result)
    (hp hg hu hf : Expr) : MetaM Expr := do
  let mut application ← mkConstWithFreshMVarLevels ``NumLean.hasFwdDeriv_proj
  let mut type ← inferType application
  let explicit := #[hp, hg, hu, hf]
  let mut nextArg := 0
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some goal.𝕜 | `f => some goal.f | `g => some child.f
      | `p₁ => some plan.p₁ | `dp₁ => some plan.dp₁ | `x => some goal.x
      | `u => some plan.projectedX | `e => some goal.y | `xdx => some goal.xdx
      | `ydy => some result.ydy | _ => none
    let arg ← match fixed? with
      | some arg => pure arg
      | none => do
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else mkFreshExprMVar binderType .natural
    application := mkApp application arg
    type := body.instantiate1 arg
  pure application

private def mkTDerivComp
    (𝕜 point fn clm projectionFn outer outerProof innerProof : Expr) : MetaM Expr := do
  let mut application ← mkConstWithFreshMVarLevels
    ``NumLean.FiberedAddTorsor.HasTDerivAt.comp
  let mut type ← inferType application
  let explicit := #[outerProof, innerProof]
  let mut nextArg := 0
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some 𝕜 | `f => some fn | `f' => some clm | `x => some point
      | `g => some projectionFn | `g' => some outer | _ => none
    let arg ← match fixed? with
      | some arg => pure arg
      | none => do
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else mkFreshExprMVar binderType .natural
    application := mkApp application arg
    type := body.instantiate1 arg
  pure application

private def mkTDerivProd
    (𝕜 point leftFn leftClm rightFn rightClm leftProof rightProof : Expr) : MetaM Expr := do
  let mut application ← mkConstWithFreshMVarLevels
    ``NumLean.FiberedAddTorsor.HasTDerivAt.prodMk
  let mut type ← inferType application
  let explicit := #[leftProof, rightProof]
  let mut nextArg := 0
  while type.isForall do
    let .forallE binderName binderType body binderInfo := type | unreachable!
    let fixed? := match binderName with
      | `𝕜 => some 𝕜 | `f => some leftFn | `f' => some leftClm
      | `g => some rightFn | `g' => some rightClm | `x => some point | _ => none
    let arg ← match fixed? with
      | some arg => pure arg
      | none => do
        if binderInfo.isExplicit then
          let arg := explicit[nextArg]!
          nextArg := nextArg + 1
          pure arg
        else mkFreshExprMVar binderType .natural
    application := mkApp application arg
    type := body.instantiate1 arg
  pure application

private structure LeafProjection where
  fn : Expr
  clm : Expr
  proof : Expr
deriving Inhabited

private def buildLeafProjection
    (𝕜 point tangent : Expr) (size index : Nat) : MetaM LeafProjection := do
  let domain ← inferType point
  let tangentType ← inferType tangent
  withLocalDeclD `z domain fun z => do
    let fn ← mkLambdaFVars #[z] z
    let clm ← mkScalarApp ``ContinuousLinearMap.id 𝕜 #[tangentType]
    let identityProof ← mkScalarApp ``NumLean.FiberedAddTorsor.hasTDerivAt_id 𝕜 #[point]
    let identityType ← mkScalarApp ``NumLean.FiberedAddTorsor.HasTDerivAt 𝕜 #[fn, clm, point]
    unless ← isDefEq (← inferType identityProof) identityType do
      throwError "failed to constrain the structural identity derivative"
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
      let resultType ← mkScalarApp ``NumLean.FiberedAddTorsor.HasTDerivAt 𝕜
        #[result.fn, result.clm, point]
      unless ← isDefEq (← inferType result.proof) resultType do
        throwError "failed to constrain a composed structural derivative"
      codomain := if useFst then leftTangent else rightTangent
    pure result

/-- Build and cache the complete one-shot projection plan for a dependency subset. -/
def buildProjectionPlan
    (𝕜 xdx : Expr) (context : ContextDescriptor)
    (dependencies : Dependencies) : FwdDerivM ProjectionPlan := do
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

private def transactional (attempt : FwdDerivM (Option Result)) : FwdDerivM (Option Result) := do
  let metaState ← getMCtx
  let searchState ← get
  try
    return ← attempt
  catch _ =>
    setMCtx metaState
    set searchState
    pure none

private def identity (goal : Goal) : FwdDerivM (Option Result) := transactional do
  let proof ← mkScalarApp ``NumLean.hasFwdDeriv_id goal.𝕜 #[goal.x, goal.xdx]
  unless ← isDefEq (← inferType proof) (mkApp goal.abstractedTarget goal.xdx) do return none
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
  let retainedProof := if (← read).config.proof == .full then some proof else none
  pure <| some { ydy, proof := retainedProof }

/-- Dispatch identity, constant, and proper-subset projection in dependency order. -/
def dispatchStructural (goal : Goal) (recurse : Recurse) : FwdDerivM (Option Result) := do
  let context ← flattenContext goal.x
  let analysis ← analyzeDependencies context goal.y
  if ← isDefEq goal.x goal.y then
    if let some result ← identity goal then return some result
  match analysis.kind with
  | .none => constant goal
  | .all => pure none
  | .proper => transactional do
    let plan ← buildProjectionPlan goal.𝕜 goal.xdx context analysis.dependencies
    let compressedType ← inferType plan.projectedX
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
        let body ← mkAppM ``NumLean.HasFwdDeriv #[goal.𝕜, g, plan.projectedX, goal.y, plan.projectedXdx, ydy]
        mkLambdaFVars #[ydy] body
      let child : Goal :=
        { abstractedTarget := abstractedTarget
          𝕜 := goal.𝕜
          f := g
          x := plan.projectedX
          y := goal.y
          xdx := plan.projectedXdx }
      let childResult ← recurse child
      let childProof ← match childResult.proof with
        | some proof => pure proof
        | none => mkFreshExprSyntheticOpaqueMVar (mkApp child.abstractedTarget childResult.ydy)
      let huType ← mkAppM ``Eq #[plan.projectedX, ← mkAppM' plan.p₁ #[goal.x]]
      let hu ← mkRfl plan.projectedX
      unless ← isDefEq (← inferType hu) huType do return none
      let factor ← withLocalDeclD `z (← inferType goal.x) fun z => do
        mkLambdaFVars #[z] (← mkAppM' g #[← mkAppM' plan.p₁ #[z]])
      let hfType ← mkAppM ``Eq #[goal.f, factor]
      let hf ← mkRfl goal.f
      unless ← isDefEq (← inferType hf) hfType do return none
      let proof ← mkProjectionTheorem goal child plan childResult
        plan.hp₁ childProof hu hf
      unless ← isDefEq (← inferType proof) (mkApp goal.abstractedTarget childResult.ydy) do return none
      let proof ← closeExprLevelMVars proof
      modify fun state => { state with statistics := { state.statistics with
        projectionCount := state.statistics.projectionCount + 1
        projectionOriginalDimensions := state.statistics.projectionOriginalDimensions + context.leaves.size
        projectionCompressedDimensions := state.statistics.projectionCompressedDimensions + usedCount } }
      let retainedProof := if (← read).config.proof == .full then some proof else none
      pure <| some { ydy := childResult.ydy, proof := retainedProof }

end NumLean.Tactic.FwdDeriv
