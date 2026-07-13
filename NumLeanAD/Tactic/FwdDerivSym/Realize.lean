import NumLeanAD.Tactic.FwdDerivSym.ProductionMatch
import NumLeanAD.Tactic.FwdDerivSym.Preprocess

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

structure RealizationStats where
  preprocessingNs : Nat := 0
  searchNs : Nat := 0
  setupNs : Nat := 0
  patternNs : Nat := 0
  coarseCaptureSkips : Nat := 0
  recursiveDispatchNs : Nat := 0
  structuralDispatchNs : Nat := 0
  projectionExactStructureNs : Nat := 0
  projectionParallelDescriptorNs : Nat := 0
  projectionSourceStructureDecompositionNs : Nat := 0
  projectionProductProgramNs : Nat := 0
  projectionReplacementNs : Nat := 0
  projectionChildTargetNs : Nat := 0
  projectionChildSearchNs : Nat := 0
  projectionCompatibilityNs : Nat := 0
  projectionPromotionAuditNs : Nat := 0
  coarseLookupNs : Nat := 0
  targetPreparationNs : Nat := 0
  cacheNs : Nat := 0
  recipeTreeNs : Nat := 0
  finalAuditNs : Nat := 0
  uninstrumentedNs : Nat := 0
  argumentsNs : Nat := 0
  outputNs : Nat := 0
  stabilityNs : Nat := 0
  rollbackNs : Nat := 0
  candidatesAttempted : Nat := 0
  realizationNs : Nat := 0
  rootClosureNs : Nat := 0
  rootTypeCheckNs : Nat := 0
  commitNs : Nat := 0
  proofDagNodes : Nat := 0
  proofRepeatedEdges : Nat := 0
  committed : Bool := false
  /-- Collision-prone diagnostic equality hint, never an identity, cache key, or security token. -/
  recipeFingerprint : Nat := 0
  selectedRecipeDag? : Option RecipeDagReport := none
  rejectionCounts : Array (ProductionRejection × Nat) := #[]
  successCacheHits : Nat := 0
  failureCacheHits : Nat := 0
  maxRecursionDepth : Nat := 0
  stepsUsed : Nat := 0
  proofDagTraversals : Nat := 0
  candidateSummariesAggregated : Nat := 0
  rejectionCountsAggregated : Nat := 0
  recipeFingerprintsComputed : Nat := 0
  fingerprintDagNs : Nat := 0
  deriving Inhabited, Repr

private def elapsed (profile : Bool) (start : Nat) : IO Nat :=
  if profile then (· - start) <$> IO.monoNanosNow else pure 0

private def binderCount (name : Name) : MetaM Nat := do
  let some info := (← getEnv).find? name
    | throwError "fwd_deriv_sym: unknown realization theorem {name}"
  let rec count : Expr → Nat
    | .forallE _ _ body _ => count body + 1
    | _ => 0
  pure (count info.type)

private partial def proofDagStats (root : Expr) : Nat × Nat := Id.run do
  let rec visit (e : Expr) : StateM (PHashSet Sym.ExprPtr) (Nat × Nat) := do
    let ptr : Sym.ExprPtr := { expr := e }
    if (← get).contains ptr then return (0, 1)
    modify (·.insert ptr)
    let children := match e with
      | .app f a => #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ b | .proj _ _ b => #[b]
      | _ => #[]
    let mut nodes := 1
    let mut repeated := 0
    for child in children do
      let stats ← visit child
      nodes := nodes + stats.1
      repeated := repeated + stats.2
    pure (nodes, repeated)
  (visit root).run' {}

/-- A collision-prone diagnostic equality hint over the semantic root recipe. It is not an identity,
cache key, or security token. Exact equality requires comparing structural reports and outputs too. -/
def recipeFingerprint (arena : Array RuleRecipe) (root : RuleRecipe) : Sym.SymM UInt64 := do
  let fvars ← IO.mkRef ({} : Std.HashMap FVarId Nat)
  let levelParams ← IO.mkRef ({} : Std.HashMap Name Nat)
  let exprMemo ← IO.mkRef ({} : Std.HashMap Sym.ExprPtr UInt64)
  let recipeMemo ← IO.mkRef ({} : Std.HashMap Nat UInt64)
  let fvarIndex (id : FVarId) : IO Nat := do
    if let some index := (← fvars.get)[id]? then return index
    let index := (← fvars.get).size
    fvars.modify (·.insert id index)
    pure index
  let levelParamIndex (name : Name) : IO Nat := do
    if let some index := (← levelParams.get)[name]? then return index
    let index := (← levelParams.get).size
    levelParams.modify (·.insert name index)
    pure index
  let rec hashLevel : Level → IO UInt64
    | .zero => pure 1
    | .succ u => do pure (mixHash 2 (← hashLevel u))
    | .max u v => do pure (mixHash (mixHash 3 (← hashLevel u)) (← hashLevel v))
    | .imax u v => do pure (mixHash (mixHash 4 (← hashLevel u)) (← hashLevel v))
    | .param name => do pure (mixHash 5 (hash (← levelParamIndex name)))
    | .mvar _ => pure 6
  let hashLevels (levels : List Level) : IO UInt64 := do
    let mut h := hash levels.length
    for level in levels do h := mixHash h (← hashLevel level)
    pure h
  let rec hashExpr (e : Expr) : IO UInt64 := do
    let ptr : Sym.ExprPtr := { expr := e }
    if let some h := (← exprMemo.get)[ptr]? then return h
    let h ← match e with
      | .bvar index => pure (mixHash 10 (hash index))
      | .fvar id => pure (mixHash 11 (hash (← fvarIndex id)))
      | .mvar _ => pure 12
      | .sort level => pure (mixHash 13 (← hashLevel level))
      | .const name levels => pure (mixHash (mixHash 14 (hash name)) (← hashLevels levels))
      | .app fn arg => pure (mixHash (mixHash 15 (← hashExpr fn)) (← hashExpr arg))
      | .lam _ type body _ =>
          pure (mixHash (mixHash 16 (← hashExpr type)) (← hashExpr body))
      | .forallE _ type body _ =>
          pure (mixHash (mixHash 17 (← hashExpr type)) (← hashExpr body))
      | .letE _ type value body nondep =>
          pure (mixHash (mixHash (mixHash (mixHash 18 (← hashExpr type))
            (← hashExpr value)) (← hashExpr body)) (hash nondep))
      | .lit literal => pure (mixHash 19 (hash literal))
      | .mdata _ body => hashExpr body
      | .proj name index body =>
          pure (mixHash (mixHash (mixHash 21 (hash name)) (hash index)) (← hashExpr body))
    exprMemo.modify (·.insert ptr h)
    pure h
  let hashArray (seed : UInt64) (values : Array Expr) : IO UInt64 := do
    let mut h := mixHash seed (hash values.size)
    for value in values do h := mixHash h (← hashExpr value)
    pure h
  let hashOptional (seed : UInt64) : Option Expr → IO UInt64
    | none => pure (mixHash seed 0)
    | some value => do pure (mixHash (mixHash seed 1) (← hashExpr value))
  let hashPayload (seed : UInt64) (payload : ProductProjectionPayload) : IO UInt64 := do
    let descriptor := payload.descriptor
    let mut h ← hashArray seed <| #[payload.scalar] ++ payload.structures.roots ++
      #[payload.projection, payload.compressedX, payload.restrictedFn, payload.parentFn,
        payload.parentX, payload.parentY, payload.parentXdx, descriptor.scalar]
    for values in #[descriptor.selectedLeaves, descriptor.primalLeafTypes,
        descriptor.tangentLeafTypes, descriptor.leafNormedAddCommGroups,
        descriptor.leafNormedSpaces, descriptor.leafTopologies,
        descriptor.leafFiberedAddTorsors, descriptor.leafSpaces,
        #[descriptor.sourceSpace, descriptor.sourceVAddCompatibility,
          descriptor.projectedSpace, descriptor.restrictedBody]] do
      h ← hashArray h values
    h ← hashOptional h descriptor.primalProductType
    h ← hashOptional h descriptor.tangentProductType
    h ← hashOptional h descriptor.compressedX
    h ← hashOptional h descriptor.compressedXdx
    h := descriptor.selectedSlots.foldl (fun h slot => mixHash h (hash slot))
      (mixHash h (hash descriptor.selectedSlots.size))
    h := descriptor.paths.foldl (fun h path => path.foldl
      (fun h direction => mixHash h (hash direction)) (mixHash h (hash path.size)))
      (mixHash h (hash descriptor.paths.size))
    pure h
  let rec hashRecipe (id : Nat) : Nat → IO UInt64
    | 0 => throw (IO.userError "cyclic recipe graph while fingerprinting")
    | fuel + 1 => do
      if let some h := (← recipeMemo.get)[id]? then return h
      let some recipe := arena[id]?
        | throw (IO.userError "invalid recipe child while fingerprinting")
      let mut fingerprint := mixHash 31 (hash recipe.ruleName)
      fingerprint := mixHash fingerprint (← hashLevels recipe.universes)
      fingerprint := mixHash fingerprint (← hashExpr recipe.output)
      fingerprint := mixHash fingerprint <| match recipe.structural? with
        | none => 0 | some .identity => 1 | some .constant => 2 | some .productProjection => 3
      fingerprint ← match recipe.productProjection? with
        | none => pure (mixHash fingerprint 0)
        | some payload => hashPayload (mixHash fingerprint 1) payload
      fingerprint := mixHash fingerprint (hash recipe.arguments.size)
      for plan in recipe.arguments do
        fingerprint ← match plan with
          | .expression value => pure (mixHash (mixHash fingerprint 1) (← hashExpr value))
          | .instance value => pure (mixHash (mixHash fingerprint 2) (← hashExpr value))
          | .child ref => pure (mixHash (mixHash fingerprint 3) (← hashRecipe ref.id fuel))
      recipeMemo.modify (·.insert id fingerprint)
      pure fingerprint
  hashRecipe root.arenaIndex (arena.size + 1)

private def structuralApp (name : Name) (fixed : Std.HashMap Name Expr) : Sym.SymM Expr := do
  let mut proof ← mkConstWithFreshMVarLevels name
  let mut type ← inferType proof
  let mut created : Array MVarId := #[]
  while type.isForall do
    let .forallE binder binderType body bi := type | unreachable!
    let arg ← match fixed[binder]? with
      | some value => pure value
      | none =>
        let value ← mkFreshExprMVar binderType
        if bi.isInstImplicit then created := created.push value.mvarId!
        pure value
    unless ← isDefEq (← inferType arg) binderType do
      throwError "fwd_deriv_sym: structural argument type mismatch for {name}.{binder}\nargument:{indentExpr (← inferType arg)}\nexpected:{indentExpr binderType}"
    proof ← Sym.shareCommon (mkApp proof arg)
    type := body.instantiate1 arg
  for id in created do
    unless ← id.isAssigned do id.assign (← synthInstance (← instantiateMVars (← id.getType)))
  proof ← instantiateMVars proof
  if proof.hasExprMVar || proof.hasLevelMVar then
    throwError "fwd_deriv_sym: unresolved bounded structural evidence"
  Sym.shareCommon proof

private def realizeProjection (recipe : RuleRecipe) (payload : ProductProjectionPayload)
    (child : Expr) : Sym.SymM Expr := do
  let childType ← whnf (← inferType child)
  let childTypeArgs := childType.getAppArgs
  unless childType.getAppFn.isConstOf ``NumLean.HasFwdDeriv && childTypeArgs.size == 19 do
    throwError "fwd_deriv_sym: malformed ProductProjection child certificate"
  let primal ← mkAppM ``NumLean.ProductProjection.primal #[payload.projection]
  let projectedX ← mkAppM' primal #[payload.parentX]
  let hyType ← mkAppM ``Eq #[payload.compressedX, projectedX]
  let hy ← mkAppM ``Eq.refl #[payload.compressedX]
  unless ← isDefEq (← inferType hy) hyType do
    throwError "fwd_deriv_sym: invalid ProductProjection point evidence"
  let parentType ← inferType payload.parentX
  let factor ← withLocalDeclD `z parentType fun z => do
    let projected ← mkAppM' primal #[z]
    mkLambdaFVars #[z] (← mkAppM' payload.restrictedFn #[projected])
  let hfType ← mkAppM ``Eq #[payload.parentFn, factor]
  let hf ← mkAppM ``Eq.refl #[payload.parentFn]
  unless ← isDefEq (← inferType hf) hfType do
    throwError "fwd_deriv_sym: invalid ProductProjection function evidence"
  structuralApp ``NumLean.hasFwdDeriv_productProjection_compatibleSource <|
      ({} : Std.HashMap Name Expr)
      |>.insert `𝕜 payload.scalar
      |>.insert `PX payload.descriptor.sourceSpace
      |>.insert `PY payload.descriptor.projectedSpace
      |>.insert `TZ childTypeArgs[2]! |>.insert `Z childTypeArgs[4]!
      |>.insert `ngZ payload.structures.targetNormedAddCommGroup
      |>.insert `nsZ payload.structures.targetNormedSpace
      |>.insert `topZ payload.structures.targetTopology
      |>.insert `torsorZ payload.structures.targetFiberedAddTorsor
      |>.insert `sourceTorsor payload.structures.sourceFiberedAddTorsor
      |>.insert `sourceCompatible payload.descriptor.sourceVAddCompatibility
      |>.insert `p payload.projection
      |>.insert `f payload.parentFn |>.insert `g payload.restrictedFn
      |>.insert `x payload.parentX |>.insert `y payload.compressedX
      |>.insert `e payload.parentY |>.insert `xdx payload.parentXdx
      |>.insert `ydy recipe.output |>.insert `hg child |>.insert `hy hy |>.insert `hf hf

/-- Realize an audited immutable arena bottom-up. The memo array preserves shared children. -/
def realizeRecipeArena (search : ProductionSearchContext) (arena : Array RuleRecipe)
    (root : RuleRecipe) : Sym.SymM Expr := do
  unless root.arenaIndex < arena.size && arena[root.arenaIndex]!.generation == root.generation do
    throwError "fwd_deriv_sym: invalid root SolutionRef generation/index"
  let mut proofs : Array Expr := #[]
  for i in [:arena.size] do
    let recipe := arena[i]!
    unless recipe.owner == search.lineage && recipe.generation == root.generation &&
        recipe.arenaIndex == i do
      throwError "fwd_deriv_sym: invalid arena generation/index/ownership"
    let expectedBinders ← binderCount recipe.ruleName
    if recipe.structural?.isNone && recipe.arguments.size != expectedBinders then
      throwError "fwd_deriv_sym: ArgumentPlan binder count mismatch for {recipe.ruleName}"
    let mut args := #[]
    for plan in recipe.arguments do
      match plan with
      | .expression value | .instance value => args := args.push value
      | .child ref =>
        unless ref.generation == root.generation && ref.id < i && ref.id < proofs.size do
          throwError "fwd_deriv_sym: invalid child SolutionRef generation/index"
        args := args.push proofs[ref.id]!
    let proof ← match recipe.structural?, recipe.productProjection? with
      | some .identity, none =>
        unless args.size == 3 do throwError "fwd_deriv_sym: malformed identity recipe"
        structuralApp ``NumLean.hasFwdDeriv_id <| ({} : Std.HashMap Name Expr)
          |>.insert `𝕜 args[0]! |>.insert `x args[1]! |>.insert `xdx args[2]!
      | some .constant, none =>
        unless args.size == expectedBinders do
          throwError "fwd_deriv_sym: malformed constant recipe"
        pure (mkAppN (mkConst recipe.ruleName recipe.universes) args)
      | some .productProjection, some payload =>
        unless args.size == 1 && payload.child?.isSome do
          throwError "fwd_deriv_sym: malformed ProductProjection recipe"
        realizeProjection recipe payload args[0]!
      | _, _ => pure (mkAppN (mkConst recipe.ruleName recipe.universes) args)
    let proof ← Sym.shareCommon proof
    discard <| inferType proof
    proofs := proofs.push proof
  pure proofs[root.arenaIndex]!

/-- Realize and enforce the common tactic/data root contract. -/
def validateAndRealize (search : ProductionSearchContext) (selection : ProductionSelection)
    (profile computeRecipeId : Bool) : Sym.SymM (Expr × Expr × RealizationStats) := do
  let some root := selection.recipe?
    | match selection.primaryFailure? with
      | some (.productCoherence message) =>
        throwError "fwd_deriv_sym: unsupported product projection: {message}"
      | _ => throwError "fwd_deriv_sym: unsupported: no bounded production recipe"
  finalArenaAudit selection.recipes root.generation
  let start ← if profile then IO.monoNanosNow else pure 0
  let proof ← realizeRecipeArena search selection.recipes root
  let realizationNs ← elapsed profile start
  let start ← if profile then IO.monoNanosNow else pure 0
  let proof ← instantiateMVars proof
  let output ← instantiateMVars root.output
  if proof.hasExprMVar || proof.hasLevelMVar || output.hasExprMVar || output.hasLevelMVar then
    throwError "fwd_deriv_sym: realization left unresolved metavariables"
  let closureNs ← elapsed profile start
  let start ← if profile then IO.monoNanosNow else pure 0
  let expected := mkAppN search.target.getAppFn (search.targetArgs.set! 18 output)
  let actual ← inferType proof
  unless actual == expected || (← isDefEq actual expected) do
    let actualArgs := actual.getAppArgs
    let expectedArgs := expected.getAppArgs
    let differing := (Array.range (min actualArgs.size expectedArgs.size)).filter
      fun i => actualArgs[i]! != expectedArgs[i]!
    let details ← withOptions (fun options => pp.all.set options true) do
      differing.mapM fun i => do
        pure m!"argument {i}:\n  actual:   {← ppExpr actualArgs[i]!}\n  expected: {← ppExpr expectedArgs[i]!}"
    throwError "fwd_deriv_sym: realized root proof has the wrong type; differing arguments={repr differing}\n{MessageData.joinSep details.toList (m!"\n")}\nactual:{indentExpr actual}\nexpected:{indentExpr expected}"
  let checkNs ← elapsed profile start
  let reportStart ← if profile then IO.monoNanosNow else pure 0
  let dag := if profile then proofDagStats proof else (0, 0)
  let recipeFingerprint ← if computeRecipeId then
    (·.toNat) <$> recipeFingerprint selection.recipes root
  else pure 0
  let fingerprintDagNs ← elapsed profile reportStart
  let stats : RealizationStats := {
    realizationNs := realizationNs
    rootClosureNs := closureNs
    rootTypeCheckNs := checkNs
    proofDagNodes := dag.1
    proofRepeatedEdges := dag.2
    recipeFingerprint
    fingerprintDagNs
    proofDagTraversals := if profile then 1 else 0
    recipeFingerprintsComputed := if computeRecipeId then 1 else 0 }
  pure (proof, output, stats)

/-- Internal transaction boundary shared by production commit and rollback regression tests. -/
def Internal.withSynthesisRollback (action : MetaM α) : MetaM α := do
  let saved ← saveState
  try action catch ex =>
    restoreState saved
    throw ex

/-- Validate, realize, and transactionally assign output and goal. -/
def synthesizeAndCommit (goal : MVarId) (config : Config) : MetaM RealizationStats := goal.withContext do
  withOptions (fun options => maxRecDepth.set options (max (maxRecDepth.get options) 10000)) do
    goal.checkNotAssigned `synthesizeAndCommit
    Internal.withSynthesisRollback do
      Sym.SymM.run do
        let preprocessStart ← if config.profile then IO.monoNanosNow else pure 0
        let p ← preprocess goal config
        let preprocessingNs ← elapsed config.profile preprocessStart
        let lineage ← registerContext p.localContext
        let target ← Sym.shareCommon p.target
        let search ← match ← prepareProductionSearch target lineage config.profile
            config.debugProjectionLeafMemo config.debugCoarseCaptureGuard with
          | .ok search => pure search
          | .error reason => throwError "fwd_deriv_sym: invalid production target: {repr reason}"
        let selection ← selectProductionRecipe (← getCompiledRules) search config.maxDepth config.maxSteps
        selection.ensureSupported config.maxDepth config.maxSteps
        let (proof, output, stats) ←
          validateAndRealize search selection config.profile config.profile
        let stats ← if config.profile then do
          let phases := selection.attempts.foldl (init := ({} : ProductionPhaseStats))
            fun total attempt =>
              { total with
                setupNs := total.setupNs + attempt.stats.setupNs
                patternNs := total.patternNs + attempt.stats.patternNs
                coarseCaptureSkips := total.coarseCaptureSkips + attempt.stats.coarseCaptureSkips
                recursiveDispatchNs := total.recursiveDispatchNs + attempt.stats.recursiveDispatchNs
                structuralDispatchNs := total.structuralDispatchNs + attempt.stats.structuralDispatchNs
                projectionExactStructureNs := total.projectionExactStructureNs + attempt.stats.projectionExactStructureNs
                projectionParallelDescriptorNs := total.projectionParallelDescriptorNs + attempt.stats.projectionParallelDescriptorNs
                projectionSourceStructureDecompositionNs := total.projectionSourceStructureDecompositionNs + attempt.stats.projectionSourceStructureDecompositionNs
                projectionProductProgramNs := total.projectionProductProgramNs + attempt.stats.projectionProductProgramNs
                projectionReplacementNs := total.projectionReplacementNs + attempt.stats.projectionReplacementNs
                projectionChildTargetNs := total.projectionChildTargetNs + attempt.stats.projectionChildTargetNs
                projectionChildSearchNs := total.projectionChildSearchNs + attempt.stats.projectionChildSearchNs
                projectionCompatibilityNs := total.projectionCompatibilityNs + attempt.stats.projectionCompatibilityNs
                argumentsNs := total.argumentsNs + attempt.stats.argumentsNs
                outputNs := total.outputNs + attempt.stats.outputNs
                stabilityNs := total.stabilityNs + attempt.stats.stabilityNs
                rollbackNs := total.rollbackNs + attempt.stats.rollbackNs }
          let reportStart ← IO.monoNanosNow
          let selectedRecipeDag? := selection.recipeDag?
          let reportNs ← elapsed true reportStart
          pure { stats with
            preprocessingNs
            searchNs := selection.elapsedNs
            setupNs := phases.setupNs
            patternNs := phases.patternNs
            coarseCaptureSkips := phases.coarseCaptureSkips
            recursiveDispatchNs := phases.recursiveDispatchNs
            structuralDispatchNs := phases.structuralDispatchNs
            projectionExactStructureNs := phases.projectionExactStructureNs
            projectionParallelDescriptorNs := phases.projectionParallelDescriptorNs
            projectionSourceStructureDecompositionNs := phases.projectionSourceStructureDecompositionNs
            projectionProductProgramNs := phases.projectionProductProgramNs
            projectionReplacementNs := phases.projectionReplacementNs
            projectionChildTargetNs := phases.projectionChildTargetNs
            projectionChildSearchNs := phases.projectionChildSearchNs
            projectionCompatibilityNs := phases.projectionCompatibilityNs
            projectionPromotionAuditNs := selection.projectionPromotionAuditNs
            coarseLookupNs := selection.coarseLookupNs
            targetPreparationNs := selection.targetPreparationNs
            cacheNs := selection.cacheNs
            recipeTreeNs := selection.recipeTreeNs
            finalAuditNs := selection.finalAuditNs
            uninstrumentedNs := selection.uninstrumentedNs
            argumentsNs := phases.argumentsNs
            outputNs := phases.outputNs
            stabilityNs := phases.stabilityNs
            rollbackNs := phases.rollbackNs
            candidatesAttempted := selection.candidatesAttempted
            selectedRecipeDag?
            fingerprintDagNs := stats.fingerprintDagNs + reportNs
            rejectionCounts := selection.orderedRejectionCounts
            successCacheHits := selection.successCacheHits
            failureCacheHits := selection.failureCacheHits
            maxRecursionDepth := selection.maxRecursionDepth
            stepsUsed := selection.stepsUsed
            candidateSummariesAggregated := selection.attempts.size
            rejectionCountsAggregated := selection.orderedFailures.size }
        else pure stats
        let commitStart ← if config.profile then IO.monoNanosNow else pure 0
        withAssignableSyntheticOpaque do
          unless ← isDefEq search.targetArgs[18]! output do
            throwError "fwd_deriv_sym: synthesized output is incompatible with caller output"
        goal.assign proof
        let commitNs ← elapsed config.profile commitStart
        pure { stats with commitNs, committed := true }

end NumLean.Tactic.FwdDerivSym
