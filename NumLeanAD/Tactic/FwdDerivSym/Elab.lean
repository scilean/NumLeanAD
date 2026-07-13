import NumLeanAD.Tactic.FwdDerivSym.Pipeline

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta Elab Tactic Command Parser.Tactic

declare_config_elab elabConfig Config

private partial def containsIdent (name : Name) (stx : Syntax) : Bool :=
  (stx.isIdent && stx.getId == name) || stx.getArgs.any (containsIdent name)

private def rejectLegacyConfig (cfg : Syntax) : CoreM Unit := do
  for key in [`proof, `transparency, `productProjection] do
    if containsIdent key cfg then
      throwError "fwd_deriv_sym: legacy option '{key}' is not supported; this interface always builds and checks a full proof and accepts profile, maxDepth, maxSteps, and debug/benchmark-only debugProjectionLeafMemo/debugCoarseCaptureGuard"

private def checkSummary (report : ReflectionReport) : MessageData :=
  m!"fwd_deriv_sym check: recipeFingerprint={report.recipeFingerprint}, output={report.ydy}, checked=true, committed=false"

private def commandProfileBody (report : ReflectionReport) (stats : SharingStats) : MessageData :=
  m!"fwd_deriv_sym profile:\nS1 preprocessing: ns={stats.preprocessingNs}\nS2 reflection/dependency: reflectionNs={stats.reflectionNs}, dependencyNs={stats.dependencyNs}, dagNodes={stats.uniqueDagNodes}, repeatedDagEdges={stats.repeatedDagEdges}, dependencyCache={stats.dependencyCacheHits}/{stats.dependencyCacheMisses}\nS3 recipe construction: recipeNs={stats.recipeNs}, renderingNs={stats.renderingNs}, selectedDimensions={stats.selectedDimensions}\nS4 bounded search: recipeFingerprint={report.recipeFingerprint}, selectedRecipeDag={repr report.selectedRecipeDag?}, candidates={stats.candidatesAttempted}, coarseCaptureSkips={stats.productionCoarseCaptureSkips}, successCacheHits={stats.successCacheHits}, failureCacheHits={stats.failureCacheHits}, maxDepthReached={stats.maxRecursionDepth}, rejections={report.productionRejections}, searchNs={stats.productionTotalNs}, setupNs={stats.productionSetupNs}, patternNs={stats.productionPatternNs}, recursiveDispatchNs={stats.productionRecursiveDispatchNs}, structuralDispatchNs={stats.productionStructuralDispatchNs}, coarseLookupNs={stats.productionCoarseLookupNs}, targetPreparationNs={stats.productionTargetPreparationNs}, cacheNs={stats.productionCacheNs}, argumentsNs={stats.productionArgumentsNs}, outputNs={stats.productionOutputNs}, stabilityNs={stats.productionStabilityNs}, recipeTreeNs={stats.productionRecipeTreeNs}, finalAuditNs={stats.productionFinalAuditNs}, rollbackNs={stats.productionRollbackNs}, resharingNs={stats.productionResharingNs}, uninstrumentedNs={stats.productionUninstrumentedNs}\nS4 projection subphases: exactStructureNs={stats.productionProjectionExactStructureNs}, parallelDescriptorNs={stats.productionProjectionParallelDescriptorNs}, sourceStructureDecompositionNs={stats.productionProjectionSourceStructureDecompositionNs}, productProgramNs={stats.productionProjectionProductProgramNs}, replacementNs={stats.productionProjectionReplacementNs}, childTargetNs={stats.productionProjectionChildTargetNs}, childSearchInclusiveNs={stats.productionProjectionChildSearchNs}, compatibilityNs={stats.productionProjectionCompatibilityNs}, promotionAuditInclusiveNs={stats.productionProjectionPromotionAuditNs}\nS5 realization/check/discard: realizationNs={stats.realizationNs}, closureNs={stats.rootClosureNs}, typeCheckNs={stats.rootTypeCheckNs}, fingerprintDagNs={stats.fingerprintDagNs}, proofDagNodes={stats.realizedProofDagNodes}, proofRepeatedEdges={stats.realizedProofRepeatedEdges}, checkedProofs={stats.checkedProofs}, committed=false"

private def commandProfile (report : ReflectionReport) (stats : SharingStats) : MessageData :=
  m!"{commandProfileBody report stats}\nS4 budget: stepsUsed={stats.stepsUsed}"

private def tacticProfile (stats : RealizationStats) : MessageData :=
  m!"fwd_deriv_sym profile:\nS1 preprocessing: ns={stats.preprocessingNs}\nS2 reflection/dependency: integratedInSearch=true\nS3 recipe construction: sharedRegistration=true\nS4 bounded search: recipeFingerprint={stats.recipeFingerprint}, selectedRecipeDag={repr stats.selectedRecipeDag?}, candidates={stats.candidatesAttempted}, coarseCaptureSkips={stats.coarseCaptureSkips}, successCacheHits={stats.successCacheHits}, failureCacheHits={stats.failureCacheHits}, maxDepthReached={stats.maxRecursionDepth}, stepsUsed={stats.stepsUsed}, rejections={repr stats.rejectionCounts}, searchNs={stats.searchNs}, setupNs={stats.setupNs}, patternNs={stats.patternNs}, recursiveDispatchNs={stats.recursiveDispatchNs}, structuralDispatchNs={stats.structuralDispatchNs}, coarseLookupNs={stats.coarseLookupNs}, targetPreparationNs={stats.targetPreparationNs}, cacheNs={stats.cacheNs}, argumentsNs={stats.argumentsNs}, outputNs={stats.outputNs}, stabilityNs={stats.stabilityNs}, recipeTreeNs={stats.recipeTreeNs}, finalAuditNs={stats.finalAuditNs}, rollbackNs={stats.rollbackNs}, uninstrumentedNs={stats.uninstrumentedNs}\nS4 projection subphases: exactStructureNs={stats.projectionExactStructureNs}, parallelDescriptorNs={stats.projectionParallelDescriptorNs}, sourceStructureDecompositionNs={stats.projectionSourceStructureDecompositionNs}, productProgramNs={stats.projectionProductProgramNs}, replacementNs={stats.projectionReplacementNs}, childTargetNs={stats.projectionChildTargetNs}, childSearchInclusiveNs={stats.projectionChildSearchNs}, compatibilityNs={stats.projectionCompatibilityNs}, promotionAuditInclusiveNs={stats.projectionPromotionAuditNs}\nS5 realization/check/commit: realizationNs={stats.realizationNs}, closureNs={stats.rootClosureNs}, typeCheckNs={stats.rootTypeCheckNs}, commitNs={stats.commitNs}, fingerprintDagNs={stats.fingerprintDagNs}, proofDagNodes={stats.proofDagNodes}, proofRepeatedEdges={stats.proofRepeatedEdges}, committed={stats.committed}"

def runDiagnostic (goal : MVarId) (config : Config) : MetaM ReflectionReport :=
  withOptions (fun options => maxRecDepth.set options (max (maxRecDepth.get options) 10000)) <|
    runPipeline goal config

syntax (name := fwdDerivSym) "fwd_deriv_sym" optConfig : tactic

elab_rules : tactic
  | `(tactic| fwd_deriv_sym $cfg:optConfig) => do
      rejectLegacyConfig cfg.raw
      let config ← elabConfig cfg
      let goals ← getUnsolvedGoals
      unless goals.length == 1 do
        throwError "fwd_deriv_sym expects exactly one goal, but found {goals.length}"
      let stats ← synthesizeAndCommit goals[0]! config
      if config.profile then
        logInfo (tacticProfile stats)

private def runCommand (cfg : TSyntax ``Parser.Tactic.optConfig) (type : Term) : CommandElabM Unit :=
  withoutModifyingEnv <| runTermElabM fun _ => do
    rejectLegacyConfig cfg.raw
    let (config, _) ← ((elabConfig cfg) { elaborator := `fwdDerivSymCommand, recover := false }).run
      { goals := [] }
    let target ← Term.elabType type
    Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    let proofGoal ← mkFreshExprSyntheticOpaqueMVar target
    let report ← runDiagnostic proofGoal.mvarId! config
    logInfo (checkSummary report)
    if let some stats := report.stats then logInfo (commandProfile report stats)

/-- Fully realize and check a `HasFwdDeriv` type, then discard the proof and output assignments. -/
elab (name := fwdDerivSymCommand) "#fwd_deriv_sym" cfg:optConfig type:term : command =>
  runCommand cfg type

end NumLean.Tactic.FwdDerivSym
