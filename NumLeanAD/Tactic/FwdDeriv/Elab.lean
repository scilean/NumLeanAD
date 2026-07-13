import NumLeanAD.Tactic.FwdDeriv.Core

namespace NumLean.Tactic.FwdDeriv

open Lean Meta Elab Tactic Command Parser.Tactic

/-- Elaborate the user-facing configuration shared by `fwd_deriv` and `#fwd_deriv`. -/
declare_config_elab elabConfig Config

macro "full" : term => `(ProofMode.full)
macro "synthetic" : term => `(ProofMode.synthetic)

private def ensureGeneratedOutput (decl : Decl) : MetaM Unit := do
  let .mvar outputId := decl.output.getAppFn
    | throwError "fwd_deriv expects the final HasFwdDeriv output to be a generated metavariable, got{indentExpr decl.output}"
  if ← outputId.isAssigned then
    throwError "fwd_deriv expects an unassigned generated output metavariable"

private def phaseSummary (values : Std.HashMap Name Nat) : String :=
  let value (phase : Name) := (values.get? phase).getD 0
  s!"inclusive.reflectedProgramConstruction:{value `reflectedProgramConstructionInclusive}|inclusive.legacyCertificateConstruction:{value `legacyCertificateConstructionInclusive}|leaf.legacyStructuralProjectionPlanning:{value `legacyStructuralProjectionPlanningLeaf}|leaf.legacyProjectionExpressionConstruction:{value `legacyProjectionExpressionConstructionLeaf}|leaf.structuralInstanceSynthesis:{value `structuralInstanceSynthesis}|leaf.hasTDerivCertificate:{value `hasTDerivCertificate}|leaf.projectionCertificate:{value `projectionCertificate}|leaf.productProjectionBridgeApplication:{value `productProjectionBridgeApplication}|recognitionDependency:{value `recognitionDependency}|recursiveSearch:{value `recursiveSearch}|theoremDatabase:{value `theoremDatabase}|theoremApplication:{value `theoremApplication}|finalClosureValidation:{value `finalClosureValidation}|proofDagSizing:{value `proofDagSizing}|goalCommit:{value `goalCommit}"

private def statisticsMessage (statistics : Statistics) : MessageData :=
  m!"fwd_deriv profile: goals={statistics.goalsEntered}, dependencyCacheHits={statistics.dependencyCacheHits}, projections={statistics.projectionCount}, projectionDimensions={statistics.projectionOriginalDimensions}->{statistics.projectionCompressedDimensions}, productProjectionSuccesses={statistics.productProjectionSuccesses}, productProjectionFailures={statistics.productProjectionFailures}, productProjectionLegacyFallbacks={statistics.productProjectionLegacyFallbacks}, legacyCertificateConstructions={statistics.legacyCertificateConstructions}, productProjectionLastFailure={statistics.productProjectionLastFailure}, structuralInstanceConstructorBuilds={statistics.structuralInstanceConstructorBuilds}, structuralInstanceCacheHits={statistics.structuralInstanceCacheHits}, structuralInstanceOrdinarySynthCalls={statistics.structuralInstanceOrdinarySynthCalls}, lookups={statistics.discrTreeLookups}, candidateCacheHits={statistics.candidateCacheHits}, candidatesReturned={statistics.candidatesReturned}, candidates={statistics.candidatesAttempted}, unificationFailures={statistics.conclusionUnificationFailures}, recursiveFailures={statistics.recursivePremiseFailures}, sideConditionFailures={statistics.sideConditionFailures}, typeClassFailures={statistics.typeClassFailures}, successCacheHits={statistics.successCacheHits}, failureCacheHits={statistics.failureCacheHits}, depth={statistics.maxRecursionDepth}, outputSize={statistics.generatedOutputSize}, proofSize={statistics.generatedProofSize}, phaseNs={phaseSummary statistics.phaseTimeNs}, phaseCalls={phaseSummary statistics.phaseCalls}"

private partial def dagSize (expr : Expr) (seen : ExprSet := {}) : Nat × ExprSet :=
  if seen.contains expr then (0, seen) else
    let seen := seen.insert expr
    let children := match expr with
      | .app f a => #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ b | .proj _ _ b => #[b]
      | _ => #[]
    children.foldl (init := (1, seen)) fun (size, seen) child =>
      let (childSize, seen) := dagSize child seen
      (size + childSize, seen)

private def finalize (result : Result) (state : State) (profile : Bool) : MetaM (Result × State) := do
  let closureStart ← if profile then IO.monoNanosNow else pure 0
  let ydy ← closeExprLevelMVars (← instantiateMVars result.ydy)
  let proof ← result.proof.mapM fun proof => do
    closeExprLevelMVars (← instantiateMVars proof)
  if ydy.hasExprMVar || ydy.hasLevelMVar ||
      proof.any fun proof => proof.hasExprMVar || proof.hasLevelMVar then
    throwError "forward-derivative synthesis produced unresolved metavariables"
  let result := { ydy, proof }
  if !profile then return (result, state)
  let closureElapsed := (← IO.monoNanosNow) - closureStart
  let dagStart ← IO.monoNanosNow
  let outputSize := (dagSize ydy).1
  let proofSize := proof.map (fun proof => (dagSize proof).1) |>.getD 0
  let dagElapsed := (← IO.monoNanosNow) - dagStart
  return (result, { state with statistics := { state.statistics with
    generatedOutputSize := outputSize, generatedProofSize := proofSize
    phaseTimeNs := state.statistics.phaseTimeNs.insert `finalClosureValidation closureElapsed |>
      (·.insert `proofDagSizing dagElapsed)
    phaseCalls := state.statistics.phaseCalls.insert `finalClosureValidation 1 |>
      (·.insert `proofDagSizing 1) } })

private def run (mvarId : MVarId) (config : Config) (commit : Bool) : MetaM (Result × State) := do
  let recognitionStart ← if config.profile then IO.monoNanosNow else pure 0
  let decl ← recognize mvarId
  ensureGeneratedOutput decl
  let recognitionElapsed ← if config.profile then pure ((← IO.monoNanosNow) - recognitionStart) else pure 0
  let (result, state) ← ((withPhaseTiming `recursiveSearch (synthesize decl.goal)).run { config }).run {}
  let state := if config.profile then { state with statistics := { state.statistics with
    phaseTimeNs := state.statistics.phaseTimeNs.insert `recognitionDependency
      ((state.statistics.phaseTimeNs.get? `recognitionDependency).getD 0 + recognitionElapsed)
    phaseCalls := state.statistics.phaseCalls.insert `recognitionDependency
      ((state.statistics.phaseCalls.get? `recognitionDependency).getD 0 + 1) } } else state
  let (result, state) ← finalize result state config.profile
  let commitStart ← if config.profile && commit then IO.monoNanosNow else pure 0
  if commit then decl.commit result config.proof
  let state ← if config.profile && commit then
    let elapsed := (← IO.monoNanosNow) - commitStart
    pure { state with statistics := { state.statistics with
      phaseTimeNs := state.statistics.phaseTimeNs.insert `goalCommit elapsed
      phaseCalls := state.statistics.phaseCalls.insert `goalCommit 1 } }
  else pure state
  pure (result, state)

/-- Synthesize and commit a forward derivative. Synthetic mode is profiling-only and unsound. -/
syntax (name := fwdDeriv) "fwd_deriv" optConfig : tactic

elab_rules : tactic
  | `(tactic| fwd_deriv $cfg:optConfig) => do
      let config ← elabConfig cfg
      let goals ← getUnsolvedGoals
      unless goals.length == 1 do
        throwError "fwd_deriv expects exactly one goal, but found {goals.length}"
      if config.proof == .synthetic then
        logWarning "fwd_deriv (proof := synthetic) is profiling-only and closes the goal with synthetic sorry after validated synthesis"
      let (_, state) ← goals[0]!.withContext <| run goals[0]! config true
      if config.profile then logInfo (statisticsMessage state.statistics)
      replaceMainGoal []

private def runCommand (cfg : TSyntax ``Parser.Tactic.optConfig) (type : Term) : CommandElabM Unit :=
  withoutModifyingEnv <| runTermElabM fun _ => do
      let (config, _) ← ((elabConfig cfg) { elaborator := `fwdDerivCommand, recover := false }).run
        { goals := [] }
      let config := { config with proof := .synthetic }
      let target ← Term.elabType type
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let proofGoal ← mkFreshExprSyntheticOpaqueMVar target
      let (result, state) ← run proofGoal.mvarId! config false
      logInfo m!"fwd_deriv output: {result.ydy}"
      if config.profile then logInfo (statisticsMessage state.statistics)

/--
Compute a validated forward-derivative output without declaring or committing a proof. This command
always uses synthetic validated search and never inserts a `sorry` into the environment.
-/
elab "#fwd_deriv" cfg:optConfig type:term : command => do
  runCommand cfg type

end NumLean.Tactic.FwdDeriv
