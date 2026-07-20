module

public import Lean.Elab.Tactic.Config
public import Mathlib.Lean.Meta.RefinedDiscrTree

@[expose] public meta section

namespace NumLean.Tactic.FwdDeriv

open Lean Meta

-- Application layout of the current `NumLean.HasFwdDeriv` declaration.
namespace RelationLayout

def arity : Nat := 17
def scalarIndex : Nat := 0
def functionIndex : Nat := 14
def dualInputIndex : Nat := 15
def outputIndex : Nat := 16

def isRelationApp (expr : Expr) : Bool :=
  expr.getAppFn.constName? == some `NumLean.HasFwdDeriv && expr.getAppArgs.size == arity

partial def reduceProductProjectionHead (expr : Expr) : MetaM Expr := do
  unless expr.getAppFn.isConstOf ``Prod.fst || expr.getAppFn.isConstOf ``Prod.snd || expr.isProj do
    return expr
  let reduced := (← whnf expr).headBeta
  if reduced == expr then pure reduced else reduceProductProjectionHead reduced

/-- Expose the expression differentiated by a relation without zeta-reducing a leading let. -/
def body (f x : Expr) : MetaM Expr :=
  withConfig (fun config => { config with zeta := false, zetaDelta := false }) <|
    reduceProductProjectionHead (f.beta #[x])

end RelationLayout

/-- Rule metadata compiled once when a differentiation theorem is registered. -/
structure TheoremInfo where
  name : Name
  priority : Nat
  order : Nat
  numBinders : Nat
  xdxArgIndex : Nat := RelationLayout.dualInputIndex
  ydyArgIndex : Nat := RelationLayout.outputIndex
deriving Inhabited, BEq, Repr

/-- Whether synthesis retains the final proof term. Synthetic mode still validates every premise. -/
inductive ProofMode where
  | full
  | synthetic
deriving Inhabited, BEq, Repr

/-- Configuration shared by the tactic and the future data-only command.
Set `productProjection := false` to use the complete legacy MetaM projection path. -/
structure Config where
  proof : ProofMode := .full
  maxDepth : Nat := 100
  maxSteps : Nat := 10000
  transparency : TransparencyMode := .reducible
  profile : Bool := false
  productProjection : Bool := true
deriving Inhabited, BEq, Repr

/-- A recognized `HasFwdDeriv` goal with its output argument abstracted from the target.
`x` and `y` are derived from `xdx.1` and the controlled weak-head form of `f x`. -/
structure Goal where
  abstractedTarget : Expr
  𝕜 : Expr
  f : Expr
  x : Expr
  y : Expr
  xdx : Expr
deriving Inhabited

/-- A speculative target with an output metavariable private to one candidate. -/
structure Candidate where
  ydy : Expr
  target : Expr
deriving Inhabited

/-- Data produced by a completely validated synthesis. -/
structure Result where
  ydy : Expr
  proof : Option Expr
deriving Inhabited

/-- A non-throwing search result used to retain cache state after stable exhaustion. -/
inductive SearchOutcome where
  | success (result : Result)
  | failure
deriving Inhabited

/-- Ordered dependency bits corresponding to the flattened input context. -/
abbrev Dependencies := Array Bool

/-- Expressions and certificate reused by one-shot forward projections. -/
structure ProjectionPlan where
  p₁ : Expr
  dp₁ : Expr
  hp₁ : Expr
  projectedX : Expr
  projectedXdx : Expr
deriving Inhabited

/-- Cache key for a projection from a particular product-context shape. -/
structure ProjectionKey where
  𝕜 : Expr
  x : Expr
  xdx : Expr
  context : Expr
  dependencies : Dependencies
deriving BEq, Hashable

/-- A structural instance is reusable only under the same ordered local-instance context. -/
structure StructuralInstanceCacheEntry where
  result : Expr
  localInstances : Array Expr
deriving Inhabited

/-- Counters collected without retaining or pretty-printing searched expressions. -/
structure Statistics where
  goalsEntered : Nat := 0
  dependencyCacheHits : Nat := 0
  projectionCount : Nat := 0
  projectionOriginalDimensions : Nat := 0
  projectionCompressedDimensions : Nat := 0
  productProjectionSuccesses : Nat := 0
  productProjectionFailures : Nat := 0
  productProjectionLegacyFallbacks : Nat := 0
  legacyCertificateConstructions : Nat := 0
  productProjectionLastFailure : Option MessageData := none
  structuralInstanceCacheHits : Nat := 0
  structuralInstanceConstructorBuilds : Nat := 0
  structuralInstanceOrdinarySynthCalls : Nat := 0
  discrTreeLookups : Nat := 0
  candidateCacheHits : Nat := 0
  candidatesReturned : Nat := 0
  candidatesAttempted : Nat := 0
  conclusionUnificationFailures : Nat := 0
  recursivePremiseFailures : Nat := 0
  sideConditionFailures : Nat := 0
  typeClassFailures : Nat := 0
  successfulRules : Std.HashMap Name Nat := {}
  successCacheHits : Nat := 0
  failureCacheHits : Nat := 0
  maxRecursionDepth : Nat := 0
  generatedOutputSize : Nat := 0
  generatedOutputRepeatedEdges : Nat := 0
  generatedProofSize : Nat := 0
  generatedProofRepeatedEdges : Nat := 0
  ruleTimeNs : Std.HashMap Name Nat := {}
  phaseTimeNs : Std.HashMap Name Nat := {}
  phaseCalls : Std.HashMap Name Nat := {}
deriving Inhabited

/-- Read-only inputs to one synthesis run. -/
structure Context where
  config : Config := {}
  discharger : Expr → MetaM (Option Expr) := fun _ => pure none

/-- Mutable search data. Candidate attempts must snapshot this together with metavariable state. -/
structure State where
  numSteps : Nat := 0
  depth : Nat := 0
  dependencyCache : ExprMap Dependencies := {}
  projectionCache : Std.HashMap ProjectionKey ProjectionPlan := {}
  structuralInstanceCache : ExprMap StructuralInstanceCacheEntry := {}
  candidateCache : Std.HashMap Name (Array TheoremInfo) := {}
  runtimeTree : Option (RefinedDiscrTree Name) := none
  successCache : ExprMap Result := {}
  syntheticSuccessCache : ExprMap Expr := {}
  failureCache : ExprSet := {}
  inProgress : ExprSet := {}
  statistics : Statistics := {}
deriving Inhabited

/-- Search monad used by the later recognition and synthesis modules. -/
abbrev FwdDerivM := ReaderT Context <| StateT State MetaM

/-- Profile one aggregate phase. With profiling disabled this adds no clock reads or state updates. -/
def withPhaseTiming (phase : Name) (action : FwdDerivM α) : FwdDerivM α := do
  unless (← read).config.profile do return ← action
  let start ← IO.monoNanosNow
  try
    let result ← action
    let elapsed := (← IO.monoNanosNow) - start
    modify fun state =>
      let time := (state.statistics.phaseTimeNs.get? phase).getD 0
      let calls := (state.statistics.phaseCalls.get? phase).getD 0
      { state with statistics := { state.statistics with
          phaseTimeNs := state.statistics.phaseTimeNs.insert phase (time + elapsed)
          phaseCalls := state.statistics.phaseCalls.insert phase (calls + 1) } }
    return result
  catch ex =>
    let elapsed := (← IO.monoNanosNow) - start
    modify fun state =>
      let time := (state.statistics.phaseTimeNs.get? phase).getD 0
      let calls := (state.statistics.phaseCalls.get? phase).getD 0
      { state with statistics := { state.statistics with
          phaseTimeNs := state.statistics.phaseTimeNs.insert phase (time + elapsed)
          phaseCalls := state.statistics.phaseCalls.insert phase (calls + 1) } }
    throw ex

end NumLean.Tactic.FwdDeriv
