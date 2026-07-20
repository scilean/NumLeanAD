import Lean.Meta.Sym
import NumLeanAD.AD.HasFwdDeriv

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

-- Application layout and derived expressions for `NumLean.HasFwdDeriv`.
namespace RelationLayout

def functionIndex (args : Array Expr) : Nat := args.size - 3
def dualInputIndex (args : Array Expr) : Nat := args.size - 2
def outputIndex (args : Array Expr) : Nat := args.size - 1
def instanceStart (args : Array Expr) : Nat := functionIndex args - 9

def isRelationApp (expr : Expr) : Bool :=
  expr.getAppFn.constName? == some ``NumLean.HasFwdDeriv && expr.getAppArgs.size >= 3

partial def reduceProductProjectionHead (expr : Expr) : MetaM Expr := do
  unless expr.getAppFn.isConstOf ``Prod.fst || expr.getAppFn.isConstOf ``Prod.snd || expr.isProj do
    return expr
  let reduced := (← whnf expr).headBeta
  if reduced == expr then pure reduced else reduceProductProjectionHead reduced

def point (xdx : Expr) : MetaM Expr := do
  whnf (← mkAppM ``Prod.fst #[xdx])

private partial def reduceHeadBeta (expr : Expr) : Expr :=
  let reduced := expr.headBeta
  if reduced == expr then expr else reduceHeadBeta reduced

/-- Beta-reduce `f x` and projection heads without zeta-reducing an exposed leading let. -/
def body (f x : Expr) : MetaM Expr :=
  reduceProductProjectionHead (reduceHeadBeta (mkApp f x))

def bodyFromArgs (args : Array Expr) : MetaM Expr := do
  let x ← point args[dualInputIndex args]!
  body args[functionIndex args]! x

def ruleBodyFromArgs (args : Array Expr) : MetaM Expr := do
  let f := args[functionIndex args]!
  let .forallE _ sourceType _ _ ← whnf (← inferType f)
    | throwError "HasFwdDeriv function argument is not unary"
  let x ← mkFreshExprMVar (some sourceType) .natural `x
  body f x

end RelationLayout

/-- User-facing controls for the bounded, full-proof symbolic search. -/
structure Config where
  /-- Emit the S1-S5 phase profile. Disabled by default; no timings are collected when false. -/
  profile : Bool := false
  /-- Maximum recursive child depth. The root has depth zero. -/
  maxDepth : Nat := 100
  /-- Maximum number of distinct search targets entered during one invocation. -/
  maxSteps : Nat := 10000
  /-- Debug/benchmark-only A/B switch. Production keeps exact-leaf memoization enabled. -/
  debugProjectionLeafMemo : Bool := true
  /-- Debug/benchmark-only A/B switch. Production keeps sound coarse capture guards enabled. -/
  debugCoarseCaptureGuard : Bool := true
  deriving Inhabited

/-- The exact instance arguments carried by a reflected `HasFwdDeriv` target. -/
structure CalculusStructures where
  field : Expr
  sourceNormedAddCommGroup : Expr
  sourceNormedSpace : Expr
  targetNormedAddCommGroup : Expr
  targetNormedSpace : Expr
  sourceTopology : Expr
  targetTopology : Expr
  sourceFiberedAddTorsor : Expr
  targetFiberedAddTorsor : Expr
  deriving Inhabited

def CalculusStructures.ofHasFwdDerivArgs (args : Array Expr) : Option CalculusStructures :=
  if args.size >= 12 then
    let start := RelationLayout.instanceStart args
    some {
    field := args[start]!
    sourceNormedAddCommGroup := args[start + 1]!
    sourceNormedSpace := args[start + 2]!
    targetNormedAddCommGroup := args[start + 3]!
    targetNormedSpace := args[start + 4]!
    sourceTopology := args[start + 5]!
    targetTopology := args[start + 6]!
    sourceFiberedAddTorsor := args[start + 7]!
    targetFiberedAddTorsor := args[start + 8]! }
  else none

def CalculusStructures.roots (s : CalculusStructures) : Array Expr :=
  #[s.field, s.sourceNormedAddCommGroup, s.sourceNormedSpace,
    s.targetNormedAddCommGroup, s.targetNormedSpace, s.sourceTopology,
    s.targetTopology, s.sourceFiberedAddTorsor, s.targetFiberedAddTorsor]

structure ContextId where
  index : Nat
  deriving Inhabited, BEq, Hashable, Repr

/-- A compacted Sym-local-context snapshot. Slots are declaration-order `FVarId`s. -/
structure ContextLineage where
  parent? : Option ContextId
  maxFVar? : Option FVarId
  slots : Array FVarId
  decls : Array LocalDecl
  deriving Inhabited

structure SharingStats where
  uniqueDagNodes : Nat := 0
  repeatedDagEdges : Nat := 0
  uniqueTypePointers : Nat := 0
  reflectionNs : Nat := 0
  dependencyNodes : Nat := 0
  dependencyMemoHits : Nat := 0
  dependencyCacheHits : Nat := 0
  dependencyCacheMisses : Nat := 0
  bitsetUnions : Nat := 0
  selectedDimensions : Nat := 0
  replacementNodes : Nat := 0
  replacementPointerReuse : Nat := 0
  dependencyNs : Nat := 0
  recipeNs : Nat := 0
  renderingNs : Nat := 0
  preprocessingNs : Nat := 0
  candidatesAttempted : Nat := 0
  successCacheHits : Nat := 0
  failureCacheHits : Nat := 0
  maxRecursionDepth : Nat := 0
  stepsUsed : Nat := 0
  productionSetupNs : Nat := 0
  productionPatternNs : Nat := 0
  productionCoarseCaptureSkips : Nat := 0
  productionRecursiveDispatchNs : Nat := 0
  productionStructuralDispatchNs : Nat := 0
  productionProjectionExactStructureNs : Nat := 0
  productionProjectionParallelDescriptorNs : Nat := 0
  productionProjectionSourceStructureDecompositionNs : Nat := 0
  productionProjectionProductProgramNs : Nat := 0
  productionProjectionReplacementNs : Nat := 0
  productionProjectionChildTargetNs : Nat := 0
  productionProjectionChildSearchNs : Nat := 0
  productionProjectionCompatibilityNs : Nat := 0
  productionProjectionPromotionAuditNs : Nat := 0
  productionCoarseLookupNs : Nat := 0
  productionTargetPreparationNs : Nat := 0
  productionCacheNs : Nat := 0
  productionRecipeTreeNs : Nat := 0
  productionFinalAuditNs : Nat := 0
  productionUninstrumentedNs : Nat := 0
  productionArgumentsNs : Nat := 0
  productionOutputNs : Nat := 0
  productionStabilityNs : Nat := 0
  productionRollbackNs : Nat := 0
  productionResharingNs : Nat := 0
  productionTotalNs : Nat := 0
  realizationNs : Nat := 0
  rootClosureNs : Nat := 0
  rootTypeCheckNs : Nat := 0
  commitNs : Nat := 0
  realizedProofDagNodes : Nat := 0
  realizedProofRepeatedEdges : Nat := 0
  checkedProofs : Nat := 0
  fingerprintDagNs : Nat := 0
  deriving Inhabited

inductive RecipeDagKind where
  | rule | identity | constant | productProjection
  deriving Inhabited, BEq, Repr

/-- Pointer-free recipe node. IDs are stable bottom-up arena indices. -/
structure RecipeDagNode where
  id : Nat
  rule : Name
  kind : RecipeDagKind
  children : Array Nat
  incomingReferences : Nat
  deriving Inhabited, BEq, Repr

/-- Complete selected recipe graph, including enough information to reconstruct shared edges. -/
structure RecipeDagReport where
  nodes : Array RecipeDagNode
  rootId : Nat
  edgeCount : Nat
  reusedChildReferences : Nat
  deriving Inhabited, BEq, Repr

/-- Pointer-free result permitted to escape the owning `SymM.run`. -/
structure ReflectionReport where
  context : Nat
  scalar : String
  function : String
  point : String
  primal : String
  dualInput : String
  outputType : String
  dependencies : Array Bool
  dependencyKind : String
  selectedSlots : Array Nat
  primalProductType : String
  tangentProductType : String
  projectionShape : String
  compressedPoint : String
  compressedDualInput : String
  restrictedBody : String
  ydy : String := ""
  recipeSummary : String := ""
  /-- Collision-prone diagnostic equality hint, never an identity, cache key, or security token. -/
  recipeFingerprint : Nat := 0
  selectedRecipeDag? : Option RecipeDagReport := none
  productionRejections : String := ""
  productionTimings : String := ""
  stats : Option SharingStats
  deriving Inhabited

def ReflectionReport.empty : ReflectionReport := {
  context := 0
  scalar := ""
  function := ""
  point := ""
  primal := ""
  dualInput := ""
  outputType := ""
  dependencies := #[]
  dependencyKind := ""
  selectedSlots := #[]
  primalProductType := ""
  tangentProductType := ""
  projectionShape := ""
  compressedPoint := ""
  compressedDualInput := ""
  restrictedBody := ""
  stats := none }

structure DomainState where
  contexts : Array ContextLineage := #[]
  sharingChecks : SharingStats := {}
  deriving Inhabited

initialize domainExt : Lean.Meta.Sym.SymExtension DomainState ←
  Lean.Meta.Sym.registerSymExtension (pure {})

def getDomainState : Lean.Meta.Sym.SymM DomainState := domainExt.getState

def modifyDomainState (f : DomainState → DomainState) : Lean.Meta.Sym.SymM Unit :=
  domainExt.modifyState f

private def isSlotPrefix (pre slots : Array FVarId) : Bool :=
  pre.size ≤ slots.size && (Array.range pre.size).all fun i => pre[i]! == slots[i]!

private def localDeclEq : LocalDecl → LocalDecl → Bool
  | .cdecl _ id₁ name₁ type₁ bi₁ kind₁, .cdecl _ id₂ name₂ type₂ bi₂ kind₂ =>
    id₁ == id₂ && name₁ == name₂ && type₁ == type₂ && bi₁ == bi₂ && kind₁ == kind₂
  | .ldecl _ id₁ name₁ type₁ value₁ nondep₁ kind₁,
      .ldecl _ id₂ name₂ type₂ value₂ nondep₂ kind₂ =>
    id₁ == id₂ && name₁ == name₂ && type₁ == type₂ && value₁ == value₂ &&
      nondep₁ == nondep₂ && kind₁ == kind₂
  | _, _ => false

private def contextEq (left right : Array LocalDecl) : Bool :=
  left.size == right.size && (Array.range left.size).all fun i => localDeclEq left[i]! right[i]!

private def contextPrefix (pre full : Array LocalDecl) : Bool :=
  pre.size < full.size && (Array.range pre.size).all fun i => localDeclEq pre[i]! full[i]!

private def validateFVars (label : String) (allowed : FVarIdSet) (expr : Expr) : MetaM Unit := do
  let dangling := expr.find? fun
    | .fvar id => !allowed.contains id
    | _ => false
  if dangling.isSome then
    throwError "fwd_deriv_sym: {label} references an erased or later local declaration"

private def compactContext (lctx : LocalContext) : Lean.Meta.Sym.SymM LocalContext := do
  let mut result := ({} : LocalContext)
  let mut retained : FVarIdSet := {}
  for decl in lctx do
    let type ← Lean.Meta.Sym.shareCommon (← Lean.Meta.Sym.unfoldReducible (← instantiateMVars decl.type))
    if type.hasExprMVar || type.hasLevelMVar then
      throwError "fwd_deriv_sym: unstable local declaration type"
    validateFVars "local declaration type" retained type
    match decl with
    | .cdecl _ fvarId userName _ bi kind =>
      result := result.addDecl (.cdecl result.decls.size fvarId userName type bi kind)
    | .ldecl _ fvarId userName _ value nondep kind =>
      let value ← Lean.Meta.Sym.shareCommon (← Lean.Meta.Sym.unfoldReducible (← instantiateMVars value))
      if value.hasExprMVar || value.hasLevelMVar then
        throwError "fwd_deriv_sym: unstable local declaration value"
      validateFVars "local declaration value" retained value
      result := result.addDecl (.ldecl result.decls.size fvarId userName type value nondep kind)
    retained := retained.insert decl.fvarId
  pure result

/-- Register an actual local context after applying Sym's hole-compacting preprocessing. -/
def registerContext (lctx : LocalContext) : Lean.Meta.Sym.SymM ContextId := do
  let lctx ← compactContext lctx
  let slots := lctx.decls.foldl (init := #[]) fun slots decl? =>
    match decl? with
    | some decl => slots.push decl.fvarId
      | none => slots
  let decls := lctx.decls.foldl (init := #[]) fun result decl? =>
    match decl? with | some decl => result.push decl | none => result
  let state ← getDomainState
  for i in [:state.contexts.size] do
    if contextEq state.contexts[i]!.decls decls then return { index := i }
  let mut parent? : Option ContextId := none
  for i in [:state.contexts.size] do
    let candidate := state.contexts[i]!
    if isSlotPrefix candidate.slots slots && contextPrefix candidate.decls decls then
      if parent?.all fun best => state.contexts[best.index]!.slots.size < candidate.slots.size then
        parent? := some { index := i }
  let maxFVar? := if slots.isEmpty then none else lctx.lastDecl.map (·.fvarId)
  let id := { index := state.contexts.size }
  modifyDomainState fun s => { s with contexts := s.contexts.push { parent?, maxFVar?, slots, decls } }
  pure id

def isAncestor (ancestor descendant : ContextId) : Lean.Meta.Sym.SymM Bool := do
  let state ← getDomainState
  if ancestor.index >= state.contexts.size || descendant.index >= state.contexts.size then return false
  let rec loop (current : ContextId) : Nat → Bool
    | 0 => ancestor == current
    | fuel + 1 =>
      if ancestor == current then true
      else match state.contexts[current.index]!.parent? with
        | some parent => loop parent fuel
        | none => false
  return loop descendant state.contexts.size

def contextSlots? (context : ContextId) : Lean.Meta.Sym.SymM (Option (Array FVarId)) := do
  let state ← getDomainState
  pure (state.contexts[context.index]?.map (·.slots))

/-- Register a child snapshot; registration verifies declaration-prefix ancestry. -/
def registerChildContext (parent : ContextId) (lctx : LocalContext) : Lean.Meta.Sym.SymM ContextId := do
  let child ← registerContext lctx
  unless ← isAncestor parent child do
    throwError "fwd_deriv_sym: child context is not an extension of its declared parent"
  pure child

private def fvarsWithin (slots : Array FVarId) (expr : Expr) : Bool :=
  (collectFVars {} expr).fvarIds.all slots.contains

/-- Check moving a closed recipe root from a child owner into an ancestor snapshot. -/
def checkScopeTranslation (source destination : ContextId) (expr : Expr) :
    Lean.Meta.Sym.SymM (Except String Expr) := do
  unless ← isAncestor destination source do
    return .error "contexts are siblings, forged, or ordered in the wrong direction"
  let some slots ← contextSlots? destination
    | return .error "destination context does not exist"
  if fvarsWithin slots expr then pure (.ok expr)
  else pure (.error "recipe references a child-local or temporary declaration")

end NumLean.Tactic.FwdDerivSym
