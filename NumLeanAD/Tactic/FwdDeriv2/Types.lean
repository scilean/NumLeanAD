import Lean.Elab.Tactic.Config
import Mathlib.Lean.Meta.RefinedDiscrTree
import NumLeanAD.Tactic.FwdDeriv.Rules

meta section

namespace NumLean.Tactic.FwdDeriv2

open Lean Meta

/-- An expression together with the local context in which its symbolic variables live. -/
structure FunctionData where
  ctx : LocalContext
  insts : LocalInstances
  vars : Array Expr
  e : Expr

protected def FunctionData.withLCtx (data : FunctionData) (action : MetaM α) : MetaM α :=
  withLCtx data.ctx data.insts action

private def nestedProdType (types : Array Expr) : MetaM Expr := do
  let some last := types.back? | throwError "fwd_deriv2: an empty differentiation context has no domain"
  let mut result := last
  for type in types.pop.reverse do
    result ← mkAppM ``Prod #[type, result]
  pure result

private def projectNested (root : Expr) (size index : Nat) : MetaM Expr := do
  let mut value := root
  for _ in [:index] do value ← mkAppM ``Prod.snd #[value]
  if index + 1 < size then mkAppM ``Prod.fst #[value] else pure value

private def directProdProjection? (var body : Expr) : MetaM (Option Expr) := do
  let index? := match body.consumeMData with
    | .proj ``Prod index source => if source == var then some index else none
    | body =>
      if body.getAppArgs.back? != some var then none
      else if body.getAppFn.isConstOf ``Prod.fst then some 0
      else if body.getAppFn.isConstOf ``Prod.snd then some 1
      else none
  let some index := index? | return none
  let sourceType ← whnf (← inferType var)
  let .app (.app (.const ``Prod levels) leftType) rightType := sourceType | return none
  let projection := if index == 0 then ``Prod.fst else ``Prod.snd
  pure <| some <| mkAppN (.const projection levels) #[leftType, rightType]

/-- Rebuild the unary function represented by `vars` and `e` without substituting a concrete point. -/
def FunctionData.toExpr (data : FunctionData) : MetaM Expr := data.withLCtx do
  if data.vars.size == 1 then
    if let some projection ← directProdProjection? data.vars[0]! data.e then return projection
    return ← mkLambdaFVars data.vars data.e
  let types ← data.vars.mapM inferType
  let domain ← nestedProdType types
  withLocalDeclD `x domain fun x => do
    let mut projections := #[]
    for i in [:data.vars.size] do
      projections := projections.push (← projectNested x data.vars.size i)
    let body := data.e.replace fun subterm =>
      data.vars.findIdx? (· == subterm) |>.map (projections[·]!)
    mkLambdaFVars #[x] body

/-- Beta-reduce a unary function at a symbolic input while preserving an exposed leading let. -/
private partial def reduceHeadBeta (expr : Expr) : Expr :=
  let reduced := expr.headBeta
  if reduced == expr then expr else reduceHeadBeta reduced

partial def functionBody (f x : Expr) : MetaM Expr := do
  let body := reduceHeadBeta (mkApp f x)
  unless body.getAppFn.isConstOf ``Prod.fst || body.getAppFn.isConstOf ``Prod.snd || body.isProj do
    return body
  let reduced := (← whnf body).headBeta
  if reduced == body then pure body else functionBody (mkLambda `x BinderInfo.default (← inferType x) reduced) x

/-- A derivative request independent of its generated output. `parameters` are all relation arguments
before the final `(function, input, output)` triple. -/
structure DerivInput where
  derivName : Name
  relationHead : Expr
  parameters : Array Expr
  field : Expr
  funData : FunctionData
  xdx : Expr

structure Candidate where
  output : Expr
  target : Expr

structure DerivResult where
  output : Expr
  proof : Expr

structure ParsedRelation where
  input : DerivInput
  output : Expr

/-- Decompose a derivative relation once into a structured recursive input. Derivative relations are
required to end in `(function, input, output)`; preceding arguments remain opaque relation metadata. -/
def ParsedRelation.ofExpr? (target : Expr) : MetaM (Option ParsedRelation) := do
  let target ← whnf target
  let some derivName := target.getAppFn.constName? | return none
  let args := target.getAppArgs
  if args.size < 3 then return none
  let functionIndex := args.size - 3
  let inputIndex := args.size - 2
  let outputIndex := args.size - 1
  let f := args[functionIndex]!
  let fType ← whnf (← inferType f)
  let .forallE name sourceType _ binderInfo := fType | return none
  withLocalDecl name binderInfo sourceType fun x => do
    let e ← functionBody f x
    let data : FunctionData := {
      ctx := ← getLCtx
      insts := ← getLocalInstances
      vars := #[x]
      e }
    pure <| some {
      input := {
        derivName
        relationHead := target.getAppFn
        parameters := args.extract 0 functionIndex
        field := args[0]!
        funData := data
        xdx := args[inputIndex]! }
      output := args[outputIndex]! }

def DerivInput.toFunction (input : DerivInput) : MetaM Expr :=
  input.funData.toExpr

/-- A closed relation prefix used to memoize repeated derivative requests in the same search. -/
def DerivInput.cacheKey (input : DerivInput) : MetaM Expr := input.funData.withLCtx do
  let f ← input.toFunction
  instantiateMVars <| mkAppN input.relationHead (input.parameters ++ #[f, input.xdx])

/-- Construct the exact relation statement using the already elaborated relation metadata. -/
def DerivInput.statement (input : DerivInput) (output : Expr) : MetaM Expr := do
  let f ← input.toFunction
  pure <| mkAppN input.relationHead (input.parameters ++ #[f, input.xdx, output])

def DerivInput.freshCandidate (input : DerivInput) : MetaM Candidate := do
  let f ← input.toFunction
  let relation := mkAppN input.relationHead (input.parameters ++ #[f, input.xdx])
  let type ← inferType relation
  let (outputs, _, _) ← forallMetaBoundedTelescope type 1
  unless outputs.size == 1 do
    throwError "fwd_deriv2: derivative relation does not have one final output argument"
  let output := outputs[0]!
  pure { output, target := mkApp relation output }

/-- Compute the discrimination-tree query from `f ?x`, never from the concrete point `xdx.1`. -/
def DerivInput.keyBody (input : DerivInput) : MetaM Expr := input.funData.withLCtx do
  let f ← input.toFunction
  let .forallE _ sourceType _ _ ← whnf (← inferType f)
    | throwError "fwd_deriv2: differentiated function is not unary"
  let x ← mkFreshExprMVar (some sourceType) .natural `x
  functionBody f x

structure RelationRules where
  tree : RefinedDiscrTree Name := {}

structure RuleDatabase where
  relations : Std.HashMap Name RelationRules := {}
  rules : Std.HashMap Name NumLean.Tactic.FwdDeriv.TheoremInfo := {}

structure Config where
  maxDepth : Nat := 100
  maxSteps : Nat := 10000
  transparency : TransparencyMode := .reducible
  /-- Collect and report aggregate phase timings and search counters. -/
  profile : Bool := false
deriving Inhabited, BEq, Repr

structure Context where
  config : Config := {}
  database : RuleDatabase := {}
  discharger : Expr → MetaM (Option Expr) := fun _ => pure none
  normalizationCoreCache : IO.Ref (ExprMap Expr)
  normalizationArgumentCache : IO.Ref (ExprMap (Array Expr))
  normalizationCseKeyCache : IO.Ref (ExprMap Expr)
  normalizationResultCache : IO.Ref (ExprMap Simp.Result)

structure Statistics where
  goalsEntered : Nat := 0
  candidatesAttempted : Nat := 0
  cacheHits : Nat := 0
  normalizationCacheHits : Nat := 0
  stepsUsed : Nat := 0
  maxDepth : Nat := 0
  phaseNs : Std.HashMap Name Nat := {}
  phaseCalls : Std.HashMap Name Nat := {}
deriving Inhabited

structure State where
  depth : Nat := 0
  steps : Nat := 0
  relationTrees : Std.HashMap Name RelationRules := {}
  results : ExprMap DerivResult := {}
  statistics : Statistics := {}

abbrev DerivM := ReaderT Context <| StateT State MetaM

def modifyStatistics (update : Statistics → Statistics) : DerivM Unit :=
  modify fun state => { state with statistics := update state.statistics }

def recordPhaseMeasurement (phase : Name) (elapsed : Nat) : DerivM Unit :=
  modifyStatistics fun statistics => { statistics with
    phaseNs := statistics.phaseNs.insert phase
      ((statistics.phaseNs.get? phase).getD 0 + elapsed)
    phaseCalls := statistics.phaseCalls.insert phase
      ((statistics.phaseCalls.get? phase).getD 0 + 1) }

/-- Time an aggregate phase. Profiling disabled means no clock reads and no statistics updates. -/
def withPhaseTiming (phase : Name) (action : DerivM α) : DerivM α := do
  unless (← read).config.profile do return ← action
  let start ← IO.monoNanosNow
  let traced := withTraceNode (`FwdDeriv2 ++ phase) (fun _ => pure m!"{phase}") action
  try
    let result ← traced
    let elapsed := (← IO.monoNanosNow) - start
    recordPhaseMeasurement phase elapsed
    pure result
  catch ex =>
    let elapsed := (← IO.monoNanosNow) - start
    recordPhaseMeasurement phase elapsed
    throw ex

/-- Run recursive search in the symbolic function's own context without rebuilding a relation goal. -/
protected def FunctionData.withDerivContext (data : FunctionData) (action : DerivM α) : DerivM α :=
  fun context state => data.withLCtx (action context state)

end NumLean.Tactic.FwdDeriv2
