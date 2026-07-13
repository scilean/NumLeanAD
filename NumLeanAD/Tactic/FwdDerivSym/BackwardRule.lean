import NumLeanAD.Tactic.FwdDeriv.Rules
import NumLeanAD.Tactic.FwdDerivSym.Types

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

inductive PremiseKind where
  | data | recursive | forallRecursive | instance | autoParam | proposition
  deriving Inhabited, BEq, Hashable, Repr

inductive PatternDisposition where
  | keyed (head : Name) | fallback (reason : String)
  deriving Inhabited, BEq, Repr

structure BinderPlan where
  name : Name
  binderInfo : BinderInfo
  type : Expr
  dependencies : Array Nat
  kind : PremiseKind
  determinedByConclusion : Bool
  deriving Inhabited

structure ProductionEligibility where
  flatEligible : Bool
  recursiveEligible : Bool
  unresolvedFlatBinders : Array Nat
  recursiveBinders : Array Nat
  recursiveOutputData : Array Nat
  forallRecursiveBinders : Array Nat
  universeDimensions : Nat
  deriving Inhabited, Repr

/-- Sound pre-unification facts about a direct lambda-body application. -/
structure ProductionShapeGuard where
  head : Name
  arity : Nat
  independentArgs : Array Nat
  deriving Inhabited, Repr

/-- Closed, environment-stable rule data. `pattern` is deliberately only a coarse S3 key. -/
structure BackwardRule where
  name : Name
  priority : Nat
  order : Nat
  universeParams : List Name
  theoremTemplate : Expr
  conclusionTemplate : Expr
  binders : Array BinderPlan
  generatedOutputBinder : Nat
  outputErasedConclusion : Expr
  productionPattern : Lean.Meta.Sym.Pattern
  productionEligibility : ProductionEligibility
  productionShapeGuard? : Option ProductionShapeGuard
  pattern : Lean.Meta.Sym.Pattern
  patternDisposition : PatternDisposition
  arity : Nat
  deriving Inhabited

structure RuleDiagnostic where
  name : Name
  priority : Nat
  order : Nat
  universeParams : List Name
  binders : Array (Name × BinderInfo × Array Nat × PremiseKind × Bool)
  generatedOutputBinder : Nat
  patternDisposition : PatternDisposition
  arity : Nat
  productionEligibility : ProductionEligibility
  productionShapeGuard? : Option ProductionShapeGuard
  deriving Inhabited, Repr

def BackwardRule.diagnostic (rule : BackwardRule) : RuleDiagnostic := {
  name := rule.name
  priority := rule.priority
  order := rule.order
  universeParams := rule.universeParams
  binders := rule.binders.map fun b =>
    (b.name, b.binderInfo, b.dependencies, b.kind, b.determinedByConclusion)
  generatedOutputBinder := rule.generatedOutputBinder
  patternDisposition := rule.patternDisposition
  arity := rule.arity
  productionEligibility := rule.productionEligibility
  productionShapeGuard? := rule.productionShapeGuard?
}

private def isFwdDeriv (e : Expr) : MetaM Bool := do
  let e ← whnf e
  pure (e.getAppFn.constName? == some ``NumLean.HasFwdDeriv && e.getAppArgs.size == 19)

private def isForallFwdDeriv (e : Expr) : MetaM Bool :=
  forallTelescope e fun _ body => isFwdDeriv body

private def dependencies (type : Expr) (locals : Array Expr) : Array Nat :=
  (Array.range locals.size).filter fun i => type.containsFVar locals[i]!.fvarId!

partial def coarseHead? : Expr → Option Name
  | .lam _ _ body _ => coarseHead? body
  | .letE _ _ value body _ => coarseHead? (body.instantiate1 value)
  | e => e.getAppFn.constName?

/-- Zeta-normalization used by both compiled patterns and production targets.
The conclusion output is deliberately excluded so output-program lets remain shared. -/
partial def normalizeMatchRoot : Expr → Expr
  | .letE _ _ value body _ => normalizeMatchRoot (body.instantiate1 value)
  | .app f a => .app (normalizeMatchRoot f) (normalizeMatchRoot a)
  | .lam n t b bi => .lam n (normalizeMatchRoot t) (normalizeMatchRoot b) bi
  | .forallE n t b bi => .forallE n (normalizeMatchRoot t) (normalizeMatchRoot b) bi
  | .proj n i b => .proj n i (normalizeMatchRoot b)
  | .mdata _ b => normalizeMatchRoot b
  | e => e

def normalizeProductionConclusion (conclusion : Expr) : Expr :=
  let args := conclusion.getAppArgs
  if conclusion.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 then
    mkAppN conclusion.getAppFn <| args.mapIdx fun i arg =>
      if i == 18 then arg else normalizeMatchRoot arg
  else normalizeMatchRoot conclusion

private def classify (type : Expr) (bi : BinderInfo) : MetaM PremiseKind := do
  if ← isFwdDeriv type then return .recursive
  if type.isForall && (← isForallFwdDeriv type) then return .forallRecursive
  if bi.isInstImplicit then return .instance
  if type.getAutoParamTactic?.isSome then return .autoParam
  if ← isProp type then return .proposition
  return .data

def compileRule (info : NumLean.Tactic.FwdDeriv.TheoremInfo) : MetaM BackwardRule := do
  let ci ← getConstInfo info.name
  let levels := ci.levelParams.map Level.param
  let theoremTemplate := mkConst info.name levels
  let pattern ← Lean.Meta.Sym.mkPatternFromDeclWithKey info.name fun conclusion => do
    let conclusion ← whnf conclusion
    let args := conclusion.getAppArgs
    unless conclusion.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 do
      throwError "fwd_deriv_sym: stale registration {info.name}"
    pure (normalizeMatchRoot args[14]!, ())
  let (pattern, _) := pattern
  let productionPattern ← Lean.Meta.Sym.mkPatternFromDeclWithKey info.name fun conclusion => do
    let conclusion ← whnf conclusion
    let args := conclusion.getAppArgs
    unless conclusion.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 do
      throwError "fwd_deriv_sym: stale registration {info.name}"
    pure (normalizeProductionConclusion conclusion, ())
  let (productionPattern, _) := productionPattern
  forallTelescope ci.type fun locals conclusion => do
    let conclusion ← whnf conclusion
    let args := conclusion.getAppArgs
    unless locals.size == info.numBinders && args.size == 19 do
      throwError "fwd_deriv_sym: stale binder metadata for {info.name}"
    let outputType ← inferType args[18]!
    withLocalDeclD `generatedOutput outputType fun outputFVar => do
      let erasedOpen := mkAppN conclusion.getAppFn (args.set! 18 outputFVar)
      let erased ← mkForallFVars (locals.push outputFVar) erasedOpen
      let conclusionTemplate ← mkForallFVars locals conclusion
      let fixedExpr := mkAppN conclusion.getAppFn (args.set! 18 outputFVar)
      let mut binders := #[]
      for h : i in [:locals.size] do
        let binder := locals[i]
        let type ← inferType binder
        let decl ← binder.fvarId!.getDecl
        let fixed := fixedExpr.containsFVar binder.fvarId!
        binders := binders.push {
          name := decl.userName
          binderInfo := decl.binderInfo
          type := ← mkForallFVars locals[:i] type
          dependencies := dependencies type locals[:i]
          kind := ← classify type decl.binderInfo
          determinedByConclusion := fixed
        }
      let fn := args[14]!
      let productionShapeGuard? ← match normalizeMatchRoot fn with
        | .lam _ _ body _ =>
          match body.getAppFn.constName? with
          | some head =>
            let bodyArgs := body.getAppArgs
            let ci ← getConstInfo head
            let rec binderData : Expr → Array (BinderInfo × Expr) → Array (BinderInfo × Expr)
              | .forallE _ type rest bi, data => binderData rest (data.push (bi, type))
              | _, data => data
            let data := binderData ci.type #[]
            let independentArgs := (Array.range bodyArgs.size).filter fun i =>
              data[i]?.any fun entry => entry.1.isExplicit && !entry.2.isSort &&
                !bodyArgs[i]!.hasLooseBVars
            if independentArgs.isEmpty then pure none else pure (some {
              head, arity := bodyArgs.size, independentArgs })
          | none => pure none
        | _ => pure none
      let patternDisposition := match coarseHead? fn with
        | some head => .keyed head
        | none => .fallback "function pattern has no constant head after lambda/let traversal"
      let recursiveBinders := (Array.range binders.size).filter fun i =>
        !binders[i]!.determinedByConclusion && binders[i]!.kind == .recursive
      let forallRecursiveBinders := (Array.range binders.size).filter fun i =>
        !binders[i]!.determinedByConclusion && binders[i]!.kind == .forallRecursive
      let mut recursiveOutputData := #[]
      for i in [:binders.size] do
        if !binders[i]!.determinedByConclusion && binders[i]!.kind == .data then
          for j in [i + 1:binders.size] do
            if binders[j]!.kind == .recursive then
              let premiseType ← whnf (← inferType locals[j]!)
              let premiseArgs := premiseType.getAppArgs
              if premiseArgs.size == 19 && premiseArgs[18]!.containsFVar locals[i]!.fvarId! then
                recursiveOutputData := recursiveOutputData.push i
                break
      let unresolvedFlatBinders := (Array.range binders.size).filter fun i =>
        !binders[i]!.determinedByConclusion && binders[i]!.kind != .instance &&
          binders[i]!.kind != .recursive && binders[i]!.kind != .forallRecursive &&
          !recursiveOutputData.contains i
      let productionEligibility : ProductionEligibility := {
        flatEligible := unresolvedFlatBinders.isEmpty && recursiveBinders.isEmpty &&
          forallRecursiveBinders.isEmpty
        recursiveEligible := unresolvedFlatBinders.isEmpty && forallRecursiveBinders.isEmpty
        unresolvedFlatBinders := unresolvedFlatBinders
        recursiveBinders := recursiveBinders
        recursiveOutputData := recursiveOutputData
        forallRecursiveBinders := forallRecursiveBinders
        universeDimensions := productionPattern.levelParams.length }
      pure {
        name := info.name, priority := info.priority, order := info.order
        universeParams := ci.levelParams
        theoremTemplate, conclusionTemplate, binders, generatedOutputBinder := locals.size
        outputErasedConclusion := erased, productionPattern, productionEligibility,
        productionShapeGuard?, pattern
        patternDisposition, arity := fn.getAppNumArgs
      }

end NumLean.Tactic.FwdDerivSym
