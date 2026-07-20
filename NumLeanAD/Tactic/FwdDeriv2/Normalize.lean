import NumLeanAD.Tactic.FwdDeriv2.Types
import Lean.Meta.Tactic.Lets

meta section

namespace NumLean.Tactic.FwdDeriv2

open Lean Meta

/- Definitional output normalization adapted from SciLean's `data_synth`. It lifts retained lets,
splits product-valued lets, and reduces product projections without zeta-expanding shared values. -/
mutual

private partial def normalizeOutputCoreCached (cache : IO.Ref (ExprMap Expr))
    (expr : Expr) : MetaM Expr := do
  if let some result := (← cache.get).get? expr then return result
  let result ← normalizeOutputCoreStep cache expr
  cache.modify (·.insert expr result)
  pure result

private partial def normalizeOutputCoreStep (cache : IO.Ref (ExprMap Expr))
    (expr : Expr) : MetaM Expr := Core.withIncRecDepth do
  match expr.headBeta with
  | .letE name type value body nonDep =>
    match value.headBeta with
    | .letE innerName innerType innerValue innerBody innerNonDep =>
      let body := body.liftLooseBVars 1 1
      normalizeOutputCoreCached cache <| .letE innerName innerType innerValue
        (.letE name (type.liftLooseBVars 0 1) innerBody body nonDep) innerNonDep
    | .app (.app (.app (.app (.const ``Prod.mk [u, v]) leftType) rightType) left) right =>
      let body := body.liftLooseBVars 1 2
      let body := body.instantiate1
        (mkAppN (.const ``Prod.mk [u, v]) #[leftType, rightType, .bvar 1, .bvar 0])
      normalizeOutputCoreCached cache <|
        .letE (name.appendAfter "₁") leftType left
          (.letE (name.appendAfter "₂") (rightType.liftLooseBVars 0 1)
            (right.liftLooseBVars 0 1) body nonDep) nonDep
    | (.lam ..) =>
      normalizeOutputCoreCached cache <| body.instantiate1 value
    | .app (.lam _ _ betaBody _) argument =>
      normalizeOutputCoreCached cache <| .letE name type (betaBody.instantiate1 argument) body nonDep
    | value =>
      let normalizedValue ← normalizeOutputCoreCached cache value
      if value == normalizedValue then
        let normalizedBody ← normalizeOutputCoreCached cache body
        if normalizedBody.hasLooseBVar 0 then
          pure <| .letE name type normalizedValue normalizedBody nonDep
        else
          pure <| normalizedBody.lowerLooseBVars 1 1
      else
        normalizeOutputCoreCached cache <| .letE name type normalizedValue body nonDep
  | .proj ``Prod 0 pair =>
    match ← normalizeOutputCoreCached cache pair with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) left) _ => pure left
    | .letE name type value body nonDep =>
      normalizeOutputCoreCached cache <| .letE name type value (.proj ``Prod 0 body) nonDep
    | pair => pure <| .proj ``Prod 0 pair
  | .proj ``Prod 1 pair =>
    match ← normalizeOutputCoreCached cache pair with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) _) right => pure right
    | .letE name type value body nonDep =>
      normalizeOutputCoreCached cache <| .letE name type value (.proj ``Prod 1 body) nonDep
    | pair => pure <| .proj ``Prod 1 pair
  | .app (.app (.app (.const ``Prod.fst level) leftType) rightType) pair =>
    match ← normalizeOutputCoreCached cache pair with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) left) _ => pure left
    | .letE name type value body nonDep =>
      normalizeOutputCoreCached cache <| .letE name type value
        (mkAppN (.const ``Prod.fst level) #[leftType, rightType, body]) nonDep
    | pair => pure <| mkAppN (.const ``Prod.fst level) #[leftType, rightType, pair]
  | .app (.app (.app (.const ``Prod.snd level) leftType) rightType) pair =>
    match ← normalizeOutputCoreCached cache pair with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) _) right => pure right
    | .letE name type value body nonDep =>
      normalizeOutputCoreCached cache <| .letE name type value
        (mkAppN (.const ``Prod.snd level) #[leftType, rightType, body]) nonDep
    | pair => pure <| mkAppN (.const ``Prod.snd level) #[leftType, rightType, pair]
  | .app fn argument =>
    let normalizedFn ← normalizeOutputCoreCached cache fn
    let normalizedArgument ← normalizeOutputCoreCached cache argument
    if fn == normalizedFn && argument == normalizedArgument then
      pure <| .app fn argument
    else
      match normalizedFn, normalizedArgument with
      | .letE name type value body nonDep, argument =>
        normalizeOutputCoreCached cache <| .letE name type value
          (.app body (argument.liftLooseBVars 0 1)) nonDep
      | fn, .letE name type value body nonDep =>
        normalizeOutputCoreCached cache <| .letE name type value
          (.app (fn.liftLooseBVars 0 1) body) nonDep
      | fn, argument => normalizeOutputCoreCached cache <| .app fn argument
  | .lam name type body binderInfo =>
    pure <| .lam name type (← normalizeOutputCoreCached cache body) binderInfo
  | .mdata data body =>
    pure <| .mdata data (← normalizeOutputCoreCached cache body)
  | expr => pure expr

end


private def normalizeOutputCore (cache : IO.Ref (ExprMap Expr)) (expr : Expr) : MetaM Expr := do
  normalizeOutputCoreCached cache expr

private def explicitAppArguments (cache : IO.Ref (ExprMap (Array Expr)))
    (expr : Expr) : MetaM (Array Expr) := do
  if let some result := (← cache.get).get? expr then return result
  let result ← do
    let mut type ← inferType expr.getAppFn
    let mut explicit := #[]
    for argument in expr.getAppArgs do
      let .forallE _ _ body binderInfo ← whnf type | return expr.getAppArgs
      if binderInfo.isExplicit then explicit := explicit.push argument
      type := body.instantiate1 argument
    pure explicit
  cache.modify (·.insert expr result)
  pure result

private partial def collectProperValues (cache : IO.Ref (ExprMap (Array Expr)))
    (root : Expr) : MetaM (Array Expr) := do
  let rec visit (expr : Expr) (isRoot : Bool) (seen : ExprSet) (result : Array Expr) :
      MetaM (ExprSet × Array Expr) := do
    if seen.contains expr then return (seen, result)
    let mut seen := seen.insert expr
    let mut result := result
    if expr.isApp then
      for argument in ← explicitAppArguments cache expr do
        (seen, result) ← visit argument false seen result
      if !isRoot then
        let type ← whnf (← inferType expr)
        if !type.isForall && !type.isSort && !(← isProp type) then
          result := result.push expr
    pure (seen, result)
  return (← visit root true {} #[]).2

private partial def cseKey (keyCache : IO.Ref (ExprMap Expr)) (expr : Expr) : MetaM Expr := do
  if let some key := (← keyCache.get).get? expr then return key
  let key ← match expr.consumeMData with
    | .fvar id =>
      match (← id.getDecl).value? with
      | some value => cseKey keyCache value
      | none => pure expr
    | .app .. =>
      let arguments := expr.getAppArgs
      let mut key := expr.getAppFn
      for i in [arguments.size - min arguments.size 2:arguments.size] do
        key := mkApp key (← cseKey keyCache arguments[i]!)
      pure key
    | expr => pure expr
  keyCache.modify (·.insert expr key)
  pure key

private structure SeenValues where
  exact : ExprMap Expr := {}
  surface : ExprMap (Array (Expr × Expr)) := {}

private def SeenValues.insert (keyCache : IO.Ref (ExprMap Expr))
    (seen : SeenValues) (value replacement : Expr) :
    MetaM SeenValues := do
  let key ← cseKey keyCache value
  pure {
    exact := seen.exact.insert value replacement
    surface := seen.surface.insert key ((seen.surface.get? key).getD #[] |>.push (value, replacement)) }

private def SeenValues.get? (keyCache : IO.Ref (ExprMap Expr))
    (seen : SeenValues) (expr : Expr) (useDefEq : Bool) :
    MetaM (Option Expr) := do
  if let some replacement := seen.exact.get? expr then return some replacement
  unless useDefEq do return none
  let key ← cseKey keyCache expr
  let some candidates := seen.surface.get? key | return none
  for (value, replacement) in candidates.reverse do
    let saved ← saveState
    let equal ← isDefEq expr value
    saved.restore
    if equal then return some replacement
  pure none

private partial def bindValues (values : Array Expr) (index : Nat) (body : Expr)
    (seen : SeenValues) (argumentCache : IO.Ref (ExprMap (Array Expr)))
    (keyCache : IO.Ref (ExprMap Expr)) (useDefEq : Bool) : MetaM Expr := do
  if index >= values.size then return body
  let value := values[index]!
  if let some existing ← seen.get? keyCache value useDefEq then
    return ← bindValues values (index + 1) (body.replace fun e =>
      if e == value then some existing else none) seen argumentCache keyCache useDefEq
  let type ← inferType value
  withLetDecl `y type value fun letVar => do
    let body := body.replace fun e => if e == value then some letVar else none
    let seen ← seen.insert keyCache value letVar
    let body ← bindValues values (index + 1) body seen argumentCache keyCache useDefEq
    let bound ← mkLetFVars #[letVar] body (usedLetOnly := true)
      (generalizeNondepLet := false)
    match bound with
    | .letE name type value body _ => pure <| .letE name type value body true
    | _ => pure bound

private partial def deduplicateLets (cache : IO.Ref (ExprMap (Array Expr)))
    (keyCache : IO.Ref (ExprMap Expr)) (expr : Expr) (useDefEq : Bool)
    (seen : SeenValues := {}) : MetaM Expr :=
    Core.withIncRecDepth do
  if let some existing ← seen.get? keyCache expr useDefEq then return existing
  match expr with
  | .letE name type value body _ =>
    let value ← deduplicateLets cache keyCache value useDefEq seen
    if let some existing ← seen.get? keyCache value useDefEq then
      deduplicateLets cache keyCache (body.instantiate1 existing) useDefEq seen
    else
      withLetDecl name type value fun letVar => do
        -- The recursive seen lookup replaces repeats without rescanning the whole body here.
        let body := body.instantiate1 letVar
        let seen ← seen.insert keyCache value letVar
        let seen ← seen.insert keyCache letVar letVar
        let body ← deduplicateLets cache keyCache body useDefEq seen
        let bound ← mkLetFVars #[letVar] body (usedLetOnly := true)
          (generalizeNondepLet := false)
        match bound with
        | .letE name type value body _ => pure <| .letE name type value body true
        | _ => pure bound
  | .app fn argument =>
    let args := expr.getAppArgs
    match expr.getAppFn.constName? with
    | some ``Prod.mk =>
      let primal ← deduplicateLets cache keyCache args[args.size - 2]! useDefEq seen
      let tangent ← deduplicateLets cache keyCache args[args.size - 1]! useDefEq seen
      let pair ← mkAppM ``Prod.mk #[primal, tangent]
      bindValues (← collectProperValues cache primal) 0 pair seen cache keyCache useDefEq
    | _ =>
      let fn ← deduplicateLets cache keyCache fn useDefEq seen
      let argument ← deduplicateLets cache keyCache argument useDefEq seen
      pure <| .app fn argument
  | .proj typeName index value =>
    pure <| .proj typeName index (← deduplicateLets cache keyCache value useDefEq seen)
  | .mdata data body =>
    pure <| .mdata data (← deduplicateLets cache keyCache body useDefEq seen)
  | expr => pure expr

structure NormalizationStatistics where
  initialCoreNs : Nat := 0
  dsimpNs : Nat := 0
  secondCoreNs : Nat := 0
  liftLetsNs : Nat := 0
  firstDedupNs : Nat := 0

private def timed (profile : Bool) (action : MetaM α) : MetaM (α × Nat) := do
  if !profile then return (← action, 0)
  let start ← IO.monoNanosNow
  let result ← action
  pure (result, (← IO.monoNanosNow) - start)

def normalizeOutputWithStatistics (coreCache : IO.Ref (ExprMap Expr))
    (argumentCache : IO.Ref (ExprMap (Array Expr))) (cseKeyCache : IO.Ref (ExprMap Expr))
    (expr : Expr) (profile : Bool) (useDefEqCse : Bool := true) :
    MetaM (Expr × NormalizationStatistics) := do
  let (expr, initialCoreNs) ← timed profile (normalizeOutputCore coreCache expr)
  let context ← Simp.mkContext
    (config := { zeta := false, zetaUnused := false, zetaDelta := false, letToHave := true })
    (simpTheorems := {})
    (congrTheorems := ← getSimpCongrTheorems)
  let ((expr, _), dsimpNs) ← timed profile (dsimp expr context)
  let (expr, secondCoreNs) ← timed profile (normalizeOutputCore coreCache expr)
  let (expr, liftLetsNs) ← timed profile (Meta.liftLets expr)
  let (expr, firstDedupNs) ← timed profile
    (deduplicateLets argumentCache cseKeyCache expr useDefEqCse)
  let statistics : NormalizationStatistics := {
    initialCoreNs, dsimpNs, secondCoreNs, liftLetsNs, firstDedupNs }
  pure (expr, statistics)

def normalizeOutput (expr : Expr) : MetaM Expr := do
  let coreCache ← IO.mkRef ({} : ExprMap Expr)
  let argumentCache ← IO.mkRef ({} : ExprMap (Array Expr))
  let cseKeyCache ← IO.mkRef ({} : ExprMap Expr)
  Prod.fst <$> normalizeOutputWithStatistics coreCache argumentCache cseKeyCache expr false

end NumLean.Tactic.FwdDeriv2
