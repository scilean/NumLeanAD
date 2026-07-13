import NumLeanAD.Tactic.FwdDerivSym.OutputProgram
import NumLeanAD.Tactic.FwdDerivSym.BackwardRule

namespace NumLean.Tactic.FwdDerivSym.S4a

open Lean Meta

structure ClosedRule where
  name : Name
  context : ContextKey
  pattern : ClosedExpr
  outputProgram : ClosedExpr
  termVarCount : Nat
  universeVarCount : Nat
  typeCheckMask : Array Bool
  deriving Repr

private def isFwdDeriv (e : Expr) : MetaM Bool := do
  let e ← whnf e
  pure (e.getAppFn.constName? == some ``NumLean.HasFwdDeriv && e.getAppArgs.size == 19)

private def hasRecursiveConclusion (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => isFwdDeriv body

private partial def referencedVars : ClosedExpr → Std.HashSet Nat × Std.HashSet Nat
  | .ruleVar id => ({id.index}, {})
  | .sort u => ({}, referencedLevels u)
  | .const _ us => ({}, us.foldl (init := {}) fun s u => s.union (referencedLevels u))
  | .app f a => merge (referencedVars f) (referencedVars a)
  | .lam _ t b _ | .forallE _ t b _ => merge (referencedVars t) (referencedVars b)
  | .letE _ t v b _ => merge (merge (referencedVars t) (referencedVars v)) (referencedVars b)
  | .proj _ _ s => referencedVars s
  | _ => ({}, {})
where
  referencedLevels : ClosedLevel → Std.HashSet Nat
    | .ruleVar id => {id.index}
    | .succ u => referencedLevels u
    | .max u v | .imax u v => (referencedLevels u).union (referencedLevels v)
    | _ => {}
  merge (a b : Std.HashSet Nat × Std.HashSet Nat) := (a.1.union b.1, a.2.union b.2)

private def compileClosedRuleCore (context : ContextKey) (name : Name) : MetaM ClosedRule := do
  let ci ← getConstInfo name
  let (oracle, _) ← Lean.Meta.Sym.mkPatternFromDeclWithKey name fun conclusion => do
    let conclusion ← whnf conclusion
    let args := conclusion.getAppArgs
    unless conclusion.getAppFn.constName? == some ``NumLean.HasFwdDeriv && args.size == 19 do
      throwError "fwd_deriv_sym S4a: {name} is not a forward-derivative rule"
    pure (args[14]!, args[18]!)
  forallTelescope ci.type fun vars conclusion => do
    let conclusion ← whnf conclusion
    let args := conclusion.getAppArgs
    unless args.size == 19 do throwError "fwd_deriv_sym S4a: malformed conclusion"
    for var in vars do
      let decl ← var.fvarId!.getDecl
      let type ← inferType var
      if decl.binderInfo.isInstImplicit then
        throwError "fwd_deriv_sym S4a: instance binders are unsupported"
      if type.getAutoParamTactic?.isSome then
        throwError "fwd_deriv_sym S4a: autoParam binders are unsupported"
      if ← isProp type then throwError "fwd_deriv_sym S4a: proposition binders are unsupported"
      if type.isForall then throwError "fwd_deriv_sym S4a: forall binders are unsupported"
      if ← hasRecursiveConclusion type then
        throwError "fwd_deriv_sym S4a: recursive binders are unsupported"
      unless args[14]!.containsFVar var.fvarId! do
        throwError "fwd_deriv_sym S4a: undetermined binder {decl.userName}"
    let typeCheckMask := oracle.checkTypeMask?.getD (Array.replicate oracle.varTypes.size false)
    if typeCheckMask.any (· == true) then
      throwError "fwd_deriv_sym S4a: deferred pattern-variable type checks are unsupported"
    let pattern ← match closeSymPattern oracle.varTypes.size oracle.levelParams 0 oracle.pattern with
      | .ok p => pure p
      | .error reason => throwError "fwd_deriv_sym S4a: unsupported pattern: {reason}"
    -- A pattern variable applied to bound arguments is a higher-order/Miller pattern.
    let rec hasHigherOrder : ClosedExpr → Bool
      | .app (.ruleVar _) _ => true
      | .app f a => hasHigherOrder f || hasHigherOrder a
      | .lam _ t b _ | .forallE _ t b _ => hasHigherOrder t || hasHigherOrder b
      | .letE _ t v b _ => hasHigherOrder t || hasHigherOrder v || hasHigherOrder b
      | .proj _ _ b => hasHigherOrder b
      | _ => false
    if hasHigherOrder pattern then
      throwError "fwd_deriv_sym S4a: higher-order/Miller patterns are unsupported"
    let rawPattern ← match closeRuleFragment (vars.map (·.fvarId!)) ci.levelParams args[14]! with
      | .ok value => pure value
      | .error reason => throwError "fwd_deriv_sym S4a: unsupported raw pattern: {reason}"
    unless rawPattern == pattern do
      throwError "fwd_deriv_sym S4a: pattern requires eta, zeta/delta, or unsupported Sym normalization"
    let out ← match closeRuleFragment (vars.map (·.fvarId!)) ci.levelParams args[18]! with
      | .ok value => pure value
      | .error reason => throwError "fwd_deriv_sym S4a: unsupported output: {reason}"
    let (patternTerms, patternUniverses) := referencedVars pattern
    let (outputTerms, outputUniverses) := referencedVars out
    unless outputTerms.toList.all patternTerms.contains do
      throwError "fwd_deriv_sym S4a: output references a term variable not covered by the pattern"
    unless outputUniverses.toList.all patternUniverses.contains do
      throwError "fwd_deriv_sym S4a: output references a universe variable not covered by the pattern"
    pure {
      name := name
      context := context
      pattern := pattern
      outputProgram := out
      termVarCount := vars.size
      universeVarCount := ci.levelParams.length
      typeCheckMask := typeCheckMask
    }

/-- Compile the bounded subset transactionally. Sym.Pattern is used only inside this MetaM boundary. -/
def compileClosedRule (context : ContextKey) (name : Name) : MetaM ClosedRule := do
  let saved ← saveState
  try
    let rule ← compileClosedRuleCore context name
    restoreState saved
    pure rule
  catch ex =>
    restoreState saved
    throw ex

end NumLean.Tactic.FwdDerivSym.S4a
