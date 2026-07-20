import NumLeanAD.Tactic.FwdDerivSym.BackwardRule
import NumLeanAD.AD.ProductProjection

namespace NumLean.Tactic.FwdDerivSym

open Lean Meta

private structure RuleSchemaFingerprint where
  name : Name
  priority : Nat
  order : Nat
  theoremTemplate : Expr
  conclusionTemplate : Expr
  outputSchema : Expr
  binders : Array (BinderInfo × PremiseKind × Array Nat × Bool × Expr)
  deriving BEq, Hashable

private structure StructuralSchemaFingerprint where
  kind : Name
  rule : Name
  theoremType : Expr
  payloadFields : Array Name
  deriving BEq, Hashable

structure CompiledRules where
  rules : Array BackwardRule
  structuralRules : Array BackwardRule
  byHead : Std.HashMap Name (Array Nat)
  fallback : Array Nat
  fingerprint : UInt64
  deriving Inhabited

private def compileAll
    (infos : Array NumLean.Tactic.FwdDeriv.TheoremInfo) : MetaM CompiledRules := do
  let saved ← saveState
  try
    let mut rules := #[]
    let mut byHead : Std.HashMap Name (Array Nat) := {}
    let mut fallback := #[]
    for info in infos do
      let rule ← try compileRule info catch ex =>
        throwError "fwd_deriv_sym: failed to compile rule {info.name}: {ex.toMessageData}"
      let i := rules.size
      rules := rules.push rule
      match rule.patternDisposition with
      | .keyed head => byHead := byHead.insert head ((byHead[head]?).getD #[] |>.push i)
      | .fallback _ => fallback := fallback.push i
    let mut structuralRules := #[]
    for name in #[``NumLean.hasFwdDeriv_id, ``NumLean.hasFwdDeriv_const,
        ``NumLean.hasFwdDeriv_let] do
      let ci ← getConstInfo name
      let numBinders ← forallTelescope ci.type fun xs _ => pure xs.size
      structuralRules := structuralRules.push (← compileRule {
        name := name, priority := 0, order := structuralRules.size, numBinders := numBinders })
    let schemas := (rules ++ structuralRules).map fun rule => ({
      name := rule.name, priority := rule.priority, order := rule.order
      theoremTemplate := rule.theoremTemplate
      conclusionTemplate := rule.conclusionTemplate
      outputSchema := rule.outputErasedConclusion
      binders := rule.binders.map fun binder =>
        (binder.binderInfo, binder.kind, binder.dependencies,
          binder.determinedByConclusion, binder.type) } : RuleSchemaFingerprint)
    let projectionInfo ← getConstInfo ``NumLean.hasFwdDeriv_productProjection_compatibleSource
    let structuralSchemas : Array StructuralSchemaFingerprint := #[{
      kind := `productProjection
      rule := ``NumLean.hasFwdDeriv_productProjection_compatibleSource
      theoremType := projectionInfo.type
      payloadFields := #[`scalar, `projection, `compressedX, `restrictedFn, `parentFn,
        `parentX, `parentY, `parentXdx, `descriptor, `child] }]
    let fingerprint := mixHash (hash schemas) (hash structuralSchemas)
    restoreState saved
    pure { rules, structuralRules, byHead, fallback, fingerprint }
  catch ex =>
    restoreState saved
    throw ex

/-- Compile the current environment's registrations for one owning pipeline run. -/
def getCompiledRules : MetaM CompiledRules := do
  compileAll (NumLean.Tactic.FwdDeriv.registeredTheorems (← getEnv))

/-- Coarse, ordered candidate retrieval only; S3 intentionally performs no matching. -/
def coarseCandidates (db : CompiledRules) (head? : Option Name) : Array BackwardRule :=
  let selected := match head? with
    | some head => (db.byHead[head]?).getD #[] ++ db.fallback
    | none => db.fallback
  let selected := Id.run do
    let mut mask := Array.replicate db.rules.size false
    for i in selected do
      if h : i < mask.size then mask := mask.set i true
    return mask
  (Array.range db.rules.size).filterMap fun i =>
    if selected[i]! then some db.rules[i]! else none

end NumLean.Tactic.FwdDerivSym
