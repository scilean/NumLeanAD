import NumLeanAD.Tactic.FwdDerivSym.ClosedIR

namespace NumLean.Tactic.FwdDerivSym.S4a

private def assignTerm (id : RuleVarId) (value : ClosedExpr) (depth : Nat)
    (a : Assignment) : Option Assignment := do
  guard (wellScoped depth value)
  let current ← a.terms[id.index]?
  match current with
  | some old =>
    let translated ← (translateScope old.sourceDepth depth old.expr).toOption
    guard (translated == value)
    pure a
  | none => pure { a with terms := a.terms.set! id.index (some { expr := value, sourceDepth := depth }) }

private def assignLevel (id : UniverseVarId) (value : ClosedLevel) (a : Assignment) : Option Assignment := do
  let current ← a.universes[id.index]?
  match current with
  | some old => if old == value then some a else none
  | none => some { a with universes := a.universes.set! id.index (some value) }

private partial def matchLevel (p t : ClosedLevel) (a : Assignment) : Option Assignment :=
  match p, t with
  | .ruleVar id, t => assignLevel id t a
  | .zero, .zero => some a
  | .succ p, .succ t => matchLevel p t a
  | .max p₁ p₂, .max t₁ t₂ | .imax p₁ p₂, .imax t₁ t₂ => matchLevel p₁ t₁ a >>= matchLevel p₂ t₂
  | .targetParam p, .targetParam t => if p == t then some a else none
  | _, _ => none

partial def matchExprAt (depth : Nat) (p t : ClosedExpr) (a : Assignment) : Option Assignment :=
  match p, t with
  | .ruleVar id, t => assignTerm id t depth a
  | .bvar i, .bvar j | .contextSlot i, .contextSlot j => if i == j then some a else none
  | .sort p, .sort t => matchLevel p t a
  | .const pn pus, .const tn tus =>
    if pn != tn || pus.length != tus.length then none
    else (pus.zip tus).foldlM (fun a (p, t) => matchLevel p t a) a
  | .app pf pa, .app tf ta => matchExprAt depth pf tf a >>= matchExprAt depth pa ta
  | .lam _ pt pb pbi, .lam _ tt tb tbi
  | .forallE _ pt pb pbi, .forallE _ tt tb tbi =>
    if pbi != tbi then none else matchExprAt depth pt tt a >>= matchExprAt (depth + 1) pb tb
  | .letE _ pt pv pb pn, .letE _ tt tv tb tn =>
    if pn != tn then none else matchExprAt depth pt tt a >>= matchExprAt depth pv tv >>= matchExprAt (depth + 1) pb tb
  | .lit p, .lit t => if p == t then some a else none
  | .proj pn pi ps, .proj tn ti ts => if pn != tn || pi != ti then none else matchExprAt depth ps ts a
  | _, _ => none

def matchClosed (ruleContext targetContext : ContextKey) (pattern target : ClosedExpr)
    (termCount universeCount : Nat) : Option Assignment := do
  guard (ruleContext == targetContext)
  guard (wellScoped 0 pattern && wellScoped 0 target)
  matchExprAt 0 pattern target (Assignment.empty targetContext termCount universeCount)

end NumLean.Tactic.FwdDerivSym.S4a
