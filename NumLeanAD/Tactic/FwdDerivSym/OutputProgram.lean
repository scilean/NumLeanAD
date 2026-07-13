import NumLeanAD.Tactic.FwdDerivSym.PureMatch

namespace NumLean.Tactic.FwdDerivSym.S4a

private partial def substLevel (a : Assignment) : ClosedLevel → Except String ClosedLevel
  | .ruleVar id => match a.universes[id.index]? with
    | some (some value) => pure value | _ => throw s!"missing universe assignment {id.index}"
  | .succ u => .succ <$> substLevel a u
  | .max u v => .max <$> substLevel a u <*> substLevel a v
  | .imax u v => .imax <$> substLevel a u <*> substLevel a v
  | u => pure u

private partial def executeAt (depth : Nat) (program : ClosedExpr) (a : Assignment) : Except String ClosedExpr :=
  match program with
  | .ruleVar id => match a.terms[id.index]? with
    | some (some value) => translateScope value.sourceDepth depth value.expr
    | _ => throw s!"missing term assignment {id.index}"
  | .sort u => .sort <$> substLevel a u
  | .const n us => .const n <$> us.mapM (substLevel a)
  | .app f x => .app <$> executeAt depth f a <*> executeAt depth x a
  | .lam n t b bi => .lam n <$> executeAt depth t a <*> executeAt (depth + 1) b a <*> pure bi
  | .forallE n t b bi => .forallE n <$> executeAt depth t a <*> executeAt (depth + 1) b a <*> pure bi
  | .letE n t v b nd => .letE n <$> executeAt depth t a <*> executeAt depth v a
      <*> executeAt (depth + 1) b a <*> pure nd
  | .proj n i s => .proj n i <$> executeAt depth s a
  | e => pure e

/-- Execute only for the exact context that produced the assignment. -/
def executeOutput (expectedContext : ContextKey) (program : ClosedExpr) (a : Assignment) : Except String ClosedExpr := do
  unless a.context == expectedContext do throw "assignment context mismatch"
  unless wellScoped 0 program do throw "output program is not well scoped"
  let result ← executeAt 0 program a
  unless wellScoped 0 result do throw "executed output is not well scoped"
  pure result

end NumLean.Tactic.FwdDerivSym.S4a
