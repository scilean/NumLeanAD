module

import NumLeanAD
public meta import NumLeanADTests.Bench.Generators

open Lean Meta NumLeanADTests.Bench

meta section

/-- Number of `let` nodes of `e`. -/
partial def countLets : Expr → Nat
  | .letE _ t v b _ => 1 + countLets t + countLets v + countLets b
  | .app f a => countLets f + countLets a
  | .lam _ t b _ | .forallE _ t b _ => countLets t + countLets b
  | .mdata _ e | .proj _ _ e => countLets e
  | _ => 0

/-- Type of the left-nested (`left = true`) or balanced product of `n` reals. -/
partial def productType (left : Bool) (n : Nat) : Expr :=
  let r := mkConst `Real
  let prod := fun α β => mkApp2 (mkConst `Prod [0, 0]) α β
  if n ≤ 1 then r
  else if left then prod (productType left (n - 1)) r
  else prod (productType left ((n + 1) / 2)) (productType left (n / 2))

/-- Right-nested product of `n` reals. -/
def wideType (n : Nat) : Expr := Id.run do
  let r := mkConst `Real
  let mut t := r
  for _ in [1:n] do
    t := mkApp2 (mkConst `Prod [0, 0]) r t
  return t

def checkFamily (f : Family) (n : Nat) : MetaM Unit := do
  let r := mkConst `Real
  let e ← f.gen n
  let ctx := s!"{f.name}, n = {n}"
  Meta.check e
  unless e.isLambda && !e.hasLooseBVars do
    throwError "{ctx}: not a closed lambda"
  let (dom, cod, lets) : Expr × Expr × Nat :=
    match f.name with
    | "left product" => (r, productType true n, 0)
    | "balanced product" | "balanced product const" => (r, productType false n, 0)
    | "wide projections" => (wideType n, r, n)
    | "composition chain" => (r, r, 0)
    | _ => (r, r, n)
  let ty ← inferType e
  unless ← isDefEq ty (mkForall `x .default dom cod) do
    throwError "{ctx}: type {ty} is not {dom} → {cod}"
  if n ≥ 6 && (f.name.endsWith "const" || f.name == "zero chain") then
    unless (e.find? fun s => s.isAppOfArity ``OfNat.ofNat 3).isSome do
      throwError "{ctx}: no numeral"
  let c := countLets e
  unless c == lets do
    throwError "{ctx}: expected {lets} let nodes, found {c}"

#eval show MetaM Unit from do
  unless families.size == 12 do throwError "expected twelve families"
  for f in families do
    for n in [2, 3, 8] do
      checkFamily f n

end
