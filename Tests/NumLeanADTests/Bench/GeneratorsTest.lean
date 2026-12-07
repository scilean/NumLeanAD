/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
public meta import NumLeanADTests.Bench.Generators

open Lean Meta Elab NumLeanADTests.Bench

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

/-- Number of subterms of `e` (as a tree, without sharing) satisfying `p`. -/
partial def countSub (p : Expr → Bool) (e : Expr) : Nat :=
  (if p e then 1 else 0) +
  match e with
  | .app f a => countSub p f + countSub p a
  | .lam _ t b _ | .forallE _ t b _ => countSub p t + countSub p b
  | .letE _ t v b _ => countSub p t + countSub p v + countSub p b
  | .mdata _ e | .proj _ _ e => countSub p e
  | _ => 0

/-- The shape of `sum chain`: `fun x => Finset.sum Finset.univ (fun i : Fin 4 => vₙ)`, the summand
with `n` binary operations, one `Nat.cast (Fin.val i)` (the index cast, built once) and `x`
(`#1` under the sum's lambda) used `n` times. -/
def checkSumChain (ctx : String) (e : Expr) (n : Nat) : MetaM Unit := do
  let body := e.bindingBody!
  unless body.isAppOfArity ``Finset.sum 5 do throwError "{ctx}: the body is not a `Finset.sum`"
  unless body.getArg! 0 == mkApp (mkConst `Fin) (mkNatLit 4) do
    throwError "{ctx}: the index type is not `Fin 4`"
  let lam := body.appArg!
  unless lam.isLambda do throwError "{ctx}: the summand is not a lambda"
  let b := lam.bindingBody!
  let ops := countSub (fun s => s.isAppOfArity ``HMul.hMul 6 || s.isAppOfArity ``HAdd.hAdd 6) b
  unless ops == n do throwError "{ctx}: {ops} binary operations, expected {n}"
  unless countSub (·.isAppOfArity ``Nat.cast 3) b == 1 do throwError "{ctx}: expected one cast"
  unless countSub (·.isAppOfArity ``Fin.val 2) b == 1 do throwError "{ctx}: expected one `Fin.val`"
  let xs := countSub (· == .bvar 1) b
  unless xs == n do throwError "{ctx}: `x` occurs {xs} times, expected {n}"
  unless !b.hasLooseBVars || b.looseBVarRange == 2 do throwError "{ctx}: unexpected loose variables"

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
    | "composition chain" | "sum chain" => (r, r, 0)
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
  if f.name == "sum chain" then checkSumChain ctx e n

#eval show MetaM Unit from do
  unless families.size == 13 do throwError "expected thirteen families"
  for f in families do
    for n in [2, 3, 8] do
      checkFamily f n

/-- The body of `llsq₄` (`Tests/NumLeanADTests/DataSynth/LLSQTest.lean`) as a source term, `t` written out
at every occurrence as there; `llsq 4` must be definitionally equal to its elaboration. -/
def llsq₄Source : String :=
  "fun x : ℝ × ℝ × ℝ × ℝ => ∑ i : Fin 1024, (1/2 : ℝ) * \
    ((Real.sign (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) - \
        (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) + \
          x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 2 + \
          x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 3)) * \
      (Real.sign (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) - \
        (x.1 + x.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) + \
          x.2.2.1 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 2 + \
          x.2.2.2 * (-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ)) ^ 3)))"

-- the example family: `llsq 4` type-checks, is `ℝ × ℝ × ℝ × ℝ → ℝ`, has no `let` and is the
-- elaborated source of `llsq₄`
#eval show MetaM Unit from do
  unless exampleFamilies.size == 1 do throwError "expected one example family"
  if (families.map (·.name)).contains "llsq" then throwError "`llsq` is not a scaling family"
  let e ← llsq 4
  Meta.check e
  unless e.isLambda && !e.hasLooseBVars do throwError "llsq 4: not a closed lambda"
  let ty ← inferType e
  let expected := mkForall `x .default (wideType 4) (mkConst `Real)
  unless ← isDefEq ty expected do throwError "llsq 4: type {ty} is not {expected}"
  unless countLets e == 0 do throwError "llsq 4: expected no let nodes"
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `term llsq₄Source)
  let src ← Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)
  unless ← isDefEq e src do
    throwError "llsq 4 is not the elaborated source{indentExpr e}\nversus{indentExpr src}"

end
