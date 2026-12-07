/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.DataSynth.Oracle
meta import NumLeanADTests.Bench.Harness

/-!
# Normalization on emit against the oracle, on the first-order fragment; the propositional tier
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

meta section

/-- `normalizeFun` on `f`: the result type-checks and agrees with the oracle up to binder names;
with the tier on, nothing fires (the fixtures have no zeros or identities) and the result is the
same. Returns the result and the numbers of visited nodes, tier off and on. -/
def emitCheck (name : String) (f : Expr) (oracle := true) : MetaM (Expr × Nat × Nat) := do
  let (r, visits) ← Sym.SymM.run (normalizeFun f (← mkFreshId))
  Meta.check r
  if oracle then
    let x := Oracle.normalizeCore f
    unless Oracle.agree r x do
      throwError "{name}: got{indentExpr r}\nbut the oracle gives{indentExpr x}"
  let thms ← NumLeanAD.DataSynth.getSimpTheorems
  let (r', s, _) ← Sym.SymM.run (normalizeFunEqs f (← mkFreshId) (some thms))
  unless s.rewrites == 0 && r' == r do
    throwError "{name}: with the tier on, {s.rewrites} rewrites and{indentExpr r'}"
  return (r, visits, s.visits)

/-- The leading lambdas of `e` as foralls. -/
partial def toPi : Expr → Expr
  | .lam n t b bi => .forallE n t (toPi b) bi
  | e => e

/-- `normalizeFunEqs` on `f` with the tier on: the result type-checks and has no trivial binding;
if a rewrite fired, `lams ++ binders ++ twins ++ eqs` closed over `proof` passes `Meta.check`
and proves `∀ params, let …; praw = p` in the kernel. Returns the result, the number of
rewrites and whether equalities were produced. -/
def emitSimp (name : String) (f : Expr) : MetaM (Expr × Nat × Bool) := do
  let thms ← NumLeanAD.DataSynth.getSimpTheorems
  let (r, s, lams, binders, p, eqs?) ←
    Sym.SymM.run (normalizeFunEqs f (← mkFreshId) (some thms))
  Meta.check r
  unless Bench.countTrivialLets r == 0 do throwError "{name}: a trivial binding in{indentExpr r}"
  if let some eqs := eqs? then
    let mut t ← inferType f
    for b in lams do t := t.bindingBody!.instantiate1 (.fvar b.fvarId)
    let eq := mkApp3 (mkConst ``Eq [← getLevel t]) t eqs.praw p
    let (stmt, proof) ← Sym.SymM.run do
      return (← closeTelescope (lams ++ binders ++ eqs.twins) eq (share := false),
        ← closeTelescope (lams ++ binders ++ eqs.twins ++ eqs.eqs) eqs.proof (share := false))
    Meta.check proof
    withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
      { name := `NumLeanADTests.emitTest.thm, levelParams := [], type := toPi stmt, value := proof }
  return (r, s.rewrites, eqs?.isSome)

/-- The number of `let`s in the telescope of `e`. -/
partial def lets : Expr → Nat
  | .lam _ _ b _ => lets b
  | .letE _ _ _ b _ => 1 + lets b
  | _ => 0

/-- `emitCheck` on a fixture from syntax, with the expected number of bindings. -/
def check (name : String) (stx : TSyntax `term) (bindings : Nat) : MetaM Expr := do
  let (r, _) ← emitCheck name (← Oracle.elabFn stx)
  unless lets r == bindings do throwError "{name}: {lets r} bindings, not {bindings}:{indentExpr r}"
  return r

/-- `emitSimp` on a fixture from syntax, with the expected numbers of bindings and rewrites. -/
def checkSimp (name : String) (stx : TSyntax `term) (bindings rewrites : Nat) : MetaM Expr := do
  let (r, n, eqs) ← emitSimp name (← Oracle.elabFn stx)
  unless n == rewrites && eqs == (rewrites > 0) do throwError "{name}: {n} rewrites:{indentExpr r}"
  unless lets r == bindings do throwError "{name}: {lets r} bindings, not {bindings}:{indentExpr r}"
  return r

-- nested lets in values; a pair with both projections used; a nested pair
#eval show MetaM Unit from do
  discard <| check "nested lets" (← `(fun x : ℝ => let y := (let a := x * x; a + x); y * x)) 2
  discard <| check "nested lets, twice"
    (← `(fun x : ℝ => let y := (let a := (let b := x * x; b + 1); a * a); y * x)) 3
  discard <| check "pair" (← `(fun x : ℝ => let p := (x * x, x + x); p.1 * p.2)) 2
  discard <| check "nested pair"
    (← `(fun x : ℝ => let q := ((x * x, x), x + x); q.1.1 * q.2 + q.1.2)) 2
  discard <| check "pair, one projection used"
    (← `(fun x : ℝ => let p := (x * x, x + x); p.2 * p.2)) 1
  discard <| check "pair escapes"
    (← `(fun x : ℝ => let p := (x * x, x + x); Prod.swap p)) 2
  discard <| check "pair of a pair value"
    (← `(fun x : ℝ => let p := (x * x, x + x); let q := (p, x); q.1.2 * q.2)) 1
  discard <| check "projection of a pair, then a projection of a let"
    (← `(fun x : ℝ => let p := ((x * x, x + x) : ℝ × ℝ).1; let r := (let a := x + 1; (a, a * a)).2;
      p + r)) 3

/-- info: fun x =>
  let p₁ := x * x;
  let p₂ := x + x;
  p₁ * p₂ -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "pair" (← `(fun x : ℝ => let p := (x * x, x + x); p.1 * p.2)) 2}"

/-- info: fun x =>
  let q₁₁ := x * x;
  let q₂ := x + x;
  q₁₁ * q₂ + x -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "nested pair"
    (← `(fun x : ℝ => let q := ((x * x, x), x + x); q.1.1 * q.2 + q.1.2)) 2}"

-- an unused binding, an alias, a numeral, a variable
#eval show MetaM Unit from do
  discard <| check "unused" (← `(fun x : ℝ => let a := x * x; x + x)) 0
  discard <| check "unused, used by a dead one"
    (← `(fun x : ℝ => let a := x * x; let b := a + 1; x + x)) 0
  discard <| check "alias" (← `(fun x : ℝ => let a := x * x; let b := a; b * b)) 1
  discard <| check "alias of an alias"
    (← `(fun x : ℝ => let a := x * x; let b := a; let c := b; c * a)) 1
  discard <| check "numeral" (← `(fun x : ℝ => let c : ℝ := 2; x * c + c)) 0
  discard <| check "variable" (← `(fun x y : ℝ => let a := y; a * x)) 0

-- a registered variable (the reverse engine's context tuples, `EmitState.pairs`): a projection
-- chain of it is the component, a bare use in an opaque position is the tuple rebuilt from the
-- components, and nothing is bound for it
open Sym Sym.Internal in
#eval show MetaM Unit from do
  let o ← Bench.Ops.make
  Sym.SymM.run do
    let emitReg (regs : Array (Expr × Value)) (tmpl : Expr) : SymM (Expr × Nat) := do
      let ((p, bs), _) ← (show EmitM (Expr × Array Binder) from do
          let p ← emitTerm tmpl #[]
          return (p, (← get).binders)).run
        { varBase := ← mkFreshId, nextVar := 0
          pairs := regs.foldl (fun m (e, v) => m.insert ⟨e⟩ v) {} }
      return (← closeTelescope bs p (share := false), bs.size)
    let R ← mkConstS ``Real []
    let RR ← mkAppNS (← mkConstS ``Prod [0, 0]) #[R, R]
    let mkRR ← mkAppNS (← mkConstS ``Prod.mk [0, 0]) #[R, R]
    let mkRRR ← mkAppNS (← mkConstS ``Prod.mk [0, 0]) #[R, RR]
    let fv : SymM Expr := do mkFVarS ⟨← mkFreshId⟩
    let (c, u, v, w) := (← fv, ← fv, ← fv, ← fv)
    let mul ← shareCommon o.mul
    -- `let a := c.1 * c.2; a` with `c ↦ (u, v)`: `let a := u * v; a`
    let fst ← mkAppNS (← mkConstS ``Prod.fst [0, 0]) #[R, R, c]
    let snd ← mkAppNS (← mkConstS ``Prod.snd [0, 0]) #[R, R, c]
    let (r, n) ← emitReg #[(c, .ctor mkRR #[.atom u, .atom v])]
      (.letE `a R (mkApp2 mul fst snd) (.bvar 0) false)
    unless n == 1 && r == .letE `a R (mkApp2 mul u v) (.bvar 0) false do
      throwError "registered pair:{indentExpr r}"
    -- `c.2.1` with `c ↦ (u, (v, w))`: `v`, nothing bound
    let c21 ← mkAppNS (← mkConstS ``Prod.fst [0, 0])
      #[R, R, ← mkAppNS (← mkConstS ``Prod.snd [0, 0]) #[R, RR, c]]
    let (r, n) ← emitReg #[(c, .ctor mkRRR #[.atom u, .ctor mkRR #[.atom v, .atom w]])] c21
    unless n == 0 && r == v do throwError "nested registration:{indentExpr r}"
    -- a bare `c` under an opaque head: `id (u, v)`
    let idc := mkApp (mkConst ``id [1]) RR
    let (r, n) ← emitReg #[(c, .ctor mkRR #[.atom u, .atom v])] (mkApp idc c)
    unless n == 0 && r == mkApp idc (mkApp2 mkRR u v) do throwError "bare use:{indentExpr r}"

-- projections of a computation stay applied to the bound variable; a projection bound as a
-- value is a computation of its own
#eval show MetaM Unit from do
  let r ← check "projections of a computation"
    (← `(fun (g : ℝ → ℝ × ℝ) (x : ℝ) => let q := g x; q.1 + q.2)) 1
  let .lam _ _ (.lam _ _ (.letE _ _ _ body _) _) _ := r | throwError "shape:{indentExpr r}"
  unless (body.find? fun e => e.isAppOfArity ``Prod.fst 3 && e.appArg! == .bvar 0).isSome &&
      (body.find? fun e => e.isAppOfArity ``Prod.snd 3 && e.appArg! == .bvar 0).isSome do
    throwError "projections:{indentExpr r}"
  discard <| check "a projection bound"
    (← `(fun (g : ℝ → ℝ × ℝ) (x : ℝ) => let q := g x; let a := q.1; a * q.2 + a)) 2
  discard <| check "a projection of a computation, bound"
    (← `(fun (g : ℝ → ℝ × ℝ) (x : ℝ) => let a := (g x).1; a * a)) 1

-- a pair in term position stays a tuple without bindings; lets are hoisted out of strict
-- positions, left to right
#eval show MetaM Unit from do
  let r ← check "tuple" (← `(fun x : ℝ => (x * x, x))) 0
  unless r.bindingBody!.isAppOfArity ``Prod.mk 4 do throwError "tuple:{indentExpr r}"
  discard <| check "projection of a tuple" (← `(fun x : ℝ => ((x * x, x + x) : ℝ × ℝ).2 * x)) 0
  discard <| check "hoisted out of an application"
    (← `(fun (x : ℝ) (f : ℝ → ℝ) => f (let a := x * x; a + 1))) 1
  discard <| check "hoisted, left to right"
    (← `(fun x : ℝ => (let a := x * x; a) + (let b := x + 1; b))) 2
  discard <| check "hoisted out of a projection"
    (← `(fun x : ℝ => (let a := x * x; (a, a + x) : ℝ × ℝ).2)) 1

-- closures: applied once (the output is alpha-equivalent to the closure's lambda in the input,
-- and hash-consing up to alpha-equivalence gives it that lambda's binder name `y`); twice with a
-- non-atomic argument (the argument bound once, the body's let replayed twice); escaping into an
-- opaque argument and also applied (the materialized lambda keeps its let inside)
/-- info: fun y =>
  let a := y * y;
  a + y -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "closure once"
    (← `(fun x : ℝ => let f := fun y : ℝ => let a := y * y; a + y; f x)) 1}"

/-- info: fun x =>
  let a := x * x;
  let y := x * x;
  let a_1 := y * y;
  a + x + (a_1 + y) -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "closure twice"
    (← `(fun x : ℝ => let f := fun y : ℝ => let a := y * y; a + y; f x + f (x * x))) 3}"

/-- info: fun g x =>
  let a := x * x;
  (g fun y =>
      let a := y * y;
      a + y) +
    (a + x) -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "closure escapes and is applied"
    (← `(fun (g : (ℝ → ℝ) → ℝ) (x : ℝ) => let f := fun y : ℝ => let a := y * y; a + y; g f + f x)) 1}"

-- nested closures (a closure returning a closure, applied to two arguments), two parameters,
-- partial applications as a value and escaping, a closure argument, a lambda in head position,
-- a pair returned by a closure
#eval show MetaM Unit from do
  discard <| check "closure returning a closure"
    (← `(fun x : ℝ => let f := fun y : ℝ => let a := y * y; fun z : ℝ => a + z; f x (x + 1))) 2
  discard <| check "two parameters"
    (← `(fun x : ℝ => let f := fun y z : ℝ => y * z; f x (x + 1))) 1
  discard <| check "partial application as a value"
    (← `(fun x : ℝ => let f := fun y z : ℝ => y * z; let g := f x; g 1 + g 2)) 0
  discard <| check "partial application escapes"
    (← `(fun (h : (ℝ → ℝ) → ℝ) (x : ℝ) => let f := fun y z : ℝ => y * z; h (f (x * x)))) 1
  discard <| check "closure argument"
    (← `(fun x : ℝ => let f := fun (k : ℝ → ℝ) (y : ℝ) => k (k y); f (fun z : ℝ => z * x) x)) 1
  discard <| check "lambda in head position"
    (← `(fun x : ℝ => (fun y : ℝ => let a := y + y; a * a) (x * x))) 2
  discard <| check "pair returned by a closure"
    (← `(fun x : ℝ => let f := fun y : ℝ => (y * y, y + y); let p := f x; p.1 * p.2)) 2
  discard <| check "closure in a pair, applied"
    (← `(fun x : ℝ => let q := x * x; let p := (q, fun y : ℝ => let a := y + y; a * q);
      p.2 x + p.2 (x + 1))) 4

-- lets under `ite` stay in their branch (also as a value, also a closure replayed in a branch);
-- a let in the condition is hoisted
/-- info: fun c [Decidable c] x =>
  if c then
    let a := x * x;
    a + a
  else x -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "ite"
    (← `(fun (c : Prop) [Decidable c] (x : ℝ) => if c then (let a := x * x; a + a) else x)) 0}"

#eval show MetaM Unit from do
  discard <| check "ite, condition hoisted"
    (← `(fun x : ℝ => @ite ℝ (let t := x * x; t < 1) (Classical.propDecidable (x * x < 1))
      (let u := x + 1; u * u) x)) 1
  discard <| check "ite as a value"
    (← `(fun (c : Prop) [Decidable c] (x : ℝ) =>
      let r := if c then (let a := x * x; a + a) else x; r * r)) 1
  discard <| check "ite, closure replayed in the branches"
    (← `(fun (c : Prop) [Decidable c] (x : ℝ) =>
      let f := fun y : ℝ => let a := y * y; a; if c then f x else f (x + 1))) 0

-- the canonical reverse-mode shape: a primal `let`, the closure's let inside `fun dz`; and a
-- composition of two, where the inner pullback is replayed inside the outer one
/-- info: fun f x =>
  let ydf₁ := f x;
  (ydf₁, fun dz =>
    let a := dz * x;
    a) -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "reverse-mode shape"
    (← `(fun (f : ℝ → ℝ) (x : ℝ) => let ydf := (f x, fun dy : ℝ => let a := dy * x; a);
      (ydf.1, fun dz : ℝ => ydf.2 dz))) 1}"

/-- info: fun f g x =>
  let ydf₁ := f x;
  let zdg₁ := g ydf₁;
  (zdg₁, fun dw =>
    let b := dw * ydf₁;
    let a := b * x;
    a) -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← check "composition of pullbacks"
    (← `(fun (f g : ℝ → ℝ) (x : ℝ) =>
      let ydf := (f x, fun dy : ℝ => let a := dy * x; a);
      let zdg := (g ydf.1, fun dz : ℝ => let b := dz * ydf.1; ydf.2 b);
      (zdg.1, fun dw : ℝ => zdg.2 dw))) 2}"

-- a dependent type with a nested let in the value: the type is instantiated before the
-- environment grows (`Meta.check` in `emitCheck` catches a shifted bound variable); the same with
-- a closure application, an `ite` and a closure parameter of a dependent type
#eval show MetaM Unit from do
  discard <| check "dependent type, nested let"
    (← `(fun (n : Nat) (i j : Fin (n+1)) => let w : Fin (n+1) := (let a := i + j; a * j); w * w)) 2
  discard <| check "dependent type, nested lets twice"
    (← `(fun (n : Nat) (i j : Fin (n+1)) =>
      let w : Fin (n+1) := (let a := (let b := i * i; b + j); a * j); w * w)) 3
  discard <| check "dependent type, closure application"
    (← `(fun (n : Nat) (i j : Fin (n+1)) =>
      let f := fun k : Fin (n+1) => let a := k + j; a * j
      let w : Fin (n+1) := f (i * i); w * w)) 3
  discard <| check "dependent type, ite"
    (← `(fun (n : Nat) (c : Prop) [Decidable c] (i j : Fin (n+1)) =>
      let w : Fin (n+1) := (let a := i + j; if c then a * j else a); w * w)) 2
  discard <| check "dependent type, closure parameter, escaping and applied"
    (← `(fun (n : Nat) (g : (Fin (n+1) → Fin (n+1)) → Fin (n+1)) (j : Fin (n+1)) =>
      let f := fun k : Fin (n+1) => let a := k + j; a * j; g f + f j)) 1

/-- `fun x : ℝ => let y₁ := x * x; let y₂ := y₁ * x; …; yₙ`, built as a template. -/
def chain (n : Nat) : MetaM Expr := do
  let .lam _ R (.lam _ _ mul _) _ ← Oracle.elabFn (← `(fun a b : ℝ => a * b)) | throwError "mul"
  -- under `x` and `i` lets, `x` is `bvar i` and the last let is `bvar 0`
  let mut e : Expr := .bvar 0
  for k in [0:n] do
    let i := n - 1 - k
    e := .letE (.mkSimple s!"y{i + 1}") R (mul.instantiateRev #[.bvar 0, .bvar i]) e false
  return .lam `x R e .default

-- the visit count of a chain of lets grows linearly, with the tier off and on
#eval show MetaM Unit from do
  let (r64, v64, w64) ← emitCheck "chain 64" (← chain 64)
  unless lets r64 == 64 do throwError "chain 64: {lets r64} bindings"
  let (r512, v512, w512) ← emitCheck "chain 512" (← chain 512)
  unless lets r512 == 512 do throwError "chain 512: {lets r512} bindings"
  unless v512 ≤ 9 * v64 do throwError "visits: {v64} at 64, {v512} at 512"
  unless w512 ≤ 9 * w64 do throwError "visits with the tier on: {w64} at 64, {w512} at 512"

-- the propositional tier: the tangent of a constant through `*` and `+` (`a` is rewritten and
-- bound, `b` becomes the atom `a`), a pair projection after rewriting (no binding), the zero
-- chain (every binding becomes zero and disappears), a value where nothing fires (no equalities)
/-- info: fun x dx =>
  let a := 2 * dx;
  (x * 2, a) -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← checkSimp "tangent of a constant"
    (← `(fun x dx : ℝ => let a := x * 0 + 2 * dx; let b := a + 0; (x * 2, b))) 1 2}"

/-- info: fun a b => a + b -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← checkSimp "pair projection after rewriting"
    (← `(fun a b : ℝ => let p := (a * 0 + a, b); p.1 + p.2)) 0 1}"

/-- info: fun x => x * x -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← checkSimp "zero chain"
    (← `(fun x : ℝ => let a := x * 0; let b := a * a; let c := b + x; c * c)) 0 3}"

-- nothing fires; a binding kept without a rewrite (`Eq.refl`) and one over a twin without a
-- rewrite (a congruence alone); a tuple from a local rewrite is a pair of its components, with
-- its projections resolved and the tuple rebuilt where it escapes
def dup (x : ℝ) : ℝ × ℝ := (x + x, x * x)
theorem dup_eq (x : ℝ) : dup x = (x + x, x * x) := rfl

section
attribute [local data_synth_simp] dup_eq

#eval show MetaM Unit from do
  discard <| checkSimp "nothing fires" (← `(fun x : ℝ => let a := x * x; a + x)) 1 0
  discard <| checkSimp "kept without a rewrite"
    (← `(fun x y : ℝ => let a := x * 0; let b := y * y; let c := b + a; c * x)) 1 2
  discard <| checkSimp "over a twin without a rewrite"
    (← `(fun x y : ℝ => let a := x * 0; let b := a + y; let c := b * b; c + x)) 1 2
  discard <| checkSimp "a tuple from a rewrite"
    (← `(fun x : ℝ => let p := dup x; p.1 * p.2)) 2 1
  discard <| checkSimp "a tuple from a rewrite escapes"
    (← `(fun (g : ℝ × ℝ → ℝ) (x : ℝ) => let p := dup x; g p + p.1)) 2 1

/-- info: fun x =>
  let p₁ := x + x;
  let p₂ := x * x;
  p₁ * p₂ -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{← checkSimp "a tuple from a rewrite"
    (← `(fun x : ℝ => let p := dup x; p.1 * p.2)) 2 1}"

end

end
