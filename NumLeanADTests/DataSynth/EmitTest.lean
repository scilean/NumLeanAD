module

import NumLeanAD
meta import NumLeanADTests.DataSynth.Oracle

/-!
# Normalization on emit against the oracle, on the first-order fragment
-/

open Lean Meta Elab NumLeanAD.DataSynth NumLeanADTests

meta section

/-- `normalizeFun` on `f`: the result type-checks and agrees with the oracle up to binder names.
Returns the result and the number of visited nodes. -/
def emitCheck (name : String) (f : Expr) (oracle := true) : MetaM (Expr × Nat) := do
  let (r, visits) ← Sym.SymM.run (normalizeFun f (← mkFreshId))
  Meta.check r
  if oracle then
    let x := Oracle.normalizeCore f
    unless Oracle.agree r x do
      throwError "{name}: got{indentExpr r}\nbut the oracle gives{indentExpr x}"
  return (r, visits)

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

-- a lambda is not supported yet
/-- error: data_synth: not supported yet
  fun z => z + #0 -/
#guard_msgs in
#eval show MetaM Unit from do
  discard <| check "lambda" (← `(fun x : ℝ => let g := fun z : ℝ => z + x; g x)) 0

/-- `fun x : ℝ => let y₁ := x * x; let y₂ := y₁ * x; …; yₙ`, built as a template. -/
def chain (n : Nat) : MetaM Expr := do
  let .lam _ R (.lam _ _ mul _) _ ← Oracle.elabFn (← `(fun a b : ℝ => a * b)) | throwError "mul"
  -- under `x` and `i` lets, `x` is `bvar i` and the last let is `bvar 0`
  let mut e : Expr := .bvar 0
  for k in [0:n] do
    let i := n - 1 - k
    e := .letE (.mkSimple s!"y{i + 1}") R (mul.instantiateRev #[.bvar 0, .bvar i]) e false
  return .lam `x R e .default

-- the visit count of a chain of lets grows linearly
#eval show MetaM Unit from do
  let (r64, v64) ← emitCheck "chain 64" (← chain 64)
  unless lets r64 == 64 do throwError "chain 64: {lets r64} bindings"
  let (r512, v512) ← emitCheck "chain 512" (← chain 512)
  unless lets r512 == 512 do throwError "chain 512: {lets r512} bindings"
  unless v512 ≤ 9 * v64 do throwError "visits: {v64} at 64, {v512} at 512"

end
