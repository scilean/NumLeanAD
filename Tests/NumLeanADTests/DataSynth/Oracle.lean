/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
import NumLeanAD

/-!
# The pure reference for let normalization

`normalizeCore` is SciLean's `normalizeCore` (`Tactic/DataSynth/Main.lean`) as a pure function on
`Expr`, with the three departures of the plan's `## Let normalization`. The on-emit normalizer of
the engine must agree with it on the fixtures, up to binder names (`agree`).
-/

open Lean Meta Elab

public meta section

namespace NumLeanADTests.Oracle

/-- A variable, a literal, or a numeral `@OfNat.ofNat _ (lit _) _`: a value that is never bound. -/
def isAtom (e : Expr) : Bool :=
  match e with
  | .fvar _ | .bvar _ | .lit _ => true
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit _)) _ => true
  | _ => false

/-- The `i`-th component of the numeral `(0 : A × B)`: the numeral `0` of the component's type, with
the instance `Zero.mk (0 : A × B).i`, well-typed without synthesis (the engine's `zeroProj?`
synthesizes one; `canon` compares zero numerals up to their instances). -/
def zeroProj? (i : Nat) (e : Expr) : Option Expr :=
  match e with
  | .app (.app (.app (.const ``OfNat.ofNat _) T) (.lit (.natVal 0))) _ =>
    if T.isAppOfArity ``Prod 2 then
      let C := T.getArg! i
      let u := T.getAppFn.constLevels![i]!
      let inst := mkApp2 (mkConst ``Zero.mk [u]) C (.proj ``Prod i e)
      some (mkApp3 (mkConst ``OfNat.ofNat [u]) C (mkRawNatLit 0)
        (mkApp2 (mkConst ``Zero.toOfNat0 [u]) C inst))
    else none
  | _ => none

/-- Head beta reduction along the spine. For `(fun y : t => b) u rest…`, `u` is substituted when it
is an atom, a `Prod.mk` application or a lambda; otherwise `u` is bound by `let y := u` so that it
is shared (`b` applied to `rest`, lifted by one, is the body). -/
partial def beta (e : Expr) : Expr :=
  match e.getAppFn with
  | .lam n t b _ =>
    let args := e.getAppArgs
    if args.isEmpty then e else
    let u := args[0]!
    let rest := args.extract 1 args.size
    if isAtom u || u.isAppOfArity ``Prod.mk 4 || u.isLambda then
      beta (mkAppN (b.instantiate1 u) rest)
    else
      .letE n t u (beta (mkAppN b (rest.map (·.liftLooseBVars 0 1)))) false
  | _ => e

/-- Under the lets at the top of `p`, `p` applied to `args` (given in the context of `p`). -/
partial def applyUnder (p : Expr) (args : Array Expr) : Expr :=
  match p with
  | .letE n t v b nd => .letE n t v (applyUnder b (args.map (·.liftLooseBVars 0 1))) nd
  | p => mkAppN p args

/-- Pure `normalizeCore` of SciLean: nested lets in values are hoisted, `let p := (x, y)` is split,
projections of a pair reduce, lets are hoisted out of projections and strict application
positions, an unused let is dropped, lambda bodies are normalized in place. Four departures from
SciLean:
* (a) a let whose value satisfies `isAtom` or is a lambda is inlined (SciLean inlines only
  `.bvar`, `.fvar`, `.lam`);
* (b) the two branches of `@ite α c inst a b` are normalized in place like lambda bodies and no
  let is hoisted out of them (`α`, `c`, `inst` stay strict; `dite` and matchers need nothing:
  their branches are lambdas);
* (c) beta reduction goes through `beta` (a non-atomic argument is let-bound, not substituted)
  instead of `headBeta`;
* (d) a projection of the numeral `(0 : A × B)` is the numeral `0` of the component (`zeroProj?`).

One further correction to SciLean, not a departure of the plan: SciLean hoists a let out of an
application argument only when normalization changed `f` or `x`, so it leaves an already normal
`f (let a := v; w)` alone; here a let is hoisted whenever the normalized function or argument is
one. The lets hoisted out of `Prod.fst X Y p` / `Prod.snd X Y p` also lift the head `X`, `Y`
over the new binder (SciLean does not).
No monad, no cache: for small inputs only. -/
partial def normalizeCore (e : Expr) : Expr :=
  match beta e with
  | .letE n t v b nd =>
    let v := beta v
    if let .letE n' t' v' w nd' := v then
      normalizeCore <| .letE n' t' v' (.letE n (t.liftLooseBVars 0 1) w (b.liftLooseBVars 1 1) nd) nd'
    else if v.isAppOfArity ``Prod.mk 4 then
      let X := v.getArg! 0
      let Y := v.getArg! 1
      let pair := mkAppN v.getAppFn #[X.liftLooseBVars 0 2, Y.liftLooseBVars 0 2, .bvar 1, .bvar 0]
      let b := (b.liftLooseBVars 1 2).instantiate1 pair
      normalizeCore <|
        .letE (n.appendAfter "₁") X (v.getArg! 2) (.letE (n.appendAfter "₂") (Y.liftLooseBVars 0 1)
          ((v.getArg! 3).liftLooseBVars 0 1) b nd) nd
    else if isAtom v || v.isLambda then
      normalizeCore (b.instantiate1 v)
    else
      let v' := normalizeCore v
      if v' == v then
        let b' := normalizeCore b
        if b'.hasLooseBVar 0 then .letE n t v' b' nd else b'.lowerLooseBVars 1 1
      else
        normalizeCore (.letE n t v' b nd)
  | .proj ``Prod 0 xy => projCase 0 xy fun _ => .proj ``Prod 0
  | .proj ``Prod 1 xy => projCase 1 xy fun _ => .proj ``Prod 1
  | .lam n t b bi => .lam n t (normalizeCore b) bi
  | .mdata d e => .mdata d (normalizeCore e)
  -- `e@ (…)`, with the space: NumLean's kernel notation declares the token `@(`, so `e@(…)` does not parse
  | e@ (.app f x) =>
    -- an atom is not entered: a numeral's instance is no program (`zeroProj?`'s mentions the pair)
    if isAtom e then e
    else if e.isAppOfArity ``Prod.fst 3 then projCase 0 x fun k => .app (f.liftLooseBVars 0 k)
    else if e.isAppOfArity ``Prod.snd 3 then projCase 1 x fun k => .app (f.liftLooseBVars 0 k)
    else if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      applyUnder (normalizeCore (mkAppN e.getAppFn (args.extract 0 3)))
        #[normalizeCore args[3]!, normalizeCore args[4]!]
    else
      let f' := normalizeCore f
      let x' := normalizeCore x
      match f', x' with
      | .letE n t v b nd, x => normalizeCore (.letE n t v (.app b (x.liftLooseBVars 0 1)) nd)
      | f, .letE n t v b nd => normalizeCore (.letE n t v (.app (f.liftLooseBVars 0 1) b) nd)
      | _, _ => if f == f' && x == x' then e else normalizeCore (.app f' x')
  | e => e
where
  /-- The `i`-th projection of the pair `xy`; `rebuild k` applies it under `k` new binders. -/
  projCase (i : Nat) (xy : Expr) (rebuild : Nat → Expr → Expr) : Expr :=
    let xy' := normalizeCore xy
    if xy'.isAppOfArity ``Prod.mk 4 then xy'.getArg! (2 + i)
    else if let some z := zeroProj? i xy' then z
    else match xy' with
      | .letE n t v b nd => normalizeCore (.letE n t v (rebuild 1 b) nd)
      | xy' => rebuild 0 xy'

/-- The canonical form for comparison: binder names `_`, binder infos default, `letE` nondep
false, `mdata` stripped, `Prod.fst X Y p` / `Prod.snd X Y p` as `.proj Prod 0/1 p`, a zero numeral without
its instance and levels. -/
partial def canon (e : Expr) : Expr :=
  let n := Name.mkSimple "_"
  match e with
  | .app (.app (.app (.const ``OfNat.ofNat _) T) z@ (.lit (.natVal 0))) _ =>
    mkApp2 (mkConst ``OfNat.ofNat) (canon T) z
  | .lam _ t b _ => .lam n (canon t) (canon b) .default
  | .forallE _ t b _ => .forallE n (canon t) (canon b) .default
  | .letE _ t v b _ => .letE n (canon t) (canon v) (canon b) false
  | .mdata _ e => canon e
  | .proj s i e => .proj s i (canon e)
  | .app f x =>
    if e.isAppOfArity ``Prod.fst 3 then .proj ``Prod 0 (canon x)
    else if e.isAppOfArity ``Prod.snd 3 then .proj ``Prod 1 (canon x)
    else .app (canon f) (canon x)
  | e => e

/-- Equality up to binder names and the presentation of projections. -/
def agree (a b : Expr) : Bool := canon a == canon b

def elabFn (stx : TSyntax `term) : MetaM Expr :=
  Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)

/-- `input` normalizes to `expected`, and normalizing again changes nothing. -/
def check (name : String) (input expected : TSyntax `term) : MetaM Unit := do
  let r := normalizeCore (← elabFn input)
  let x ← elabFn expected
  Meta.check r
  unless agree r x do throwError "{name}: got{indentExpr r}\nbut expected{indentExpr x}"
  unless agree (normalizeCore r) r do
    throwError "{name}: not idempotent:{indentExpr r}\n{indentExpr (normalizeCore r)}"

-- rule 1: a nested let in a value is hoisted
#eval show MetaM Unit from do
  check "nested let"
    (← `(fun x : ℝ => let a := (let b := x * x; b + x); a * a))
    (← `(fun x : ℝ => let b := x * x; let a := b + x; a * a))
  check "nested let, twice"
    (← `(fun x : ℝ => let a := (let b := (let c := x * x; c + x); b * x); a + a))
    (← `(fun x : ℝ => let c := x * x; let b := c + x; let a := b * x; a + a))

-- rule 2: a pair is split, `p ↦ (p₁, p₂)`
#eval show MetaM Unit from do
  check "pair, both projections"
    (← `(fun x y : ℝ => let p := (x * y, x + y); p.1 * p.2))
    (← `(fun x y : ℝ => let p₁ := x * y; let p₂ := x + y; p₁ * p₂))
  check "pair, one projection"
    (← `(fun x y : ℝ => let p := (x * y, x + y); p.2 * p.2))
    (← `(fun x y : ℝ => let p₂ := x + y; p₂ * p₂))
  check "pair, escapes"
    (← `(fun x y : ℝ => let p := (x * y, x + y); Prod.swap p))
    (← `(fun x y : ℝ => let p₁ := x * y; let p₂ := x + y; Prod.swap (p₁, p₂)))
  check "pair of atoms"
    (← `(fun x y : ℝ => let p := (x, y); (p.2, p.1)))
    (← `(fun x y : ℝ => (y, x)))

-- rule 3: a variable or a lambda is substituted
#eval show MetaM Unit from do
  check "variable"
    (← `(fun x : ℝ => let a := x; a * a))
    (← `(fun x : ℝ => x * x))
  check "lambda"
    (← `(fun x : ℝ => let g := fun z : ℝ => z + x; g (g x)))
    (← `(fun x : ℝ => let z := x + x; z + x))

-- rule 4: a beta redex in a value
#eval show MetaM Unit from do
  check "redex in a value"
    (← `(fun x u : ℝ => let a := (fun y : ℝ => y * y) u; a + x))
    (← `(fun x u : ℝ => let a := u * u; a + x))

-- rule 5: projections of a known pair, lets hoisted out of projections and applications
#eval show MetaM Unit from do
  check "projection of a pair"
    (← `(fun x y : ℝ => ((x * y, x + y) : ℝ × ℝ).1 + ((x * y, x + y) : ℝ × ℝ).2))
    (← `(fun x y : ℝ => x * y + (x + y)))
  check "let hoisted out of a projection"
    (← `(fun x : ℝ => (let a := x * x; (a, a + x) : ℝ × ℝ).2))
    (← `(fun x : ℝ => let a := x * x; a + x))
  check "let hoisted out of an application"
    (← `(fun (x : ℝ) (f : ℝ → ℝ) => f (let a := x * x; a + 1)))
    (← `(fun (x : ℝ) (f : ℝ → ℝ) => let a := x * x; f (a + 1)))
  check "let hoisted, left to right"
    (← `(fun (x : ℝ) => (let a := x * x; a) + (let b := x + 1; b)))
    (← `(fun (x : ℝ) => let a := x * x; let b := x + 1; a + b))
  -- the same with a `.proj`
  let .lam n t (.lam n' t' body _) _ ← elabFn (← `(fun x y : ℝ => ((x * y, x + y) : ℝ × ℝ)))
    | throwError "pair"
  let r := normalizeCore (.lam n t (.lam n' t' (mkProj ``Prod 1 body) .default) .default)
  unless agree r (← elabFn (← `(fun x y : ℝ => x + y))) do throwError "a .proj of a pair: {r}"

-- the type arguments of `Prod.fst` / `Prod.snd` mention a bound variable (`check` type-checks)
#eval show MetaM Unit from do
  check "fst, dependent type"
    (← `(fun (n : Nat) (g : Fin n → Fin n × Fin n) (i : Fin n) => Prod.fst (let a := g i; a)))
    (← `(fun (n : Nat) (g : Fin n → Fin n × Fin n) (i : Fin n) => let a := g i; Prod.fst a))
  check "snd, dependent type"
    (← `(fun (n : Nat) (g : Fin n → Fin n × Fin n) (i : Fin n) => Prod.snd (let a := g i; a)))
    (← `(fun (n : Nat) (g : Fin n → Fin n × Fin n) (i : Fin n) => let a := g i; Prod.snd a))

-- rule 6: an unused binding is dropped
#eval show MetaM Unit from do
  check "unused"
    (← `(fun x : ℝ => let a := x * x; x + 1))
    (← `(fun x : ℝ => x + 1))
  check "unused after a projection"
    (← `(fun x : ℝ => let a := x * x; let b := x + 1; (a, b).1))
    (← `(fun x : ℝ => let a := x * x; a))

-- departure (a): a numeral is an atom
#eval show MetaM Unit from do
  check "numeral"
    (← `(fun x : ℝ => let c : ℝ := 2; x * c + c))
    (← `(fun x : ℝ => x * 2 + 2))

-- departure (d): a projection of a zero pair is the component's zero, an atom
#eval show MetaM Unit from do
  check "projection of a zero pair"
    (← `(fun x : ℝ => let a := (0 : ℝ × ℝ).1; a + x))
    (← `(fun x : ℝ => (0 : ℝ) + x))
  check "projection chain of a zero pair"
    (← `(fun x : ℝ => let a := (0 : ℝ × ℝ × ℝ).2; a.1 + x))
    (← `(fun x : ℝ => (0 : ℝ) + x))

-- departure (b): the branches of `ite` are scopes, the condition is strict
#eval show MetaM Unit from do
  check "ite"
    (← `(fun x : ℝ => @ite ℝ (let t := x * x; t < 1) (Classical.propDecidable (x * x < 1))
      (let u := x + 1; u * u) x))
    (← `(fun x : ℝ => let t := x * x; @ite ℝ (t < 1) (Classical.propDecidable (x * x < 1))
      (let u := x + 1; u * u) x))
  check "ite, let in the branch only"
    (← `(fun x : ℝ => let a := x * x; @ite ℝ (a < 1) (Classical.propDecidable (a < 1))
      (let u := a + 1; u * u) (let w := a + 2; w)))
    (← `(fun x : ℝ => let a := x * x; @ite ℝ (a < 1) (Classical.propDecidable (a < 1))
      (let u := a + 1; u * u) (let w := a + 2; w)))

-- departure (c): a non-atomic argument is shared
#eval show MetaM Unit from do
  check "shared argument"
    (← `(fun x : ℝ => (fun y : ℝ => y + y) (x * x)))
    (← `(fun x : ℝ => let y := x * x; y + y))
  check "shared argument, two parameters"
    (← `(fun x : ℝ => (fun (y z : ℝ) => y * z) (x * x) (x + 1)))
    (← `(fun x : ℝ => let y := x * x; let z := x + 1; y * z))
  check "pair argument"
    (← `(fun x : ℝ => (fun p : ℝ × ℝ => p.1 + p.2) (x * x, x)))
    (← `(fun x : ℝ => x * x + x))

end NumLeanADTests.Oracle

end
