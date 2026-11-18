module

public meta import Lean
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import NumLeanAD.AD.HasVecFwdFDeriv
public import NumLeanAD.Meta.Notation.LetPrime
public import NumLeanAD.Meta.Tactic.DataSynth.Simproc
public import NumLeanAD.Rules.NumLean.SimpAttr
public import NumLeanAD.Rules.NumLean.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import NumLean.Meta.RewriteBy
public import NumLeanAD.Meta.Tactic.Assuming
public import NumLeanAD.Rules.NumLean.Basic

/-!
# Derivative notation: `∂`, `∂>`, `<∂`, `∇`

The notation of old SciLean (`SciLean/Analysis/Calculus/Notation/`), over NumLeanAD's
`fwdFDeriv` and `revFDeriv`:

| notation | means |
|---|---|
| `∂ x, f x` | `fderiv K (fun x => f x)` (`deriv` when `x` is a scalar) |
| `∂> x, f x` | `fwdFDeriv K (fun x => f x)`: `fun x dx => (f x, ∂f x dx)` |
| `<∂ x, f x` | `revFDeriv K (fun x => f x)`: `fun x => (f x, fun dy => (∂f x)† dy)` |
| `∇ x, f x` | `fun x => (revFDeriv K f x).2 1`, the gradient of a scalar function |

with the scalar `K` set once per file or section by `set_default_scalar K`. Each takes the
function directly (`<∂ f`, `<∂ f x`), or binders like a `fun`:

* `<∂ x, b`, `<∂ x : X, b`: the derivative as a function of the point;
* `<∂ (x := a), b`: at the point `a`; `∂> (x := a; da), b`: also in the direction `da`;
* `∇ (x := a) (y := b), f x y`: several variables at once, the derivative in the pair `(x, y)`
  at `(a, b)` (the gradient is a pair).

The variants `∂>!`, `<∂!`, `∇!` also compute: they are the same term followed by
`rewrite_by autodiff`, the conv tactic that runs the AD engine (`revFDeriv_simproc`, …).

**The scalar as a real field.** A derivative needs the scalar `K` to be a real field (`RCLike K`).
The notation looks at the context:

* `RCLike K` is an instance (`ℝ`): nothing is added;
* `[ToReal K] [LawfulRealModelOps K]` are in context (a theorem about a generic program): every
  form gets `letI := rclikeOfOps K`, the instance built from them;
* only `[RealModelOps K Ks]` (a program that runs at `Float64`): the `!` forms compute under
  `assuming lawful K in …`, and `assuming` checks that the computed program does not depend on the
  lawful assumptions; a plain form is an error, since an uncomputed derivative would depend on them
  and not be computable.

So a program is `def g … := ∇! (x' := x), f x'` and a fact about it is
`theorem … [ToReal R] [LawfulRealModelOps R] : g … = ∇ (x' := x), f x'`, with no `assuming` or
`letI` written by hand.
-/

public meta section

namespace NumLeanAD.Notation

open Lean

/-- `defaultScalar%`: the scalar set by `set_default_scalar`, which the derivative notation uses. -/
syntax "defaultScalar%" : term

macro_rules | `(defaultScalar%) => Macro.throwError "\
  This expression uses notation that needs the default scalar (`∂`, `∂>`, `<∂`, `∇`). Set it with \
  \n\n  set_default_scalar R\n\nwhere `R` is the scalar of the derivatives (`ℝ`, or a variable \
  `{R : Type} [RealModelOps R Rs]` of a generic program)."

/-- `set_default_scalar K`: the scalar `K` of the derivative notation (`∂`, `∂>`, `<∂`, `∇`) in the
rest of the file or section.

```
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R
```
-/
macro "set_default_scalar " k:term : command =>
  `(local macro_rules | `(defaultScalar%) => do pure (← `($k)).raw)

open Lean.Parser.Tactic.Conv in
/-- `assuming lawful R in t rewrite_by conv`: `assuming` with the lawful view of the real scalar
`R`, short for

```
assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in t rewrite_by conv
```

Computes `t` (typically a derivative, which needs `R` to be a real field) treating `R` as one, and
checks that the result is a program over `R`'s operations only, which runs at `Float64`. The `!`
derivative notation (`∇!`, `<∂!`, `∂>!`) adds it by itself when the context has only
`[RealModelOps R Rs]`. -/
syntax (name := assumingLawful)
  "assuming " &"lawful " term:max " in " term:2 (" rewrite_by " convSeq)? : term

macro_rules
  | `(assuming lawful $R in $t rewrite_by $cs) =>
    `(assuming [NumLean.ToReal $R] [NumLean.LawfulRealModelOps $R]
        (_ : RCLike $R := NumLeanAD.rclikeOfOps $R) in $t rewrite_by $cs)
  | `(assuming lawful $R in $t) =>
    `(assuming [NumLean.ToReal $R] [NumLean.LawfulRealModelOps $R]
        (_ : RCLike $R := NumLeanAD.rclikeOfOps $R) in $t)

/-- The type of a variable of the derivative notation: `x : X`. -/
syntax diffBinderType := " : " term
/-- The point (and for `∂`, `∂>` the direction) of a variable: `x := a` or `x := a; da`. -/
syntax diffBinderValue := " := " term (" ; " term)?
/-- A variable of the derivative notation: `x`, `x : X`, `x := a` or `x := a; da`. -/
syntax diffBinder := ident (diffBinderType <|> diffBinderValue)?

/-- `∂ f`, `∂ x, f x`, `∂ (x := a; dx), f x`: the Fréchet derivative `fderiv K f`, or `deriv f` when
the variable is the scalar. -/
syntax (name := derivNotation) "∂ " term:66 : term
@[inherit_doc derivNotation] syntax "∂ " diffBinder ", " term:66 : term
@[inherit_doc derivNotation] syntax "∂ " ("(" diffBinder ")")+ ", " term:66 : term

/-- `∂! x, f x`, `∂! (x := a), f x`, `∂! (x := a; dx), f x`, `∂! f`: the derivative computed, by
forward mode. For a scalar variable the direction is `1`, so `∂! (x : Float), x ^ 2` is the
derivative function `fun x => 2 * x` (in the engine's form); with `(x := a; dx)` it is the
directional derivative `∂f a dx` of a variable of any type. It is the second component of
`∂>! …`. -/
syntax (name := derivBangNotation) "∂! " term:66 : term
@[inherit_doc derivBangNotation] syntax "∂! " diffBinder ", " term:66 : term
@[inherit_doc derivBangNotation] syntax "∂! " ("(" diffBinder ")")+ ", " term:66 : term

/-- `∂> f`, `∂> x, f x`, `∂> (x := a; dx), f x`: forward mode, `fwdFDeriv K f`, the value and the
directional derivative together, `fun x dx => (f x, ∂f x dx)`. `∂>!` also computes it. -/
syntax (name := fwdDerivNotation) "∂> " term:66 : term
@[inherit_doc fwdDerivNotation] syntax "∂> " diffBinder ", " term:66 : term
@[inherit_doc fwdDerivNotation] syntax "∂> " ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc fwdDerivNotation] syntax "∂>! " term:66 : term
@[inherit_doc fwdDerivNotation] syntax "∂>! " diffBinder ", " term:66 : term
@[inherit_doc fwdDerivNotation] syntax "∂>! " ("(" diffBinder ")")+ ", " term:66 : term

/-- `<∂ f`, `<∂ x, f x`, `<∂ (x := a), f x`: reverse mode, `revFDeriv K f`, the value and the
pullback, `fun x => (f x, fun dy => (∂f x)† dy)`. `<∂!` also computes it. -/
syntax (name := revDerivNotation) "<∂ " term:66 : term
@[inherit_doc revDerivNotation] syntax "<∂ " diffBinder ", " term:66 : term
@[inherit_doc revDerivNotation] syntax "<∂ " ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc revDerivNotation] syntax "<∂! " term:66 : term
@[inherit_doc revDerivNotation] syntax "<∂! " diffBinder ", " term:66 : term
@[inherit_doc revDerivNotation] syntax "<∂! " ("(" diffBinder ")")+ ", " term:66 : term

/-- `∇ f`, `∇ x, f x`, `∇ (x := a), f x`: the gradient of a scalar function,
`(revFDeriv K f a).2 1`. Several variables, `∇ (x := a) (y := b), f x y`, give the gradient in the
pair `(x, y)`, a pair. `∇!` also computes it:

```
def gradient (A : R^[n, n]) (x : R^[n]) : R^[n] := ∇! (x' := x), (A *ᵥ x').dot x'
```
-/
syntax (name := gradNotation) "∇ " term:66 : term
@[inherit_doc gradNotation] syntax "∇ " diffBinder ", " term:66 : term
@[inherit_doc gradNotation] syntax "∇ " ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc gradNotation] syntax "∇! " term:66 : term
@[inherit_doc gradNotation] syntax "∇! " diffBinder ", " term:66 : term
@[inherit_doc gradNotation] syntax "∇! " ("(" diffBinder ")")+ ", " term:66 : term

/-- `(assuming := (h : P) …)`: hypotheses of the derivative's rules (the `(assuming := …)` facts of
`autodiff` primitives), supplied to the computation, which must not depend on them (`assuming`). -/
syntax adAssuming := atomic(" (" "assuming" " := ") bracketedBinder+ ")"

@[inherit_doc gradNotation] syntax "∇! " adAssuming ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc revDerivNotation] syntax "<∂! " adAssuming ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc fwdDerivNotation] syntax "∂>! " adAssuming ("(" diffBinder ")")+ ", " term:66 : term

/-- `∇!! …`, `<∂!! …`, `∂>!! …`, `jacobian!!% …`: the unsafe forms, the `!` forms with the side
conditions that nothing proves closed by `sorry` (`data_synth.sorrySides`, as `autodiff`'s
`(unsafe := true)`): the program is computed as by the `!` form, but its equation with the
derivative has a `sorry` (reported by Lean as such). -/
syntax (name := unsafeNotation) "∇!! " (adAssuming)? ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc unsafeNotation] syntax "<∂!! " (adAssuming)? ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc unsafeNotation] syntax "∂>!! " (adAssuming)? ("(" diffBinder ")")+ ", " term:66 : term

/-- `jacobian!% (x := a), f x`: the Jacobian of `f` at `a : K^[n]`, computed, as the tensor
`J : K^[…, n]` (the output's index, then the input's: `J[j, c] = ∂ f_j / ∂ x_c`): vectorized forward
mode (`vecFwdFDeriv`) at the identity batch, the value once and the `n` tangents together. With
`(assuming := (h : P) …)` the hypotheses of the rules. `jacobian!!% …` is the unsafe form. -/
syntax (name := jacobianNotation) "jacobian!% " (adAssuming)? "(" diffBinder ")" ", " term:66 : term
@[inherit_doc jacobianNotation]
syntax "jacobian!!% " (adAssuming)? "(" diffBinder ")" ", " term:66 : term

/-- `(let x := v; b).1`, `(let x := v; b).2`, with the arguments of the projection when it is a
function: the projection (and its arguments) moved inside the `let`s, definitionally, so that it
meets the pair at the end of the telescope. The step after the AD engine that brings
`(revFDeriv K f a).2 1` to the pullback's body at `1`, keeping the shared `let`s (not `zeta`). -/
dsimproc_decl letProj (Prod.snd _) := fun e => do
  let args := e.getAppArgs
  unless e.isAppOf ``Prod.snd || e.isAppOf ``Prod.fst do return .continue
  unless args.size ≥ 3 do return .continue
  let p := args[2]!.consumeMData
  let .letE n t v b nd := p | return .continue
  let head := mkAppN e.getAppFn (args.extract 0 2)
  return .visit (.letE n t v (mkAppN (mkApp head b)
    ((args.extract 3 args.size).map (·.liftLooseBVars 0 1))) nd)

/-- `letProj` for `Prod.fst`. -/
dsimproc_decl letProjFst (Prod.fst _) := fun e => do
  let args := e.getAppArgs
  unless e.isAppOf ``Prod.fst && args.size ≥ 3 do return .continue
  let p := args[2]!.consumeMData
  let .letE n t v b nd := p | return .continue
  let head := mkAppN e.getAppFn (args.extract 0 2)
  return .visit (.letE n t v (mkAppN (mkApp head b)
    ((args.extract 3 args.size).map (·.liftLooseBVars 0 1))) nd)

/-- `(let x := v; f) a`: the application moved inside the `let`s, `let x := v; f a`, definitionally
(then `f a` beta-reduces when `f` is a lambda). The pullback of several variables is such a
telescope, `(let y := …; fun dy => …) 1`. Matched on any term (the head of the application is a
`let`, which has no key of its own); run only by the final step of `autodiff`. -/
dsimproc_decl letApp (_) := fun e => do
  let .letE n t v b nd := e.getAppFn.consumeMData | return .continue
  unless e.isApp do return .continue
  return .visit (.letE n t v (mkAppN b (e.getAppArgs.map (·.liftLooseBVars 0 1))) nd)

/-- `autodiff` (conv): compute the derivatives in the term with the AD engine.

Unfolds the `@[ad_inline]` helpers and brings `for_all_fast` loops to the engine's form
(`for_all_simp`), then rewrites every `revFDeriv`, `fwdFDeriv`, `revFDerivUpdate` to the
synthesized program (`revFDeriv_simproc`, …), tidies the scalar arithmetic (`ops_simp`) and
reduces a projection or application of the computed program (`(revFDeriv K f a).2 1` to the
pullback's body at `1`, the `let`s kept); side conditions are tried with `scalar_ne_zero`. It is what `<∂!`, `∂>!` and `∇!` run:
`<∂! x, f x` is `(<∂ x, f x) rewrite_by autodiff`. -/
syntax (name := convAutodiff) "autodiff" : conv

macro_rules
  | `(conv| autodiff) => `(conv| (
      (try simp -zeta only [for_all_simp, ad_inline])
      simp -zeta (disch := scalar_ne_zero) only [NumLeanAD.revFDeriv_simproc,
        NumLeanAD.fwdFDeriv_simproc, NumLeanAD.revFDerivUpdate_simproc,
        NumLeanAD.vecFwdFDeriv_simproc, ops_simp]
      (try simp -zeta only [NumLeanAD.Notation.letProj, NumLeanAD.Notation.letProjFst,
        NumLeanAD.Notation.letApp, ops_simp])))

/-- A variable of the notation, taken apart. -/
structure DiffVar where
  x : Ident
  ty? : Option Term
  val? : Option Term
  dir? : Option Term
  deriving Inhabited

def DiffVar.ofSyntax (b : TSyntax ``diffBinder) : MacroM DiffVar :=
  match b with
  | `(diffBinder| $x:ident) => pure ⟨x, none, none, none⟩
  | `(diffBinder| $x:ident : $t) => pure ⟨x, some t, none, none⟩
  | `(diffBinder| $x:ident := $v) => pure ⟨x, none, some v, none⟩
  | `(diffBinder| $x:ident := $v ; $d) => pure ⟨x, none, some v, some d⟩
  | _ => Macro.throwUnsupported

/-- All or none of the variables give `get`: the right-nested tuple of them, or `none`. -/
def tupleOf (vs : Array DiffVar) (get : DiffVar → Option Term) (what : String) :
    MacroM (Option Term) := do
  let some ts := vs.mapM get
    | if vs.any (get · |>.isSome) then
        Macro.throwError s!"derivative notation: give the {what} of every variable or of none"
      else return none
  if h : ts.size = 1 then return some ts[0]
  let rest := ts.extract 1 ts.size
  `(($(ts[0]!), $rest,*))

/-- The function of the variables `vs` with body `b`, and its point and direction if given:
one variable is `fun x => b`; several are one variable of the product, `fun p => let x := p.1; let y := p.2; b`. -/
def lambdaOf (vs : Array DiffVar) (b : Term) : MacroM (Term × Option Term × Option Term) := do
  let val? ← tupleOf vs (·.val?) "point"
  let dir? ← tupleOf vs (·.dir?) "direction"
  if h : vs.size = 1 then
    let v := vs[0]
    let f ← match v.ty? with
      | some t => `(fun ($v.x : $t) => $b)
      | none => `(fun $v.x:ident => $b)
    return (f, val?, dir?)
  let tys ← vs.mapM fun v => match v.ty? with | some t => pure t | none => `(_)
  let T ← tys.pop.foldrM (fun t acc => `($t × $acc)) tys.back!
  -- `x₀ := p.1`, `x₁ := p.2.1`, …, the last `p.2.….2`: the right-nested tuple's components
  let p ← `(p)
  let mut body := b
  for h : k in [0:vs.size] do
    let i := vs.size - 1 - k
    let mut proj : Term := p
    for _ in [0:i] do proj ← `(Prod.snd $proj)
    if i < vs.size - 1 then proj ← `(Prod.fst $proj)
    body ← `(let $(vs[i]!.x):ident := $proj; $body)
  let f ← `(fun ($p : $T) => $body)
  return (f, val?, dir?)

/-- `head f val? dir?` applied to the given point and direction. -/
def applyTo (f : Term) (args : Array (Option Term)) : MacroM Term := do
  let args := args.filterMap id
  `($f $args*)

macro_rules
  | `(∂ $x:diffBinder, $b) => do
    let (f, v?, d?) ← lambdaOf #[← DiffVar.ofSyntax x] b
    `(∂ $(← applyTo f #[v?, d?]))
  | `(∂ $[($xs)]*, $b) => do
    let (f, v?, d?) ← lambdaOf (← xs.mapM DiffVar.ofSyntax) b
    `(∂ $(← applyTo f #[v?, d?]))
  | `(∂> $x:diffBinder, $b) => do
    let (f, v?, d?) ← lambdaOf #[← DiffVar.ofSyntax x] b
    `(∂> $(← applyTo f #[v?, d?]))
  | `(∂> $[($xs)]*, $b) => do
    let (f, v?, d?) ← lambdaOf (← xs.mapM DiffVar.ofSyntax) b
    `(∂> $(← applyTo f #[v?, d?]))
  | `(<∂ $x:diffBinder, $b) => do
    let (f, v?, _) ← lambdaOf #[← DiffVar.ofSyntax x] b
    `(<∂ $(← applyTo f #[v?]))
  | `(<∂ $[($xs)]*, $b) => do
    let (f, v?, _) ← lambdaOf (← xs.mapM DiffVar.ofSyntax) b
    `(<∂ $(← applyTo f #[v?]))
  | `(∇ $x:diffBinder, $b) => do
    let (f, v?, _) ← lambdaOf #[← DiffVar.ofSyntax x] b
    `(∇ $(← applyTo f #[v?]))
  | `(∇ $[($xs)]*, $b) => do
    let (f, v?, _) ← lambdaOf (← xs.mapM DiffVar.ofSyntax) b
    `(∇ $(← applyTo f #[v?]))

/-- How a scalar `K` can be read as a real field, which `fderiv`, `fwdFDeriv`, `revFDeriv` need. -/
inductive ScalarView where
  /-- `RCLike K` is an instance (`ℝ`, or after `letI := rclikeOfOps K`). -/
  | rclike
  /-- `[ToReal K] [LawfulRealModelOps K]` are in context: `rclikeOfOps K` builds `RCLike K`. -/
  | lawful
  /-- Only the operations (`[RealModelOps K Ks]`): a program that runs at `Float64`. -/
  | ops

open Elab Term Meta in
def scalarView (K : Expr) : TermElabM ScalarView := do
  -- `mkAppOptM`: the class's trailing instance arguments (`LawfulRealModelOps R` takes
  -- `[RealModelOps R Rs] [ToReal R]` after `R`) are synthesized too
  let has (c : Name) (nargs : Nat) : TermElabM Bool := do
    try return (← synthInstance? (← mkAppOptM c (#[some K] ++ .replicate nargs none))).isSome
    catch _ => return false
  if ← has ``RCLike 0 then return .rclike
  if (← has ``NumLean.ToReal 0) && (← has ``NumLean.LawfulRealModelOps 3) then return .lawful
  return .ops

open Elab Term Meta in
/-- Elaborates the derivative term `t` (of the notation `form`) at the default scalar: as it is
when the scalar is a real field, under `letI := rclikeOfOps K` when the lawful classes are in
context, an error otherwise (a derivative of a program over the operations only would depend on
assumptions and not be computable; the `!` form computes it). -/
def elabAtScalar (form : String) (t : Term) : TermElabM Expr := do
  let sK ← `(defaultScalar%)
  let K ← elabTerm sK none
  match ← scalarView K with
  | .rclike => elabTerm t none
  | .lawful => elabTerm (← `(letI := NumLeanAD.rclikeOfOps $sK; $t)) none
  | .ops => throwError "{form}: a derivative needs the scalar `{K}` to be a real field, and here it \
      has only its operations (no `RCLike {K}`, no `[ToReal {K}] [LawfulRealModelOps {K}]` to build \
      one from). To compute a program, use the `!` form ({form}! …), which computes the derivative \
      under the lawful assumptions and checks that the program does not depend on them; to state a \
      fact about the derivative, add `[ToReal {K}] [LawfulRealModelOps {K}]` to the context."

open Elab Term Meta in
/-- Elaborates the `!` form of the derivative term `s`: `s rewrite_by autodiff`, and at a scalar
with only its operations inside `assuming lawful K in …`, so that the computed program is free of
the lawful assumptions (checked by `assuming`). -/
def elabComputing (s : Term) (hyps : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[])
    (allowSorry : Bool := false) : TermElabM Expr := do
  let sK ← `(defaultScalar%)
  let K ← elabTerm sK none
  let t ← match ← scalarView K with
    | .ops =>
      `(assuming [NumLean.ToReal $sK] [NumLean.LawfulRealModelOps $sK] $hyps*
          (_ : RCLike $sK := NumLeanAD.rclikeOfOps $sK) in ($s) rewrite_by autodiff)
    | _ =>
      if hyps.isEmpty then `(($s) rewrite_by autodiff)
      else `(assuming $hyps* in ($s) rewrite_by autodiff)
  if allowSorry then
    withOptions (fun o => o.set `data_synth.sorrySides true) <| elabTerm t none
  else elabTerm t none

/-- The hypotheses of an `(assuming := …)` clause. -/
def adAssumingBinders (a? : Option (TSyntax ``adAssuming)) :
    Array (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  match a? with
  | some a => (a.raw[3].getArgs.map (⟨·⟩))
  | none => #[]

open Elab Term Meta in
/-- `jacobian!% (x := a), b`: `(vecFwdFDeriv K (Fin n) (fun x => b) a eyeₙ).2` for `a : K^[n]`,
computed (`elabComputing`). -/
def elabJacobian (x : TSyntax ``diffBinder) (b : Term)
    (hyps : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (allowSorry : Bool) :
    TermElabM Expr := do
  let v ← liftMacroM <| DiffVar.ofSyntax x
  let some a := v.val? | throwError "jacobian!%: give the point, `jacobian!% (x := a), f x`"
  let (f, _, _) ← liftMacroM <| lambdaOf #[{ v with val? := none, dir? := none }] b
  -- the input's length `n` from the point's type `K^[n]`
  let ae ← withoutPostponing <| elabTerm a none
  let A ← whnfR (← instantiateMVars (← inferType ae))
  let some I := (if A.isAppOf ``NumLean.Tensor then A.getAppArgs[1]? else none)
    | throwError "jacobian!%: the variable must be a vector `K^[n]`, not{indentExpr A}"
  let I ← whnfR I
  let some n := (if I.isAppOfArity ``Fin 1 then some I.appArg! else none)
    | throwError "jacobian!%: the variable must be indexed by `Fin n`, not{indentExpr I}"
  let sn ← exprToSyntax n
  let s ← `((NumLeanAD.vecFwdFDeriv defaultScalar% (Fin $sn) $f $a
      (NumLean.Tensor.ofFn fun ij : Fin $sn × Fin $sn =>
        if ij.1 = ij.2 then (1 : defaultScalar%) else 0)).2)
  elabComputing s hyps allowSorry

open Elab Term Meta in
/-- `∂! vars, b`: the tangent of `∂> vars, b`, in the direction `1` when none is given (a scalar
variable), as a function of the point when no point is given. -/
def elabDerivBang (vs : Array DiffVar) (b : Term) : TermElabM Expr := do
  let (f, v?, d?) ← liftMacroM <| lambdaOf vs b
  let d ← match d? with | some d => pure d | none => `(1)
  match v? with
  | some v => elabComputing (← `((∂> $f $v $d).2))
  | none => elabComputing (← `(fun (x : defaultScalar%) => (∂> $f x $d).2))

open Elab Term Meta in
elab_rules : term
  | `(∂ $f $x $xs*) => do
    let K ← elabTerm (← `(defaultScalar%)) none
    let X ← inferType (← elabTerm x none)
    if (← isDefEq K X) then elabAtScalar "∂" (← `(deriv $f $x $xs*))
    else
      let sX ← exprToSyntax X
      elabAtScalar "∂" (← `(fderiv defaultScalar% (E := $sX) $f $x $xs*))
  | `(∂ $f) => do
    let K ← elabTerm (← `(defaultScalar%)) none
    let fe ← withoutPostponing <| elabTerm f none
    let some (X, _) := (← whnfR (← inferType fe)).arrow? | throwUnsupportedSyntax
    if (← isDefEq K X) then elabAtScalar "∂" (← `(deriv $f))
    else elabAtScalar "∂" (← `(fderiv defaultScalar% $f))
  | `(∂> $f $x $xs*) => do
    let sX ← exprToSyntax (← inferType (← elabTerm x none))
    elabAtScalar "∂>" (← `(NumLeanAD.fwdFDeriv defaultScalar% (X := $sX) $f $x $xs*))
  | `(∂> $f) => do elabAtScalar "∂>" (← `(NumLeanAD.fwdFDeriv defaultScalar% $f))
  | `(<∂ $f $x $xs*) => do
    let sX ← exprToSyntax (← inferType (← elabTerm x none))
    elabAtScalar "<∂" (← `(NumLeanAD.revFDeriv defaultScalar% (X := $sX) $f $x $xs*))
  | `(<∂ $f) => do elabAtScalar "<∂" (← `(NumLeanAD.revFDeriv defaultScalar% $f))
  | `(∇ $f $x) => do
    let sX ← exprToSyntax (← inferType (← elabTerm x none))
    elabAtScalar "∇" (← `((NumLeanAD.revFDeriv defaultScalar% (X := $sX) $f $x).2 1))
  | `(∇ $f) => do
    elabAtScalar "∇" (← `(fun x => (NumLeanAD.revFDeriv defaultScalar% $f x).2 1))
  -- `∂!`: forward mode, the tangent; direction `1` at a scalar variable
  | `(∂! $x:diffBinder, $b) => do elabDerivBang #[← liftMacroM <| DiffVar.ofSyntax x] b
  | `(∂! $[($xs)]*, $b) => do elabDerivBang (← liftMacroM <| xs.mapM DiffVar.ofSyntax) b
  | `(∂! $f $x $xs*) => do
    let d ← if xs.isEmpty then `(1) else pure xs[0]!
    elabComputing (← `((∂> $f $x $d).2))
  | `(∂! $f) => do elabComputing (← `(fun (x : defaultScalar%) => (∂> $f x 1).2))
  -- the computing variants
  | `(∂>! $x:diffBinder, $b) => do elabComputing (← `(∂> $x:diffBinder, $b))
  | `(∂>! $[($xs)]*, $b) => do elabComputing (← `(∂> $[($xs)]*, $b))
  | `(∂>! $f) => do elabComputing (← `(∂> $f))
  | `(<∂! $x:diffBinder, $b) => do elabComputing (← `(<∂ $x:diffBinder, $b))
  | `(<∂! $[($xs)]*, $b) => do elabComputing (← `(<∂ $[($xs)]*, $b))
  | `(<∂! $f) => do elabComputing (← `(<∂ $f))
  | `(∇! $x:diffBinder, $b) => do elabComputing (← `(∇ $x:diffBinder, $b))
  | `(∇! $[($xs)]*, $b) => do elabComputing (← `(∇ $[($xs)]*, $b))
  | `(∇! $f) => do elabComputing (← `(∇ $f))
  -- with hypotheses
  | `(∇! $a:adAssuming $[($xs)]*, $b) => do
    elabComputing (← `(∇ $[($xs)]*, $b)) (adAssumingBinders a)
  | `(<∂! $a:adAssuming $[($xs)]*, $b) => do
    elabComputing (← `(<∂ $[($xs)]*, $b)) (adAssumingBinders a)
  | `(∂>! $a:adAssuming $[($xs)]*, $b) => do
    elabComputing (← `(∂> $[($xs)]*, $b)) (adAssumingBinders a)
  -- unsafe
  | `(∇!! $[$a:adAssuming]? $[($xs)]*, $b) => do
    elabComputing (← `(∇ $[($xs)]*, $b)) (adAssumingBinders a) (allowSorry := true)
  | `(<∂!! $[$a:adAssuming]? $[($xs)]*, $b) => do
    elabComputing (← `(<∂ $[($xs)]*, $b)) (adAssumingBinders a) (allowSorry := true)
  | `(∂>!! $[$a:adAssuming]? $[($xs)]*, $b) => do
    elabComputing (← `(∂> $[($xs)]*, $b)) (adAssumingBinders a) (allowSorry := true)
  -- the Jacobian
  | `(jacobian!% $[$a:adAssuming]? ($x:diffBinder), $b) => do
    elabJacobian x b (adAssumingBinders a) false
  | `(jacobian!!% $[$a:adAssuming]? ($x:diffBinder), $b) => do
    elabJacobian x b (adAssumingBinders a) true

end NumLeanAD.Notation
