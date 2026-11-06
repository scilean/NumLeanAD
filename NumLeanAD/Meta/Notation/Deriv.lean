module

public meta import Lean
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import NumLeanAD.Meta.Notation.LetPrime
public import NumLeanAD.Meta.Tactic.DataSynth.Simproc
public import NumLeanAD.Rules.NumLean.SimpAttr
public import NumLeanAD.Rules.NumLean.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import NumLean.Meta.RewriteBy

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
def gradient (A : R^[n, n]) (x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    ∇! (x' := x), (A *ᵥ x').dot x'
```
-/
syntax (name := gradNotation) "∇ " term:66 : term
@[inherit_doc gradNotation] syntax "∇ " diffBinder ", " term:66 : term
@[inherit_doc gradNotation] syntax "∇ " ("(" diffBinder ")")+ ", " term:66 : term
@[inherit_doc gradNotation] syntax "∇! " term:66 : term
@[inherit_doc gradNotation] syntax "∇! " diffBinder ", " term:66 : term
@[inherit_doc gradNotation] syntax "∇! " ("(" diffBinder ")")+ ", " term:66 : term

/-- `autodiff` (conv): compute the derivatives in the term with the AD engine.

Unfolds the `@[ad_inline]` helpers and brings `for_all_fast` loops to the engine's form
(`for_all_simp`), then rewrites every `revFDeriv`, `fwdFDeriv`, `revFDerivUpdate` to the
synthesized program (`revFDeriv_simproc`, …) and tidies the scalar arithmetic (`ops_simp`); side
conditions are tried with `scalar_ne_zero`. It is what `<∂!`, `∂>!` and `∇!` run:
`<∂! x, f x` is `(<∂ x, f x) rewrite_by autodiff`. -/
syntax (name := convAutodiff) "autodiff" : conv

macro_rules
  | `(conv| autodiff) => `(conv| (
      (try simp -zeta only [for_all_simp, ad_inline])
      simp -zeta (disch := scalar_ne_zero) only [NumLeanAD.revFDeriv_simproc,
        NumLeanAD.fwdFDeriv_simproc, NumLeanAD.revFDerivUpdate_simproc, ops_simp]))

/-- A variable of the notation, taken apart. -/
structure DiffVar where
  x : Ident
  ty? : Option Term
  val? : Option Term
  dir? : Option Term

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
one variable is `fun x => b`; several are one variable of the product, `fun p => let' (x, y) := p; b`. -/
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
  let xs := vs.map (·.x)
  let f ← `(fun (p : $T) => let' ($xs,*) := p; $b)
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
  -- the computing variants: the term, then `rewrite_by autodiff`
  | `(∂>! $x:diffBinder, $b) => `((∂> $x:diffBinder, $b) rewrite_by autodiff)
  | `(∂>! $[($xs)]*, $b) => `((∂> $[($xs)]*, $b) rewrite_by autodiff)
  | `(∂>! $f) => `((∂> $f) rewrite_by autodiff)
  | `(<∂! $x:diffBinder, $b) => `((<∂ $x:diffBinder, $b) rewrite_by autodiff)
  | `(<∂! $[($xs)]*, $b) => `((<∂ $[($xs)]*, $b) rewrite_by autodiff)
  | `(<∂! $f) => `((<∂ $f) rewrite_by autodiff)
  | `(∇! $x:diffBinder, $b) => `((∇ $x:diffBinder, $b) rewrite_by autodiff)
  | `(∇! $[($xs)]*, $b) => `((∇ $[($xs)]*, $b) rewrite_by autodiff)
  | `(∇! $f) => `((∇ $f) rewrite_by autodiff)

open Elab Term Meta in
elab_rules : term
  | `(∂ $f $x $xs*) => do
    let K ← elabTerm (← `(defaultScalar%)) none
    let X ← inferType (← elabTerm x none)
    if (← isDefEq K X) then elabTerm (← `(deriv $f $x $xs*)) none
    else
      let sX ← exprToSyntax X
      elabTerm (← `(fderiv defaultScalar% (E := $sX) $f $x $xs*)) none
  | `(∂ $f) => do
    let K ← elabTerm (← `(defaultScalar%)) none
    let fe ← withoutPostponing <| elabTerm f none
    let some (X, _) := (← whnfR (← inferType fe)).arrow? | throwUnsupportedSyntax
    if (← isDefEq K X) then elabTerm (← `(deriv $f)) none
    else elabTerm (← `(fderiv defaultScalar% $f)) none
  | `(∂> $f $x $xs*) => do
    let sX ← exprToSyntax (← inferType (← elabTerm x none))
    elabTerm (← `(NumLeanAD.fwdFDeriv defaultScalar% (X := $sX) $f $x $xs*)) none
  | `(∂> $f) => do elabTerm (← `(NumLeanAD.fwdFDeriv defaultScalar% $f)) none
  | `(<∂ $f $x $xs*) => do
    let sX ← exprToSyntax (← inferType (← elabTerm x none))
    elabTerm (← `(NumLeanAD.revFDeriv defaultScalar% (X := $sX) $f $x $xs*)) none
  | `(<∂ $f) => do elabTerm (← `(NumLeanAD.revFDeriv defaultScalar% $f)) none
  | `(∇ $f $x) => do
    let sX ← exprToSyntax (← inferType (← elabTerm x none))
    elabTerm (← `((NumLeanAD.revFDeriv defaultScalar% (X := $sX) $f $x).2 1)) none
  | `(∇ $f) => do
    elabTerm (← `(fun x => (NumLeanAD.revFDeriv defaultScalar% $f x).2 1)) none

end NumLeanAD.Notation
