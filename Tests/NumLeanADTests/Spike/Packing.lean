/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
import NumLeanAD

/-!
# Spike A: packing (`let_rule` with a product context) as explicit proof terms

For `fun x : ℝ => let y₁ := a₁ ⊙ b₁; …; let yₙ := aₙ ⊙ bₙ; yₙ` (`⊙` is `*` or `+`, every operand a
bound variable) one `HasFwdFDeriv.let_rule` per binding. After `k` bindings the context has the type
`T k`, with `T 0 = ℝ` and `T (k+1) = ℝ × T k`; `x` and the `yⱼ` are projection chains of the
context variable. Every rule is applied by `mkAppN` with all arguments given: no unification, no
`mkAppM`, no instance synthesis per binding (the instances of `T k` are built from the `Prod`
instances, looked up once). Smallest version: no memoization, no domain restriction.
-/

namespace NumLeanADTests.Spike.Packing

open Lean Meta

/-- A rule: the constant at universe level `0` and its conclusion with a loose bound variable for
each argument. -/
public structure Rule where
  const : Expr
  concl : Expr

public def Rule.mk' (n : Name) : MetaM Rule := do
  let ci ← getConstInfo n
  let us := ci.levelParams.map fun _ => Level.zero
  let ty := ci.type.instantiateLevelParams ci.levelParams us
  return { const := mkConst n us, concl := ty.getForallBodyMaxDepth ty.getNumHeadForalls }

/-- The proof `rule args` and the output function of its conclusion. -/
public def Rule.app (r : Rule) (args : Array Expr) : Expr × Expr :=
  (mkAppN r.const args, r.concl.appArg!.instantiateRev args)

structure Env where
  R : Expr
  rc : Expr
  nagR : Expr
  nsR : Expr
  /-- The context type `T k` and its two instances. -/
  T : Array Expr
  nag : Array Expr
  ns : Array Expr
  idR : Rule
  comp : Rule
  letR : Rule
  fstR : Rule
  sndR : Rule
  mulR : Rule
  addR : Rule

public def prodConst (n : Name) : Expr := mkConst n [0, 0]

/-- `snds[m]` is `snd^m c : T (k - m)`. -/
def Env.snds (E : Env) (k : Nat) (c : Expr) : Array Expr := Id.run do
  let mut snds := #[c]
  for m in [0:k] do snds := snds.push (mkApp3 (prodConst ``Prod.snd) E.R E.T[k-m-1]! snds[m]!)
  return snds

/-- Entry `j` (`0` is `x`, else `yⱼ`) of `c : T k`: a projection chain. -/
def Env.chains (E : Env) (k : Nat) (c : Expr) : Array Expr :=
  let snds := E.snds k c
  (Array.range (k + 1)).map fun j =>
    if j == 0 then snds[k]! else mkApp3 (prodConst ``Prod.fst) E.R E.T[j-1]! snds[k-j]!

/-- The function `fun c : T k => chain` for entry `j`, its `HasFwdFDeriv` proof and output
function: `id_rule` composed with one `comp_rule` per projection. -/
def Env.path (E : Env) (k j : Nat) : Expr × Expr × Expr := Id.run do
  let T := E.T; let nag := E.nag; let ns := E.ns
  let snds := E.snds k (.bvar 0)
  let lam := fun (b : Expr) => Expr.lam `c T[k]! b .default
  let mut acc := E.idR.app #[E.R, E.rc, T[k]!, nag[k]!, ns[k]!]
  -- projections `fst`/`snd` out of `T i`, applied to the chain `g : T k → T i`
  let step := fun (acc : Expr × Expr) (g : Expr) (fst : Bool) (i : Nat) =>
    let (pf, f') := acc
    let (proj, nm, Z, nagZ, nsZ) := if fst then (E.fstR, ``Prod.fst, E.R, E.nagR, E.nsR)
      else (E.sndR, ``Prod.snd, T[i-1]!, nag[i-1]!, ns[i-1]!)
    let fn := Expr.lam `p T[i]! (mkApp3 (prodConst nm) E.R T[i-1]! (.bvar 0)) .default
    let (spf, sf') := proj.app #[E.R, E.rc, E.R, E.nagR, E.nsR, T[i-1]!, nag[i-1]!, ns[i-1]!]
    E.comp.app #[E.R, E.rc, T[k]!, nag[k]!, ns[k]!, T[i]!, nag[i]!, ns[i]!, Z, nagZ, nsZ, g, fn,
      f', sf', spf, pf]
  for m in [1:k - j + 1] do
    acc := step acc (lam snds[m-1]!) false (k - m + 1)
  if j ≥ 1 then acc := step acc (lam snds[k-j]!) true j
  return (lam (E.chains k (.bvar 0))[j]!, acc)

/-- `fun T i₁ i₂ => (NormedAddCommGroup (ℝ × T), NormedSpace ℝ (ℝ × T))`, from instance synthesis
on a free `T`, once. -/
def prodInsts (R : Expr) : MetaM (Expr × Expr) :=
  withLocalDeclD `T (mkSort 1) fun T => do
  withLocalDeclD `i₁ (← mkAppOptM ``NormedAddCommGroup #[T]) fun i₁ => do
  withLocalDeclD `i₂ (← mkAppOptM ``NormedSpace #[R, T, none, none]) fun i₂ => do
    let P ← mkAppM ``Prod #[R, T]
    let a ← synthInstance (← mkAppOptM ``NormedAddCommGroup #[P])
    let b ← synthInstance (← mkAppOptM ``NormedSpace #[R, P, none, none])
    return (← mkLambdaFVars #[T, i₁, i₂] a, ← mkLambdaFVars #[T, i₁, i₂] b)

/-- A binding `yᵢ := a ⊙ b` with `head = @HMul.hMul ℝ ℝ ℝ inst`; `a`, `b` are positions
(`0` is `x`, `j` is `yⱼ`). -/
public structure Binding where
  head : Expr
  a : Nat
  b : Nat
  deriving Inhabited

/-- The bindings, the bodies `S k` after `k` lets and the position of the result. -/
public partial def parse (f : Expr) : MetaM (Array Binding × Array Expr × Nat) := do
  let .lam _ ty body _ := f | throwError "packing: not a lambda{indentExpr f}"
  unless ty == mkConst ``Real do throwError "packing: not a function on ℝ{indentExpr f}"
  go body #[] #[body]
where
  pos (e : Expr) (binders : Nat) : MetaM Nat := do
    let .bvar d := e | throwError "packing: operand is not a variable{indentExpr e}"
    unless d < binders do throwError "packing: bad variable{indentExpr e}"
    return binders - 1 - d
  go (e : Expr) (bs : Array Binding) (ss : Array Expr) := do
    match e with
    | .letE _ _ (.app (.app h a) b) rest _ =>
      let i := bs.size + 1
      unless h.getAppFn.constName? matches some ``HMul.hMul | some ``HAdd.hAdd do
        throwError "packing: unsupported operation{indentExpr h}"
      go rest (bs.push ⟨h, ← pos a i, ← pos b i⟩) (ss.push rest)
    | .bvar _ => return (bs, ss, ← pos e (bs.size + 1))
    | _ => throwError "packing: unsupported body{indentExpr e}"

/-- `(f', proof)` with `proof : pre f'` for `f` of the shape above; `pre` is the relation applied
to everything but the output, so that `K`, `X` and the instances are taken from it. -/
public def synth (pre f : Expr) : MetaM (Expr × Expr) := do
  let (bs, ss, p) ← parse f
  let n := bs.size
  let R := pre.getArg! 0
  let (nagB, nsB) ← prodInsts R
  let mut T := #[R]; let mut nag := #[pre.getArg! 3]; let mut ns := #[pre.getArg! 4]
  for k in [0:n] do
    T := T.push (mkApp2 (prodConst ``Prod) R T[k]!)
    nag := nag.push (nagB.beta #[T[k]!, nag[k]!, ns[k]!])
    ns := ns.push (nsB.beta #[T[k]!, nag[k]!, ns[k]!])
  let E : Env := {
    R := R, rc := pre.getArg! 1, nagR := pre.getArg! 3, nsR := pre.getArg! 4,
    T := T, nag := nag, ns := ns,
    idR := ← Rule.mk' ``NumLeanAD.HasFwdFDeriv.id_rule,
    comp := ← Rule.mk' ``NumLeanAD.HasFwdFDeriv.comp_rule,
    letR := ← Rule.mk' ``NumLeanAD.HasFwdFDeriv.let_rule,
    fstR := ← Rule.mk' ``Prod.fst.arg_self.HasFwdFDeriv_proj_rule,
    sndR := ← Rule.mk' ``Prod.snd.arg_self.HasFwdFDeriv_proj_rule,
    mulR := ← Rule.mk' ``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule,
    addR := ← Rule.mk' ``HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule }
  -- the last function, `fun c : T n => chain`, then the bindings from the last one outwards
  let (_, hf, f') := E.path n p
  let mut hf := hf; let mut f' := f'
  for i in [0:n] do
    let k := n - 1 - i
    let b := bs[k]!
    let (fa, hA, A') := E.path k b.a
    let (fb, hB, B') := E.path k b.b
    let (hg, g') :=
      if b.head.getAppFn.constName? == some ``HMul.hMul then
        E.mulR.app #[R, E.rc, T[k]!, nag[k]!, ns[k]!, fa, fb, A', B', hA, hB]
      else
        E.addR.app #[R, E.rc, T[k]!, nag[k]!, ns[k]!, R, E.nagR, E.nsR, fa, fb, A', B', hA, hB]
    let cB := E.chains k (.bvar 0)
    let g := Expr.lam `c T[k]! (mkApp2 b.head cB[b.a]! cB[b.b]!) .default
    -- `f := fun y c => S (k+1)` with `y = yₖ₊₁` and the context entries as chains of `c`
    let y := mkFVar ⟨.num `spikeY k⟩
    let c := mkFVar ⟨.num `spikeC k⟩
    let body := (ss[k+1]!.instantiate (#[y] ++ (E.chains k c).reverse)).abstract #[y, c]
    let fk := Expr.lam `y R (.lam `c T[k]! body .default) .default
    (hf, f') := E.letR.app #[R, E.rc, T[k]!, nag[k]!, ns[k]!, R, E.nagR, E.nsR, R, E.nagR, E.nsR,
      g, fk, f', g', hg, hf]
  return (f', hf)

end NumLeanADTests.Spike.Packing
