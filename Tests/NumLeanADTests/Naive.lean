/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import NumLeanADTests.SilentSorry
import NumLeanAD

/-!
# Naive reference synthesizer

A deliberately naive, plain `MetaM`, `apply`-style synthesizer for the relations `rel K f f'`. It is
the timing baseline of the benchmarks and the correctness oracle on small inputs. There is no
caching, no normalization of the output and no checking: the consumer checks the proof once. A
premise under binders (`∀ i, R …`) is synthesized under `forallTelescope` and closed with
`mkLambdaFVars`; a lambda body goes through the relation's `pi` rule, a sum through the sum rule,
a fold through the fold rule (unification assigns its packed premise's function).
-/

namespace NumLeanADTests.Naive

open Lean Meta

/-- The rules of one relation: the lambda rules and the function rules by head constant, each list
in the order in which the rules are tried. -/
structure Rules where
  id : Name
  const : Name
  comp : Name
  let_ : Name
  pi : Name
  fn : List (Name × List Name)

def fwdRules : Rules where
  id := ``NumLeanAD.HasFwdFDeriv.id_rule
  const := ``NumLeanAD.HasFwdFDeriv.const_rule
  comp := ``NumLeanAD.HasFwdFDeriv.comp_rule
  let_ := ``NumLeanAD.HasFwdFDeriv.let_rule
  pi := ``NumLeanAD.HasFwdFDeriv.pi_rule
  fn := [
    (``Prod.mk, [``Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule]),
    (``Prod.fst, [``Prod.fst.arg_self.HasFwdFDeriv_proj_rule]),
    (``Prod.snd, [``Prod.snd.arg_self.HasFwdFDeriv_proj_rule]),
    (``HAdd.hAdd, [``HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule]),
    (``HSub.hSub, [``HSub.hSub.arg_a0a1.HasFwdFDeriv_comp_rule]),
    (``Neg.neg, [``Neg.neg.arg_a0.HasFwdFDeriv_simple_rule,
      ``Neg.neg.arg_a0.HasFwdFDeriv_comp_rule]),
    (``HSMul.hSMul, [``HSMul.hSMul.arg_a0a1.HasFwdFDeriv_comp_rule]),
    (``HMul.hMul, [``HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule]),
    (``HDiv.hDiv, [``HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule,
      ``HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule]),
    (``Real.exp, [``Real.exp.arg_x.HasFwdFDeriv_simple_rule]),
    (``Real.sin, [``Real.sin.arg_x.HasFwdFDeriv_simple_rule]),
    (``Real.cos, [``Real.cos.arg_x.HasFwdFDeriv_simple_rule]),
    (``Finset.sum, [``Finset.sum.arg_f.HasFwdFDeriv_rule]),
    (``Fin.foldl, [``Fin.foldl.arg_initf.HasFwdFDeriv_rule])]

def revRules : Rules where
  id := ``NumLeanAD.HasRevFDeriv.id_rule
  const := ``NumLeanAD.HasRevFDeriv.const_rule
  comp := ``NumLeanAD.HasRevFDeriv.comp_rule
  let_ := ``NumLeanAD.HasRevFDeriv.let_rule
  pi := ``NumLeanAD.HasRevFDeriv.pi_rule
  fn := [
    (``Prod.mk, [``Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule]),
    (``Prod.fst, [``Prod.fst.arg_self.HasRevFDeriv_simple_rule]),
    (``Prod.snd, [``Prod.snd.arg_self.HasRevFDeriv_simple_rule]),
    (``HAdd.hAdd, [``HAdd.hAdd.arg_a0a1.HasRevFDeriv_rule]),
    (``HSub.hSub, [``HSub.hSub.arg_a0a1.HasRevFDeriv_rule]),
    (``Neg.neg, [``Neg.neg.arg_a0.HasRevFDeriv_simple_rule, ``Neg.neg.arg_a0.HasRevFDeriv_rule]),
    (``HSMul.hSMul, [``HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule]),
    (``HMul.hMul, [``HMul.hMul.arg_a0a1.HasRevFDeriv_rule]),
    (``HDiv.hDiv, [``HDiv.hDiv.arg_a0a1.HasRevFDeriv_rule]),
    (``Real.exp, [``Real.exp.arg_x.HasRevFDeriv_simple_rule]),
    (``Real.sin, [``Real.sin.arg_x.HasRevFDeriv_simple_rule]),
    (``Real.cos, [``Real.cos.arg_x.HasRevFDeriv_simple_rule]),
    (``Finset.sum, [``Finset.sum.arg_f.HasRevFDeriv_rule]),
    (``Fin.foldl, [``Fin.foldl.arg_initf.HasRevFDeriv_rule])]

def updRules : Rules where
  id := ``NumLeanAD.HasRevFDerivUpdate.id_rule
  const := ``NumLeanAD.HasRevFDerivUpdate.const_rule
  comp := ``NumLeanAD.HasRevFDerivUpdate.comp_rule
  let_ := ``NumLeanAD.HasRevFDerivUpdate.let_rule
  pi := ``NumLeanAD.HasRevFDerivUpdate.pi_rule
  fn := [
    (``Prod.mk, [``Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule]),
    (``Prod.fst, [``Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule]),
    (``Prod.snd, [``Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule]),
    (``HAdd.hAdd, [``HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule]),
    (``HSub.hSub, [``HSub.hSub.arg_a0a1.HasRevFDerivUpdate_rule]),
    (``Neg.neg, [``Neg.neg.arg_a0.HasRevFDerivUpdate_simple_rule,
      ``Neg.neg.arg_a0.HasRevFDerivUpdate_rule]),
    (``HSMul.hSMul, [``HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule]),
    (``HMul.hMul, [``HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule]),
    (``HDiv.hDiv, [``HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule]),
    (``Real.exp, [``Real.exp.arg_x.HasRevFDerivUpdate_simple_rule]),
    (``Real.sin, [``Real.sin.arg_x.HasRevFDerivUpdate_simple_rule]),
    (``Real.cos, [``Real.cos.arg_x.HasRevFDerivUpdate_simple_rule]),
    (``Finset.sum, [``Finset.sum.arg_f.HasRevFDerivUpdate_rule]),
    (``Fin.foldl, [``Fin.foldl.arg_initf.HasRevFDerivUpdate_rule])]

/-- The rule table of every supported relation. -/
def rules : List (Name × Rules) :=
  [(``NumLeanAD.HasFwdFDeriv, fwdRules), (``NumLeanAD.HasRevFDeriv, revRules),
   (``NumLeanAD.HasRevFDerivUpdate, updRules)]

/-- Fresh metavariables for the arguments of the constant `c`, where the arguments in `named` are
given by binder name. Returns the applied constant, the arguments, their binder infos and the
resulting type. -/
def instantiate (c : Name) (named : List (Name × Expr)) :
    MetaM (Expr × Array Expr × Array BinderInfo × Expr) := do
  let c ← mkConstWithFreshMVarLevels c
  let (xs, bis, type) ← forallMetaTelescope (← inferType c)
  for x in xs do
    if let some v := List.lookup (← x.mvarId!.getDecl).userName named then
      unless ← isDefEq x v do throwError "naive synth: {c} does not accept{indentExpr v}"
  return (mkAppN c xs, xs, bis, ← instantiateMVars type)

/-- Synthesizes the instance arguments that unification left open. -/
def synthInstances (xs : Array Expr) (bis : Array BinderInfo) : MetaM Unit := do
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      x.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType x)))

mutual

/-- Applies the theorem `thm` to `goal`: unifies its conclusion with the goal, then solves every
hypothesis that is one of the relations (under its binders, if any) recursively and closes the
other propositions (side conditions) with `silentSorry`. Restores the state and returns `none` if the
conclusion does not unify. -/
partial def applyRule (thm : Name) (goal : Expr) (named : List (Name × Expr) := []) :
    MetaM (Option Expr) := do
  let s ← saveState
  let (proof, xs, bis, concl) ← instantiate thm named
  unless ← isDefEq concl goal do
    s.restore
    return none
  synthInstances xs bis
  let isRel (t : Expr) := (t.getAppFn.constName?.bind (List.lookup · rules)).isSome
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let type ← instantiateMVars (← inferType x)
      if isRel type then
        x.mvarId!.assign (← solve type)
      else if isRel type.getForallBody then
        x.mvarId!.assign (← forallTelescope type fun is t => do mkLambdaFVars is (← solve t))
      else if ← isProp type then
        x.mvarId!.assign (mkSilentSorry type)
  return proof

/-- Proves `goal : rel K f ?f'`, assigning `?f'`. -/
partial def solve (goal : Expr) : MetaM Expr := do
  let goal ← instantiateMVars goal
  let some rs := goal.getAppFn.constName?.bind (List.lookup · rules)
    | throwError "naive synth: not a supported relation{indentExpr goal}"
  let apply (thm : Name) (named : List (Name × Expr) := []) : MetaM Expr := do
    let some h ← applyRule thm goal named
      | throwError "naive synth: {thm} does not apply to{indentExpr goal}"
    return h
  -- unification assigns eta-reduced functions, e.g. `Real.sin` for `fun x => Real.sin x`
  let f := goal.appFn!.appArg!
  let f ← if f.isLambda then pure f else do
    let .forallE x X _ bi ← whnf (← inferType f)
      | throwError "naive synth: not a function{indentExpr f}"
    pure (.lam x X (.app f (.bvar 0)) bi)
  let .lam x X body bi := f | unreachable!
  if body == Expr.bvar 0 then
    apply rs.id
  else if !body.hasLooseBVars then
    apply rs.const
  else if let .letE y Y v b _ := body then
    -- `fun x => let y := v; b` is `fun x => let y := g x; f y x`. In `b`, `y` is `#0` and `x` is
    -- `#1`; in the body of `f := fun y x => b` it is the other way round.
    let b := b.instantiate #[.bvar 1, .bvar 0]
    apply rs.let_ [(`g, .lam x X v bi), (`f, .lam y Y (.lam x X b bi) .default)]
  else if body.isLambda then
    -- `fun x i => body` is `fun x i => f x i`; unification assigns `f`
    apply rs.pi
  else
    for thm in (body.getAppFn.constName?.bind (List.lookup · rs.fn)).getD [] do
      if let some h ← applyRule thm goal then return h
    let .app F a := body | throwError "naive synth: no rule for {body.getAppFn} in{indentExpr f}"
    if F.hasLooseBVars || a == Expr.bvar 0 then
      throwError "naive synth: no rule for {body.getAppFn} in{indentExpr f}"
    -- `fun x => F a` is `fun x => f (g x)` with `f := fun y => F y` and `g := fun x => a`
    let .forallE y Y _ _ ← whnf (← inferType F) | unreachable!
    apply rs.comp [(`f, .lam y Y (.app F (.bvar 0)) .default), (`g, .lam x X a bi)]

end

/-- Synthesizes `f'` and a proof of `rel K f f'` for a closed `f = fun x => body`. Returns
`(f', proof)`, both free of metavariables. The proof is not checked. -/
public def synth (rel : Name) (K f : Expr) : MetaM (Expr × Expr) :=
  -- `let_rule` packs the context into a product, whose instances outgrow the default size limit
  withOptions (synthInstance.maxSize.set · 4096) do
  let (goal, xs, bis, _) ← instantiate rel [(`K, K), (`f, f)]
  synthInstances xs bis
  let proof ← instantiateMVars (← solve goal)
  let f' ← instantiateMVars xs.back!
  if f'.hasMVar || proof.hasMVar then
    throwError "naive synth: the result for{indentExpr f}\ncontains metavariables"
  return (f', proof)

end NumLeanADTests.Naive
