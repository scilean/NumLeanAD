/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import Lean
import all NumLeanADGradBench.Ba
import all NumLeanADGradBench.Ht
import all NumLeanADGradBench.Particle

/-!
# How ba's, ht's and particle's proofs use their data hypotheses

The hypotheses of these evals' rules and programs (`∀ rot : R^[3], 0 < rot.dot rot`, particle's
`∀ r : R, 0 < r`) are false as universal statements, so such a theorem is only meaningful if its proof uses the hypothesis the way
a pointwise proof would use the fact at that point, and never to reach a contradiction. This walks
the proof terms of every theorem in the three namespaces (a `def` under `assuming` has its equation
as an auxiliary theorem, E23) and fails unless

- no proof mentions `False.elim`, `absurd`, `False.rec`, `False.casesOn` or `Not.elim` directly;
- every application of a hypothesis is at an argument depending on a variable of the theorem or of
  an inner binder (types and instances do not count), never at a closed term such as `0`;
- a hypothesis passed whole goes to a rule of these namespaces (checked here too) or to the division
  rule, whose side condition `∀ x, g x ≠ 0` it is.

Limits: hypotheses are the theorems' leading binders of the form `∀ x : T, P`, `T` a tensor or the
scalar variable, with `P` not itself a `∀` or an arrow; one bound by a `have` inside a proof, or of another shape, is not seen.
-/

open Lean Meta

meta def isDataHyp (t : Expr) : MetaM Bool := do
  unless t.isForall && !t.bindingBody!.isForall do return false
  unless ← isProp t do return false
  let dom := t.bindingDomain!
  return dom.isFVar || dom.getAppFn.isConstOf ``NumLean.Tensor

/-- In the three namespaces, an auxiliary theorem private to its module included (the engine's
derivations under `autodiff`, `DataSynth.withMemo`). -/
meta def inEvals (n : Name) : Bool :=
  let n := (privateToUserName? n).getD n
  (`NumLeanADGradBench.Ba).isPrefixOf n || (`NumLeanADGradBench.Ht).isPrefixOf n ||
    (`NumLeanADGradBench.Particle).isPrefixOf n

run_meta do
  let env ← getEnv
  let banned := [``False.elim, ``absurd, ``False.rec, ``False.casesOn, ``Not.elim]
  let nHyp ← IO.mkRef 0
  for (n, ci) in env.constants.toList do
    unless inEvals n do continue
    unless ci matches .thmInfo .. do continue
    let some v := ci.value? (allowOpaque := true) | continue
    for c in v.getUsedConstants do
      if banned.contains c then throwError "{n} uses {c}"
    lambdaTelescope v fun xs b => do
      for x in xs do
        unless ← isDataHyp (← inferType x) do continue
        nHyp.modify (· + 1)
        b.forEach' fun e => do
          if e.isApp && e.getAppFn == x then
            let a := e.getArg! 0
            -- Types and instances do not count: at a generic `R`, `0` mentions both.
            let mut dependsOnPoint := a.hasLooseBVars
            for y in xs do
              if a.containsFVar y.fvarId! then
                let ty ← inferType y
                unless (← isType y) || (← isClass? ty).isSome do dependsOnPoint := true
            unless dependsOnPoint do
              throwError "{n} applies a hypothesis at the closed term {a}"
            return false
          if e.isApp && e.getAppArgs.contains x then
            match e.getAppFn with
            | .const c _ =>
              unless inEvals c || c == `HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule do
                throwError "{n} passes a hypothesis to {c}"
            | _ => throwError "{n} passes a hypothesis to a non-constant"
          return true
  -- Guards the walk itself: it must have found the hypotheses.
  unless (← nHyp.get) ≥ 30 do throwError "only {← nHyp.get} hypotheses found"
