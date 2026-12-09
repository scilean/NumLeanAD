/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Preprocess

/-!
# `Tensor.map` and `Tensor.zipWith` in a differentiated function: the specification

`x.map f` is one launch of the kernel of the tree that NumLean compiled from `f` (`NumLean/Tensor/Operations.lean`),
and it is the tensor `Tensor.ofFn fun i => f x[i]` (`NumLean.Tensor.Lemmas.map_eq_ofFn`); `x.zipWith f y` is
`Tensor.ofFn fun i => f x[i] y[i]` (`zipWith_eq_ofFn`). So a function written with them is differentiated as it
is: the preprocessor `mapSpec` rewrites every map that is still in the function of a goal to its specification,
and the rules of `Tensor.ofFn` apply.

It runs after the preprocessors of the kernel library (priority `100`, as `ofFnKSpec`). The library
`NumLeanADKernel` registers a preprocessor before it that turns the maps it covers into launches of the
derivatives of their kernels (`NumLeanADKernel/Site/Map.lean`); what that one leaves, and every map when that
library is not imported, is differentiated through the specification.

The constants are named, not imported: a goal can only mention `Tensor.map` in a module that imports it.
-/

public meta section

namespace NumLeanAD

open Lean Meta

/-- **A map as its specification**: every `x.map f` of the function of a goal becomes
`Tensor.ofFn fun i => f x[i]` and every `x.zipWith f y` becomes `Tensor.ofFn fun i => f x[i] y[i]`
(`NumLean.Tensor.Lemmas.map_eq_ofFn`, `zipWith_eq_ofFn`). -/
@[data_synth_preprocess 100]
def mapSpec : DataSynth.Preprocessor := fun pre => do
  let f := pre.appArg!
  unless (f.find? fun e => e.isConstOf `NumLean.Tensor.map || e.isConstOf `NumLean.Tensor.zipWith).isSome do
    return none
  unless (← getEnv).contains `NumLean.Tensor.Lemmas.map_eq_ofFn do return none
  let ctx ← Simp.mkContext (config := { zeta := false, proj := false, iota := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let site : Simp.Simproc := fun e => do
    let args := e.getAppArgs
    -- `map f x hk c` and `zipWith f x y hk c`, after the types, the instances, and before `hk` the tree and
    -- its parameters
    -- the equations hold for a storage with lawful kernels: without the instance the map is left as it is
    let h? : Option Expr ← (observing? do
      if e.isAppOfArity `NumLean.Tensor.map 16 then
        mkAppM `NumLean.Tensor.Lemmas.map_eq_ofFn #[args[9]!, args[10]!, args[14]!, args[15]!]
      else if e.isAppOfArity `NumLean.Tensor.zipWith 17 then
        mkAppM `NumLean.Tensor.Lemmas.zipWith_eq_ofFn #[args[9]!, args[10]!, args[11]!, args[15]!, args[16]!]
      else failure : MetaM (Option Expr))
    let some h := h? | return .continue
    let some (_, _, rhs) := (← inferType h).eq? | return .continue
    return .visit { expr := rhs, proof? := some h }
  let (r, _) ← withDefault <| Simp.main f ctx (methods := { pre := site })
  if r.expr == f then return none
  return some (r.expr, ← r.getProof)

end NumLeanAD
