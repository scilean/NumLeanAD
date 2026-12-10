/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Preprocess

/-!
# `Tensor.ofFnK` in a differentiated function: the specification

`Tensor.ofFnK f c` is the launch of a kernel that NumLean compiled from `f` (`NumLean/Kernel/OfFn.lean`), and it
is the tensor `Tensor.ofFn f` (`NumLean.Tensor.Lemmas.ofFnK_eq`). So a function written with `Tensor.ofFnK` is
differentiated as it is: the preprocessor `ofFnKSpec` rewrites every site that is still in the function of a goal
to its specification, and the rules of `Tensor.ofFn` apply. A site that mentions no variable bound inside the
function is a constant of the goal and stays the launch that it is. The rewriting reaches a site that captures
the variable of a `let` (`DataSynth.rewriteBelowLets`: the certificate of such a site is about the value of the
`let`, and `Simp` does not rewrite there).

It runs after the preprocessors of the kernel library (priority `100`). The library `NumLeanADKernel` registers a preprocessor before it that turns the
sites it covers into launches of the derivatives of their kernels (`NumLeanADKernel/Site/Lift.lean`); what that
one leaves, and every site when that library is not imported, is differentiated through the specification.

The two constants are named, not imported: NumLeanAD does not import NumLean's kernel language, and a goal can
only mention `Tensor.ofFnK` in a module that does.
-/

public meta section

namespace NumLeanAD

open Lean Meta

/-- **A kernel site as its specification**: every `Tensor.ofFnK f c` of the function of a goal becomes
`Tensor.ofFn f` (`NumLean.Tensor.Lemmas.ofFnK_eq`). -/
@[data_synth_preprocess 100]
def ofFnKSpec : DataSynth.Preprocessor := fun pre => do
  let f := pre.appArg!
  unless (f.find? (·.isConstOf `NumLean.Tensor.ofFnK)).isSome do return none
  unless (← getEnv).contains `NumLean.Tensor.Lemmas.ofFnK_eq do return none
  let ctx ← Simp.mkContext (config := { zeta := false, proj := false, iota := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  -- a site that mentions no variable bound inside the function is a constant of the goal: it stays the launch
  let outer ← getLCtx
  let site : Simp.Simproc := fun e => do
    unless e.isAppOfArity `NumLean.Tensor.ofFnK 24 do return .continue
    unless e.hasAnyFVar fun id => !outer.contains id do return .done { expr := e }
    let args := e.getAppArgs
    let h ← mkAppM `NumLean.Tensor.Lemmas.ofFnK_eq #[args[22]!, args[23]!]
    let some (_, _, rhs) := (← inferType h).eq? | return .continue
    return .visit { expr := rhs, proof? := some h }
  -- also below a `let` whose value a site captures (`rewriteBelowLets`)
  DataSynth.rewriteBelowLets (f := f) fun e => do
    let (r, _) ← withDefault <| Simp.main e ctx (methods := { pre := site })
    if r.expr == e then return none
    return some (r.expr, ← r.getProof)

end NumLeanAD
