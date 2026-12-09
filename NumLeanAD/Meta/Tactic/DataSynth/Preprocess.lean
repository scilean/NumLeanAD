/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd

/-!
# `@[data_synth_preprocess]`: rewriting the function of a goal before the engine reads it

The engine differentiates `f` rule by rule, one rule per head constant. Some terms have no rule of their own
because what they are is decided by the term, not by its head: a kernel launch `Tensor.ofFnK f c` is a
primitive whose derivative is a launch of the derivative of **its** kernel `c.kernel`, so it needs a rule per
launch site. A preprocessor is a meta-program that sees the function of a goal `R K … f`, before the engine,
and may replace it by an equal one `f̃` (with the proof of `f = f̃`), declaring what the new function needs on
the way: the library `NumLeanADKernel` registers the one that turns every kernel site of `f` into a primitive
with its rules (`NumLeanADKernel/Site/`).

* `Preprocessor`: `pre ↦ some (f̃, h : f = f̃)` or `none`, for the relation prefix `pre = R K … f`;
* `@[data_synth_preprocess]` on a definition of that type registers it, for every module that imports it;
* `withPreprocess pre synth`: the registered preprocessors in the order of their registration, then `synth` on
  the last prefix, and the proof transported back to `f`. Every entry of the engine goes through it (the tactic,
  `data_synth%`, the simprocs).

A preprocessor runs on every goal, so it must return `none` fast when it has nothing to do.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta

/-- A preprocessor of a goal: for the relation prefix `pre = R K … f` it returns `some (f̃, h)` with
`h : f = f̃`, or `none` when it leaves `f` as it is. -/
abbrev Preprocessor := Expr → MetaM (Option (Expr × Expr))

/-- The registered preprocessors (names of definitions of type `Preprocessor`), in the order of their
registration. -/
initialize preprocessExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

/-- `@[data_synth_preprocess]`: this definition, of type `NumLeanAD.DataSynth.Preprocessor`, rewrites the
function of every goal of the AD engine before the engine reads it (the module docstring of
`NumLeanAD/Meta/Tactic/DataSynth/Preprocess.lean`). -/
syntax (name := Parser.Attr.data_synth_preprocess) "data_synth_preprocess" : attr

initialize registerBuiltinAttribute {
  name := `data_synth_preprocess
  descr := "a meta-program that rewrites the function of a goal of the AD engine before the engine reads it"
  applicationTime := .afterCompilation
  add := fun decl _ kind => do
    unless kind == .global do
      throwError "@[data_synth_preprocess]: only a global registration is supported"
    let info ← getConstInfo decl
    unless info.type.isConstOf ``Preprocessor do
      throwError "@[data_synth_preprocess]: {.ofConstName decl} is not of type \
        `NumLeanAD.DataSynth.Preprocessor`"
    modifyEnv (preprocessExt.addEntry · decl)
}

private unsafe def evalPreprocessorUnsafe (n : Name) : CoreM Preprocessor :=
  evalConstCheck Preprocessor ``Preprocessor n

/-- The preprocessor that the definition `n` is. -/
@[implemented_by evalPreprocessorUnsafe]
opaque evalPreprocessor (n : Name) : CoreM Preprocessor

/-- `synth` on the goal `pre = R K … f` after the registered preprocessors: each may replace `f` by an equal
function; the engine runs on the last one, and its proof of `R K … f̃ f'` is transported to `R K … f f'`
along the equations (`Eq.mpr`), so the caller gets a result of the goal it asked for. -/
def withPreprocess (pre : Expr) (synth : Expr → MetaM Result) : MetaM Result := do
  let names := preprocessExt.getState (← getEnv)
  if names.isEmpty then return ← synth pre
  let mut cur := pre
  -- the equations `fᵢ = fᵢ₊₁`, the first step first
  let mut steps : Array (Expr × Expr) := #[]
  for n in names do
    let p ← evalPreprocessor n
    if let some (f', h) ← p cur then
      steps := steps.push (cur, h)
      cur := mkApp cur.appFn! f'
  let r ← synth cur
  if steps.isEmpty then return r
  let mut proof := r.proof
  for (preᵢ, h) in steps.reverse do
    -- `h : f = f̃` and `proof : R K … f̃ f'`: the motive is `fun g => R K … g f'`
    let fT ← inferType preᵢ.appArg!
    let motive ← withLocalDeclD `g fT fun g =>
      mkLambdaFVars #[g] (mkApp (mkApp preᵢ.appFn! g) r.out)
    proof ← mkEqMPR (← mkCongrArg motive h) proof
  return { r with proof }

end NumLeanAD.DataSynth
