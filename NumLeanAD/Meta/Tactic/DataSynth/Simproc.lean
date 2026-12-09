/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Meta.Tactic.DataSynth.Rev
public meta import NumLeanAD.Meta.Tactic.DataSynth.Discharge
public meta import NumLeanAD.Meta.Tactic.DataSynth.Memo
public meta import NumLeanAD.Meta.Tactic.DataSynth.Preprocess
import NumLeanAD.AD.HasFwdFDeriv
import NumLeanAD.AD.HasVecFwdFDeriv
import NumLeanAD.AD.HasRevFDeriv

/-!
# The simproc form

`fwdFDeriv K f`, `revFDeriv K f` and `revFDerivUpdate K f` are rewritten to the engine's output:
`fwdFDeriv_simproc`, `revFDeriv_simproc` and `revFDerivUpdate_simproc` take the relation prefix `@HasFwdFDeriv K _ X _ _ Y _ _ f` from the arguments of
the term (the instances are the term's), run the engine with `defaultDischarger` (`Discharge.lean`)
for the side conditions, `Simp`'s own discharger as its last step
(`simp (disch := tac) only [revFDeriv_simproc]`), and return `f'` with the proof
`fwdFDeriv_from_hasFwdFDeriv … h`. An engine failure is logged (its message names the rule and the
premise) and the term is left alone.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Simp

/-- The simproc of a definition `D K _ X _ … f` (`D = fwdFDeriv`, `revFDeriv`) with the relation
`rel` (the same arguments, its prefix) and the theorem `thm : rel … f f' → D … f = f'` (arguments
in the theorem's order, `f'` and the proof last). -/
def dataSynthSimproc (rel thm : Name) (synth : Expr → Option Discharger → MetaM Result) :
    Simproc := fun e => do
  -- `Simp` may hand the term with assigned metavariables for the instance arguments (a
  -- congruence lemma's); the engine matches structurally
  let e ← instantiateMVars e
  let .const _ ls := e.getAppFn | return .continue
  let args := e.getAppArgs
  -- `D K inst X … f`: at least `K`, `f`
  unless args.size ≥ 2 do return .continue
  let pre := mkAppN (mkConst rel ls) args
  let ctx ← Simp.getContext
  let methods ← Simp.getMethods
  let simpDisch : Discharger := .ofMeta fun t =>
    return (← (methods.discharge? t |>.run ctx {} methods)).1
  let disch ← defaultDischarger (some simpDisch)
  let r ← try memoized pre (withPreprocess pre (synth · (some disch))) catch ex =>
    logError m!"failed to transform{indentExpr e}\n{ex.toMessageData}"
    return .continue
  let mut proof := mkAppN (mkConst thm ls) (args ++ #[r.out, r.proof])
  -- trailing instance arguments of the theorem (`VecTangent.Ext` of `vecFwdFDeriv`)
  let mut ty ← whnfR (← inferType proof)
  while ty.isForall && ty.bindingInfo!.isInstImplicit do
    let inst ← synthInstance ty.bindingDomain!
    proof := mkApp proof inst
    ty ← whnfR (ty.bindingBody!.instantiate1 inst)
  return .visit { expr := r.out, proof? := some proof }

end NumLeanAD.DataSynth

namespace NumLeanAD

open NumLeanAD.DataSynth

/-- `fwdFDeriv_simproc`: rewrite `fwdFDeriv K f` to a program that computes `f` and its directional
derivative together, `fun x dx => (f x, ∂f x dx)`.

`simp only [fwdFDeriv_simproc]` replaces every `fwdFDeriv K f` (forward mode, Jacobian–vector
product) by the program the AD engine synthesizes from the `@[data_synth]` rules, with its proof.
Side conditions of rules go to the default discharger, then to `simp`'s
(`simp (disch := tac) only [fwdFDeriv_simproc]`). If the engine fails, the error is logged and
the term is left as it is. -/
simproc_decl fwdFDeriv_simproc (NumLeanAD.fwdFDeriv _ _) :=
  dataSynthSimproc ``HasFwdFDeriv ``fwdFDeriv_from_hasFwdFDeriv
    fun pre disch? => DataSynth.synthFwd pre (discharge? := disch?)

/-- `vecFwdFDeriv_simproc`: rewrite `vecFwdFDeriv K I f` (vectorized forward mode: the value and the
directional derivatives along a batch of tangents) to a program, by the forward engine on
`HasVecFwdFDeriv`. -/
simproc_decl vecFwdFDeriv_simproc (NumLeanAD.vecFwdFDeriv _ _ _) :=
  dataSynthSimproc ``HasVecFwdFDeriv ``vecFwdFDeriv_from_hasVecFwdFDeriv
    fun pre disch? => DataSynth.synthFwd pre (discharge? := disch?)

/-- `revFDeriv_simproc`: rewrite `revFDeriv K f` to a program that computes `f` and its pullback,
`fun x => (f x, fun dy => (∂f x)† dy)` (reverse mode, vector–Jacobian product).

`simp only [revFDeriv_simproc]` replaces every `revFDeriv K f` by the program the AD engine
synthesizes from the `@[data_synth]` rules, with its proof. The gradient of a scalar function is
`(revFDeriv K f x).2 1`. Side conditions of rules go to the default discharger, then to `simp`'s
(`simp (disch := tac) only [revFDeriv_simproc]`). If the engine fails, the error is logged and the
term is left as it is. -/
simproc_decl revFDeriv_simproc (NumLeanAD.revFDeriv _ _) :=
  dataSynthSimproc ``HasRevFDeriv ``revFDeriv_from_hasRevFDeriv
    fun pre disch? => DataSynth.synthRev pre (discharge? := disch?)

/-- `revFDerivUpdate_simproc`: like `revFDeriv_simproc`, for the accumulating pullback
`revFDerivUpdate K f = fun x => (f x, fun dy dx => dx + (∂f x)† dy)`.

The pullback adds into a given cotangent `dx` instead of returning a fresh one, so a sum of
contributions (a loop, a shared input) is accumulated in place. -/
simproc_decl revFDerivUpdate_simproc (NumLeanAD.revFDerivUpdate _ _) :=
  dataSynthSimproc ``HasRevFDerivUpdate ``revFDerivUpdate_from_hasRevFDerivUpdate
    fun pre disch? => DataSynth.synthRev pre (discharge? := disch?)

end NumLeanAD
