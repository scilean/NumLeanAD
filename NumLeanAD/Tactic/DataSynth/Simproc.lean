module

public meta import Lean
public meta import NumLeanAD.Tactic.DataSynth.Fwd
public meta import NumLeanAD.Tactic.DataSynth.Rev
public meta import NumLeanAD.Tactic.DataSynth.Elab
import NumLeanAD.AD.HasFwdFDeriv
import NumLeanAD.AD.HasRevFDeriv

/-!
# The simproc form

`fwdFDeriv K f` and `revFDeriv K f` are rewritten to the engine's output: `fwdFDeriv_simproc` and
`revFDeriv_simproc` take the relation prefix `@HasFwdFDeriv K _ X _ _ Y _ _ f` from the arguments of
the term (the instances are the term's), run the engine with `Simp`'s discharger for the side
conditions (`simp (disch := tac) only [revFDeriv_simproc]`), then `defaultDischarger` (`Elab.lean`;
the `2 ≠ 0` of a division by a numeral), and return `f'` with the proof
`fwdFDeriv_from_hasFwdFDeriv … h`. An engine failure is logged (its message names the rule and the
premise) and the term is left alone.
-/

public meta section

namespace NumLeanAD.DataSynth

open Lean Meta Simp

/-- The simproc of a definition `D K _ X _ … f` (`D = fwdFDeriv`, `revFDeriv`) with the relation
`rel` (the same arguments, its prefix) and the theorem `thm : rel … f f' → D … f = f'` (arguments
in the theorem's order, `f'` and the proof last). -/
def dataSynthSimproc (rel thm : Name) (synth : Expr → Option (Expr → MetaM (Option Expr)) →
    MetaM Result) : Simproc := fun e => do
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
  let fallback ← defaultDischarger
  let disch : Expr → MetaM (Option Expr) := fun t => do
    if let some p := (← (methods.discharge? t |>.run ctx {} methods)).1 then return some p
    fallback t
  let r ← try synth pre (some disch) catch ex =>
    logError m!"failed to transform{indentExpr e}\n{ex.toMessageData}"
    return .continue
  let proof := mkAppN (mkConst thm ls) (args ++ #[r.out, r.proof])
  return .visit { expr := r.out, proof? := some proof }

end NumLeanAD.DataSynth

namespace NumLeanAD

open NumLeanAD.DataSynth

simproc_decl fwdFDeriv_simproc (NumLeanAD.fwdFDeriv _ _) :=
  dataSynthSimproc ``HasFwdFDeriv ``fwdFDeriv_from_hasFwdFDeriv
    fun pre disch? => DataSynth.synthFwd pre (discharge? := disch?)

simproc_decl revFDeriv_simproc (NumLeanAD.revFDeriv _ _) :=
  dataSynthSimproc ``HasRevFDeriv ``revFDeriv_from_hasRevFDeriv
    fun pre disch? => DataSynth.synthRev pre (discharge? := disch?)

end NumLeanAD
