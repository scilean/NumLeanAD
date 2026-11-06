module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Elab

/-!
# `data_synth_trace`: the engine's output as a message

On a goal `Rel K f ?f'` the tactic runs `data_synth` and then logs the synthesized `f'`, so that a
rule test pins the engine's raw output (before the simproc forms normalize it) under
`#guard_msgs`, as `NumLeanADTests/DataSynth/PortedTest.lean` does for the engine's own tests.
-/

public meta section

namespace NumLeanADNumLeanTests

open Lean Elab Tactic

/-- `data_synth_trace`: `data_synth` on the main goal `Rel K f ?f'`, then the synthesized `f'` as
an info message. -/
syntax (name := dataSynthTrace) "data_synth_trace" : tactic

@[tactic dataSynthTrace] def evalDataSynthTrace : Tactic := fun _ => withMainContext do
  let synthesized := (← instantiateMVars (← getMainTarget)).consumeMData.appArg!
  evalTactic (← `(tactic| data_synth))
  logInfo m!"{← instantiateMVars synthesized}"

end NumLeanADNumLeanTests
