/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Elab

/-!
# `data_synth_trace`: the engine's output as a message

On a goal `Rel K f ?f'` the tactic runs `data_synth` and then logs the synthesized `f'`, so that a
rule test pins the engine's raw output (before the simproc forms normalize it) under
`#guard_msgs`, as `Tests/NumLeanADTests/DataSynth/PortedTest.lean` does for the engine's own tests.
-/

public meta section

namespace NumLeanADNumLeanTests

open Lean Elab Tactic

/-- `data_synth_trace`: run `data_synth` and print the derivative it computed.

For tests that pin the engine's raw output: on a goal `HasRevFDeriv K f ?f'` (or the other
relations) it closes the goal like `data_synth` and logs the synthesized `f'` as an info message,
which a `#guard_msgs` above the example then compares. -/
syntax (name := dataSynthTrace) "data_synth_trace" : tactic

@[tactic dataSynthTrace] def evalDataSynthTrace : Tactic := fun _ => withMainContext do
  let synthesized := (← instantiateMVars (← getMainTarget)).consumeMData.appArg!
  evalTactic (← `(tactic| data_synth))
  logInfo m!"{← instantiateMVars synthesized}"

end NumLeanADNumLeanTests
