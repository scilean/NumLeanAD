/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADTests.SilentSorry
import NumLeanADTests.Bench.GeneratorsTest
import NumLeanADTests.NaiveTest
import NumLeanADTests.Bench.Harness
import NumLeanADTests.DataSynth.CloseTest
import NumLeanADTests.DataSynth.HoistProjTest
import NumLeanADTests.Bench.Synthesizers
import NumLeanADTests.Spike.PackingTest
import NumLeanADTests.Spike.FunVarsTest
import NumLeanADTests.DataSynth.RuleTest
import NumLeanADTests.DataSynth.ElabTest
import NumLeanADTests.DataSynth.LocalHypTest
import NumLeanADTests.DataSynth.SimprocTest
import NumLeanADTests.DataSynth.PortedTest
import NumLeanADTests.DataSynth.LLSQTest
import NumLeanADTests.DataSynth.FwdTest
import NumLeanADTests.DataSynth.RevTest
import NumLeanADTests.DataSynth.RevFixturesTest
import NumLeanADTests.DataSynth.KernelScalingTest
import NumLeanADTests.DataSynth.Oracle
import NumLeanADTests.DataSynth.EmitTest
import NumLeanADTests.DataSynth.SimpTest
import NumLeanADTests.DataSynth.SimpFixturesTest
import NumLeanADTests.Spike.FinalPassTest
import NumLeanADTests.Spike.RevTest
import NumLeanADTests.AssumingTest
import NumLeanADTests.Monad.RefTest
import NumLeanADTests.Sparse.BatchTest

-- Minimal kernel-checked smoke test for the cached Mathlib baseline.
example (x : ℕ) : x + 0 = x := Nat.add_zero x
