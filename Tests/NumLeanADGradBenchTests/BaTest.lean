/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `ba`: the reference checks of `objective` and `jacobian` (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `ba`. -/
meta def NumLeanADGradBenchTests.Ba.files : List String :=
  ["ba-ba1.json"]

/--
info: ok ba-ba1.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "ba" NumLeanADGradBenchTests.Ba.files
