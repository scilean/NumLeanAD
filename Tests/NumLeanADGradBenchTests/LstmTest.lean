/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `lstm`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `lstm`. -/
meta def NumLeanADGradBenchTests.Lstm.files : List String :=
  ["lstm-l2-c4.json", "lstm-l2-c16.json", "lstm-l4-c16.json"]

/--
info: ok lstm-l2-c4.json
ok lstm-l2-c16.json
ok lstm-l4-c16.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "lstm" NumLeanADGradBenchTests.Lstm.files
