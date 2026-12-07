/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `gmm`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `gmm`. -/
meta def NumLeanADGradBenchTests.Gmm.files : List String :=
  ["gmm-d2-k5-n10.json", "gmm-d10-k5-n10.json"]

/--
info: ok gmm-d2-k5-n10.json
ok gmm-d10-k5-n10.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "gmm" NumLeanADGradBenchTests.Gmm.files
