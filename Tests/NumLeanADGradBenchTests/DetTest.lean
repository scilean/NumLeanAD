/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `det`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `det`. -/
meta def NumLeanADGradBenchTests.Det.files : List String :=
  ["det-l2.json", "det-l3.json", "det-l5.json"]

/--
info: ok det-l2.json
ok det-l3.json
ok det-l5.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "det" NumLeanADGradBenchTests.Det.files
