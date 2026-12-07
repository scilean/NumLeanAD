/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `lse`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `lse`. -/
meta def NumLeanADGradBenchTests.Lse.files : List String :=
  ["lse-n4.json", "lse-n16.json", "lse-n128.json"]

/--
info: ok lse-n4.json
ok lse-n16.json
ok lse-n128.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "lse" NumLeanADGradBenchTests.Lse.files
