/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `ht`: the reference checks of `objective` and `jacobian` (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `ht`. -/
meta def NumLeanADGradBenchTests.Ht.files : List String :=
  ["ht-simple-small-hand1.json", "ht-complicated-small-hand1.json"]

/--
info: ok ht-simple-small-hand1.json
ok ht-complicated-small-hand1.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "ht" NumLeanADGradBenchTests.Ht.files
