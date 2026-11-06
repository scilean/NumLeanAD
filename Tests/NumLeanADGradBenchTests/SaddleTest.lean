module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `saddle`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `saddle`. -/
meta def NumLeanADGradBenchTests.Saddle.files : List String :=
  ["saddle-s1.json"]

/--
info: ok saddle-s1.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "saddle" NumLeanADGradBenchTests.Saddle.files
