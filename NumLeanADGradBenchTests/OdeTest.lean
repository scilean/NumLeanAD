module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `ode`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `ode`. -/
meta def NumLeanADGradBenchTests.Ode.files : List String :=
  ["ode-n4-s1.json", "ode-n16-s1.json", "ode-n4-s10.json", "ode-n16-s10.json"]

/--
info: ok ode-n4-s1.json
ok ode-n16-s1.json
ok ode-n4-s10.json
ok ode-n16-s10.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "ode" NumLeanADGradBenchTests.Ode.files
