module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `hello`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `hello`. -/
meta def NumLeanADGradBenchTests.Hello.files : List String :=
  ["hello-x1.0.json", "hello-x3.5.json"]

/--
info: ok hello-x1.0.json
ok hello-x3.5.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "hello" NumLeanADGradBenchTests.Hello.files
