module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `particle`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `particle`. -/
meta def NumLeanADGradBenchTests.Particle.files : List String :=
  ["particle-w0.json"]

/--
info: ok particle-w0.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "particle" NumLeanADGradBenchTests.Particle.files
