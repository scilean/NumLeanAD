/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

/-- The reference input of `ode-n4-s1.json`. -/
meta def NumLeanADGradBenchTests.Ode.x4 : NumLean.Float64^[3 + 1] :=
  ⊞[0.7218521074240813, 0.9664407992811007, 0.28904906882680115, 0.17134622674002598]

-- The gradient on it, against the file's `outputs.gradient`
-- `[0.03191024338028964, 0.023834337757275878, 0.0796905401770373, 0.1344323529658248]`.
/-- info: [0.031910,0.023834,0.079691,0.134432] -/
#guard_msgs in
#eval NumLeanADGradBench.Ode.gradient NumLeanADGradBenchTests.Ode.x4 1
