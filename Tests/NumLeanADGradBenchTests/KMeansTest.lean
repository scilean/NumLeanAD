/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `kmeans`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `kmeans`. -/
meta def NumLeanADGradBenchTests.KMeans.files : List String :=
  ["kmeans-k2-n8-d2.json", "kmeans-k3-n16-d4.json"]

/--
info: ok kmeans-k2-n8-d2.json
ok kmeans-k3-n16-d4.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "kmeans" NumLeanADGradBenchTests.KMeans.files
