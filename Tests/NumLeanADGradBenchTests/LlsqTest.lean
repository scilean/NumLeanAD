/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADGradBenchTests.Common

/-! GradBench `llsq`: the reference checks (`NumLeanADGradBenchTests.check`). -/

/-- The reference files of `llsq`. -/
meta def NumLeanADGradBenchTests.Llsq.files : List String :=
  ["llsq-n16-m4.json", "llsq-n16-m8.json", "llsq-n16-m16.json", "llsq-n16-m32.json", "llsq-n16-m64.json", "llsq-n16-m128.json", "llsq-n64-m4.json", "llsq-n64-m8.json", "llsq-n64-m16.json", "llsq-n64-m32.json", "llsq-n64-m64.json", "llsq-n64-m128.json"]

/--
info: ok llsq-n16-m4.json
ok llsq-n16-m8.json
ok llsq-n16-m16.json
ok llsq-n16-m32.json
ok llsq-n16-m64.json
ok llsq-n16-m128.json
ok llsq-n64-m4.json
ok llsq-n64-m8.json
ok llsq-n64-m16.json
ok llsq-n64-m32.json
ok llsq-n64-m64.json
ok llsq-n64-m128.json
-/
#guard_msgs in
#eval NumLeanADGradBenchTests.checkAll "llsq" NumLeanADGradBenchTests.Llsq.files
