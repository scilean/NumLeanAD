/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanADNumLeanTests.TapePrograms
import NumLeanADNumLeanTests.FiniteDifference
import NumLeanADGradBenchTests.Common
meta import NumLeanADNumLeanTests.TapePrograms
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLeanADGradBenchTests.Common
meta import NumLeanADGradBench.Json
meta import NumLean

/-!
# The tape-form gradients at `Float64`

`gradientTape`/`gradientTapeAcc` (`llsq`) and `odeGradientTape` (`ode`) from `TapePrograms.lean`
against the closure-form `Llsq.gradient`/`Ode.gradient` the engine emits and against the reference
gradients of `Benchmarks/gradbench/reference` (GradBench's criterion, as
`NumLeanADGradBenchTests.check`). The tape and closure forms compute the same numbers in the same
order up to the association of the sums, so they agree to rounding.
-/

open NumLean (Tensor Float64)
open NumLeanAD NumLeanADNumLeanTests NumLeanADNumLeanTests.Tape NumLeanADGradBench
  NumLeanADGradBenchTests

/-! ## A small input -/

def x4 : Float64^[4] := ⊞[0.5, -1.5, 2.0, 0.25]

/-- info: [7.500000,-6.218750,5.500000,-4.929688] -/
#guard_msgs in
#eval gradientTape x4 5

/-- info: [7.500000,-6.218750,5.500000,-4.929688] -/
#guard_msgs in
#eval Llsq.gradient x4 5

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradientTape x4 5) (Llsq.gradient x4 5) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradientTapeAcc x4 5) (Llsq.gradient x4 5) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradientTape x4 5)
  (fdGrad (fun x => Llsq.primal (Rs := NumLean.Buffer Float64) x 5) x4 1e-6) ≤ 1e-6

/-- The tape of one RK4 step at `n = 3`, `s = 2`, against the closure form. -/
def x3 : Float64^[2 + 1] := ⊞[0.3, -0.7, 1.1]

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (odeGradientTape x3 2) (Ode.gradient x3 2) ≤ 1e-12

/-! ## The reference files -/

/-- Decode a `llsq` reference file, run the three gradients and compare: the tape forms against the
reference by GradBench's criterion, and against the closure form by the maximal entry distance. -/
def checkLlsq (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  let n ← ofExcept (getField input "n" >>= Lean.Json.getNat?)
  let expected := flattenJson (← ofExcept (getOutput j "gradient"))
  let xs := ofArray x
  let closure := Llsq.gradient xs n
  let tape := gradientTape xs n
  let tapeAcc := gradientTapeAcc xs n
  for (name, g) in [("tape", tape), ("tapeAcc", tapeAcc)] do
    if let some (i, a, b) := firstMismatch (toArray g) expected then
      throw (IO.userError s!"MISMATCH {file} {name} at {i}: got {a}, expected {b}")
  let d := max (maxAbsDiff tape closure) (maxAbsDiff tapeAcc closure)
  IO.println s!"ok {file} tape vs closure ≤ 1e-9: {decide (d ≤ 1e-9)}"

/-- Decode an `ode` reference file and compare `odeGradientTape` likewise. -/
def checkOde (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  let s ← ofExcept (getField input "s" >>= Lean.Json.getNat?)
  let expected := flattenJson (← ofExcept (getOutput j "gradient"))
  if h : 0 < x.size then
    let xs := ofArrayPos x h
    let closure := Ode.gradient xs s
    let tape := odeGradientTape xs s
    if let some (i, a, b) := firstMismatch (toArray tape) expected then
      throw (IO.userError s!"MISMATCH {file} tape at {i}: got {a}, expected {b}")
    IO.println s!"ok {file} tape vs closure ≤ 1e-9: {decide (maxAbsDiff tape closure ≤ 1e-9)}"
  else throw (IO.userError s!"{file}: empty x")

/--
info: ok llsq-n16-m4.json tape vs closure ≤ 1e-9: true
ok llsq-n16-m128.json tape vs closure ≤ 1e-9: true
ok llsq-n64-m4.json tape vs closure ≤ 1e-9: true
ok llsq-n64-m128.json tape vs closure ≤ 1e-9: true
-/
#guard_msgs in
#eval ["llsq-n16-m4.json", "llsq-n16-m128.json", "llsq-n64-m4.json", "llsq-n64-m128.json"].forM
  checkLlsq

/--
info: ok ode-n4-s1.json tape vs closure ≤ 1e-9: true
ok ode-n4-s10.json tape vs closure ≤ 1e-9: true
ok ode-n16-s1.json tape vs closure ≤ 1e-9: true
ok ode-n16-s10.json tape vs closure ≤ 1e-9: true
-/
#guard_msgs in
#eval ["ode-n4-s1.json", "ode-n4-s10.json", "ode-n16-s1.json", "ode-n16-s10.json"].forM checkOde
