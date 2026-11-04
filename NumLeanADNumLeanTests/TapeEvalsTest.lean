module

import NumLeanADNumLeanTests.TapeKMeans
import NumLeanADNumLeanTests.FiniteDifference
import NumLeanADGradBenchTests.Common
meta import NumLeanADNumLeanTests.TapeKMeans
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLeanADGradBenchTests.Common
meta import NumLeanADGradBench.Json
meta import NumLean

/-!
# The tape-form gradients of `kmeans` and `lse` at `Float64`

`dirTape`/`dirTapeRef` (`TapeKMeans.lean`) against the closure-form `KMeans.dir`, and
`lseGradientTape` against `Lse.gradient`, on the reference files of `benchmarks/gradbench/reference`
(GradBench's criterion, `NumLeanADGradBenchTests.check`) and entry by entry against the closure
form (identical to the last bit: the same operations in the same order).
-/

open NumLean (Tensor Float64)
open NumLeanAD NumLeanADNumLeanTests NumLeanADNumLeanTests.Tape NumLeanADGradBench
  NumLeanADGradBenchTests

/-! ## `kmeans` -/

/-- Decode a `kmeans` reference file, run `dir` in the three forms and compare: the tape forms
against the reference by GradBench's criterion and against the closure form by the maximal entry
distance. -/
def checkKMeans (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let prow ← ofExcept (getField input "points" >>= getRows)
  let crow ← ofExcept (getField input "centroids" >>= getRows)
  let d := (prow.getD 0 #[]).size
  let P ← ofExcept (matrixOf "points" prow prow.size d)
  let expected := flattenJson (← ofExcept (getOutput j "dir"))
  match crow.size with
  | 0 => throw (IO.userError s!"{file}: no centroids")
  | k + 1 =>
    let C ← ofExcept (matrixOf "centroids" crow (k + 1) d)
    let closure := KMeans.dir P C
    let tape := NumLeanADNumLeanTests.Tape.KMeans.dirTape P C
    let tapeRef := NumLeanADNumLeanTests.Tape.KMeans.dirTapeRef P C
    for (name, g) in [("tape", tape), ("tapeRef", tapeRef)] do
      if let some (i, a, b) := firstMismatch (toArrayMat g) expected then
        throw (IO.userError s!"MISMATCH {file} {name} at {i}: got {a}, expected {b}")
    let dist := max (maxAbsDiff tape closure) (maxAbsDiff tapeRef closure)
    IO.println s!"ok {file} tape vs closure: {dist}"

/--
info: ok kmeans-k2-n8-d2.json tape vs closure: 0.000000
ok kmeans-k3-n16-d4.json tape vs closure: 0.000000
-/
#guard_msgs in
#eval ["kmeans-k2-n8-d2.json", "kmeans-k3-n16-d4.json"].forM checkKMeans

/-! ## `lse` -/

/-- Decode an `lse` reference file and compare `lseGradientTape` likewise. -/
def checkLse (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  let expected := flattenJson (← ofExcept (getOutput j "gradient"))
  if h : 0 < x.size then
    let xs := ofArrayPos x h
    let closure := Lse.gradient xs
    let tape := NumLeanADNumLeanTests.Tape.Lse.lseGradientTape xs
    if let some (i, a, b) := firstMismatch (toArray tape) expected then
      throw (IO.userError s!"MISMATCH {file} tape at {i}: got {a}, expected {b}")
    IO.println s!"ok {file} tape vs closure: {maxAbsDiff tape closure}"
  else throw (IO.userError s!"{file}: empty x")

/--
info: ok lse-n4.json tape vs closure: 0.000000
ok lse-n16.json tape vs closure: 0.000000
ok lse-n128.json tape vs closure: 0.000000
-/
#guard_msgs in
#eval ["lse-n4.json", "lse-n16.json", "lse-n128.json"].forM checkLse
