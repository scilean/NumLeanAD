/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanADNumLeanTests.TapeKMeans
import NumLeanADNumLeanTests.TapeGmm
import NumLeanADNumLeanTests.TapeLstm
import NumLeanADNumLeanTests.FiniteDifference
import NumLeanADGradBenchTests.Common
meta import NumLeanADNumLeanTests.TapeKMeans
meta import NumLeanADNumLeanTests.TapeGmm
meta import NumLeanADNumLeanTests.TapeLstm
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLeanADGradBenchTests.Common
meta import NumLeanADGradBench.Json
meta import NumLean

/-!
# The tape-form gradients of `kmeans`, `lse`, `gmm` and `lstm` at `Float64`

`dirTape`/`dirTapeRef` (`TapeKMeans.lean`) against the closure-form `KMeans.dir`,
`lseGradientTape` against `Lse.gradient`, `jacobianTape`/`jacobianTapeRef` (`TapeGmm.lean`)
against `Gmm.jacobianLoops`, and the three `lstm` tape forms (`TapeLstm.lean`) against `Lstm.jacobian`,
on the reference files of `Benchmarks/gradbench/reference` (GradBench's criterion,
`NumLeanADGradBenchTests.check`) and entry by entry against the closure form: identical to the
last bit where the operations are the same in the same order (`lstm`'s one-pass backward
`jacobianTape`/`jacobianTapeRef` sums two cotangents the closure form pulls back separately, and
is within `1e-12`).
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

/-! ## `gmm` -/

/-- The maximal entry distance between two parameter tuples of `gmm`. -/
def gmmDist {d k : Nat} (a b : Gmm.Params Float64 d k) : Float :=
  max (max (maxAbsDiff a.1 b.1) (maxAbsDiff a.2.1 b.2.1))
    (max (maxAbsDiff a.2.2.1 b.2.2.1) (maxAbsDiff a.2.2.2 b.2.2.2))

/-- Decode a `gmm` reference file (as `Json.lean`'s `prepare` does), run the jacobian in the three
forms and compare: the tape forms against the reference field by field (`alpha` flat, `mu`, `q`,
`l` as rows) and against the closure form by the maximal entry distance. -/
def checkGmm (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let d ← ofExcept (getField input "d" >>= Lean.Json.getNat?)
  let k ← ofExcept (getField input "k" >>= Lean.Json.getNat?)
  let n ← ofExcept (getField input "n" >>= Lean.Json.getNat?)
  let m ← ofExcept (getField input "m" >>= Lean.Json.getNat?)
  let gamma ← ofExcept (getField input "gamma" >>= getFloat)
  let alpha ← ofExcept (getField input "alpha" >>= getFloats)
  let mu ← ofExcept (getField input "mu" >>= getRows)
  let q ← ofExcept (getField input "q" >>= getRows)
  let l ← ofExcept (getField input "l" >>= getRows)
  let x ← ofExcept (getField input "x" >>= getRows)
  let outJ ← ofExcept (getOutput j "jacobian")
  match k with
  | 0 => throw (IO.userError s!"{file}: k = 0")
  | k' + 1 =>
    let alpha' ← ofExcept (vectorOf "alpha" alpha (k' + 1))
    let mu' ← ofExcept (matrixOf "mu" mu (k' + 1) d)
    let q' ← ofExcept (matrixOf "q" q (k' + 1) d)
    let l' ← ofExcept (triMatrixOf "l" l (k' + 1) d)
    let x' ← ofExcept (matrixOf "x" x n d)
    let closure := Gmm.jacobianLoops alpha' mu' q' l' x' m gamma
    let tape := NumLeanADNumLeanTests.Tape.Gmm.jacobianTape alpha' mu' q' l' x' m gamma
    let tapeRef := NumLeanADNumLeanTests.Tape.Gmm.jacobianTapeRef alpha' mu' q' l' x' m gamma
    for (name, g) in [("tape", tape), ("tapeRef", tapeRef)] do
      let fields : List (String × Array Float) :=
        [("alpha", toArray g.1), ("mu", toArrayMat g.2.1), ("q", toArrayMat g.2.2.1),
          ("l", toArrayIdx g.2.2.2)]
      for (field, got) in fields do
        let expected := flattenJson (← ofExcept (outJ.getObjVal? field))
        if let some (i, a, b) := firstMismatch got expected then
          throw (IO.userError s!"MISMATCH {file} {name} {field} at {i}: got {a}, expected {b}")
    let dist := max (gmmDist tape closure) (gmmDist tapeRef closure)
    IO.println s!"ok {file} tape vs closure: {dist}"

/--
info: ok gmm-d2-k5-n10.json tape vs closure: 0.000000
ok gmm-d10-k5-n10.json tape vs closure: 0.000000
-/
#guard_msgs in
#eval ["gmm-d2-k5-n10.json", "gmm-d10-k5-n10.json"].forM checkGmm

/-! ## `lstm` -/

/-- The maximal entry distance between two parameter pairs of `lstm`. -/
def lstmDist {l b : Nat} (a c : Lstm.Params Float64 l b) : Float :=
  max (maxAbsDiff a.1 c.1) (maxAbsDiff a.2 c.2)

/-- Decode an `lstm` reference file (as `Json.lean`'s `prepare` does), run the jacobian in the
four forms and compare: the tape forms against the reference in its flat layout and against the
closure form by the maximal entry distance (`jacobianTape2` to the last bit, the one-pass forms
within `1e-12`). -/
def checkLstm (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let mp ← ofExcept (getField input "main_params" >>= getRows)
  let ep ← ofExcept (getField input "extra_params" >>= getRows)
  let st ← ofExcept (getField input "state" >>= getRows)
  let sq ← ofExcept (getField input "sequence" >>= getRows)
  let l := mp.size / 2
  let b := (mp.getD 0 #[]).size / 4
  let W ← ofExcept (mainParamsOf mp l b)
  let E ← ofExcept (matrixOf "extra_params" ep 3 b)
  let S ← ofExcept (stateOf st l b)
  let expected := flattenJson (← ofExcept (getOutput j "jacobian"))
  match sq.size with
  | 0 => throw (IO.userError s!"{file}: empty sequence")
  | c + 1 =>
    let Q ← ofExcept (matrixOf "sequence" sq (c + 1) b)
    let closure := Lstm.jacobian W E S Q
    let tape := NumLeanADNumLeanTests.Tape.Lstm.jacobianTape W E S Q
    let tape2 := NumLeanADNumLeanTests.Tape.Lstm.jacobianTape2 W E S Q
    let tapeRef := NumLeanADNumLeanTests.Tape.Lstm.jacobianTapeRef W E S Q
    for (name, g) in [("tape", tape), ("tape2", tape2), ("tapeRef", tapeRef)] do
      if let some (i, a, e) := firstMismatch (toArrayIdx g.1 ++ toArrayMat g.2) expected then
        throw (IO.userError s!"MISMATCH {file} {name} at {i}: got {a}, expected {e}")
    let d1 := max (lstmDist tape closure) (lstmDist tapeRef closure)
    IO.println s!"ok {file} tape2 vs closure: {lstmDist tape2 closure}, one pass ≤ 1e-12: \
      {decide (d1 ≤ 1e-12)}"

/--
info: ok lstm-l2-c4.json tape2 vs closure: 0.000000, one pass ≤ 1e-12: true
ok lstm-l2-c16.json tape2 vs closure: 0.000000, one pass ≤ 1e-12: true
ok lstm-l4-c16.json tape2 vs closure: 0.000000, one pass ≤ 1e-12: true
-/
#guard_msgs in
#eval ["lstm-l2-c4.json", "lstm-l2-c16.json", "lstm-l4-c16.json"].forM checkLstm
