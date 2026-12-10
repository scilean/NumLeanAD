/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADGradBench
import NumLeanADGradBench.Json
import NumLeanADNumLeanTests.TapePrograms
import NumLeanADNumLeanTests.TapeKMeans
import NumLeanADNumLeanTests.TapeGmm
import NumLeanADNumLeanTests.TapeLstm
import NumLeanADNumLeanTests.TapeEngine

/-!
# The tape form against the closure form, compiled, at `Float64`

`lake build tapebench && taskset -c <core> .lake/build/bin/tapebench [--reps N]`.

One row per `llsq` reference input (`Benchmarks/gradbench/reference/llsq-*.json`): the closure-form
`Llsq.gradientClosure` the engine emits, the hand-written tape form `gradientTape` (Horner's step tape
`Unit`) and `gradientTapeAcc` (the accumulator taped per Horner step), and the `ode` inputs:
`Ode.gradient` against `odeGradientTape` (`Tests/NumLeanADNumLeanTests/TapePrograms.lean`), the `kmeans`
inputs: `KMeans.dir` against `dirTape` (the point tapes copied into the slab) and `dirTapeRef` (by
reference), the `lse` inputs: `Lse.gradient` against `lseGradientTape`
(`Tests/NumLeanADNumLeanTests/TapeKMeans.lean`), and the `gmm` inputs: `Gmm.jacobianLoops` against
`jacobianTape` (the point tapes in the dense stacks) and `jacobianTapeRef` (by reference,
`Tests/NumLeanADNumLeanTests/TapeGmm.lean`), and the `lstm` inputs: `Lstm.jacobian` against the dense
one-pass `jacobianTape`, with the by-reference `jacobianTapeRef` as the variant and a third
column `tape2`, the dense tape with the closure form's two passes through the layers
(`Tests/NumLeanADNumLeanTests/TapeLstm.lean`). Each runs once as a warm-up and then `reps` times
(default 50); the table has the median and minimum wall time in µs and the ratio of medians,
closure over tape; the `variant` columns hold the second tape form of the row (`tapeAcc` for
`llsq`, the by-reference tape for `kmeans`). `check` is the maximal entry distance between the tape
results and the closure result. Single-threaded: pin it with `taskset`.
-/

open Lean NumLean NumLeanADGradBench NumLeanADNumLeanTests.Tape

namespace NumLeanADTapeBench

/-- The timed application behind an opaque `IO` boundary (`NumLeanADMicroBench.call`). -/
@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

/-- The median of the samples (upper median for an even count). -/
def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

/-- Nanoseconds as `µs` with two decimals. -/
def micros (ns : Nat) : String :=
  let c := (ns + 5) / 10
  s!"{c / 100}.{(c % 100) / 10}{c % 10}"

/-- A nonnegative float with two decimals. -/
def fixed2 (x : Float) : String :=
  let c := (x * 100 + 0.5).floor.toUInt64.toNat
  s!"{c / 100}.{(c % 100) / 10}{c % 10}"

/-- One warm-up and `reps` timed runs of `p`; the samples in ns and the last result. -/
def timeIt {α : Type} (reps : Nat) (p : Unit → α) : IO (Array Nat × α) := do
  let mut r ← call p
  let mut times : Array Nat := #[]
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    r ← call p
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  return (times, r)

/-- `median | min` of the samples. -/
def cell (times : Array Nat) : String :=
  s!"{micros (median times)} | {micros (times.foldl min (times[0]?.getD 0))}"

/-- The ratio of the medians of two sample sets. -/
def ratio (a b : Array Nat) : String := fixed2 ((median a).toFloat / (median b).toFloat)

/-- `max |aᵢ − bᵢ|` over the entries. -/
def maxAbsDiff {n : Nat} (a b : Float64^[n]) : Float := Id.run do
  let mut m : Float := 0
  for k in List.finRange n do
    let d := Float.abs (a[k] - b[k])
    if d > m then m := d
  return m

/-- `max |aᵢ − bᵢ|` over the entries of two tensors at any index type. -/
def maxAbsDiffIdx {I : Type} {nI : Nat} [IndexType I nI] (a b : Tensor Float64 I) : Float := Id.run do
  let mut m : Float := 0
  for k in List.finRange nI do
    let i : I := IndexType.fromFin k
    let d := Float.abs (a[i] - b[i])
    if d > m then m := d
  return m

/-- The reference directory, relative to the package root. -/
def refDir : String := "Benchmarks/gradbench/reference"

/-- A parsed reference file. -/
def loadJson (file : String) : IO Json := do
  ofExcept (Json.parse (← IO.FS.readFile (refDir ++ "/" ++ file)))

/-- The `llsq` rows. -/
def llsqRow (reps : Nat) (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  let n ← ofExcept (getField input "n" >>= Json.getNat?)
  let xs := ofArray x
  let (tc, rc) ← timeIt reps fun _ => Llsq.gradientClosure xs n
  let (tt, rt) ← timeIt reps fun _ => gradientTape xs n
  let (ta, ra) ← timeIt reps fun _ => gradientTapeAcc xs n
  let (tc2, _) ← timeIt reps fun _ => Llsq.gradientClosure xs n
  let check := max (maxAbsDiff rt rc) (maxAbsDiff ra rc)
  IO.println s!"| llsq | {file} | {cell tc} | {cell tt} | {ratio tc tt} | {cell ta} | \
    {ratio tc ta} | {cell tc2} | {check} |"

/-- The `llsq` row of the engine's tape form, against the closure form and the two hand-written
tape forms. -/
def llsqEngineRow (reps : Nat) (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  let n ← ofExcept (getField input "n" >>= Json.getNat?)
  let xs := ofArray x
  let (tc, rc) ← timeIt reps fun _ => Llsq.gradientClosure xs n
  let (te, re) ← timeIt reps fun _ => NumLeanADNumLeanTests.TapeEngine.llsqGradientStack xs n
  let (tt, _) ← timeIt reps fun _ => gradientTape xs n
  let (ta, _) ← timeIt reps fun _ => gradientTapeAcc xs n
  IO.println s!"| {file} | {cell tc} | {cell te} | {ratio tc te} | {cell tt} | {cell ta} | \
    {maxAbsDiff re rc} |"

/-- The `ode` rows. -/
def odeRow (reps : Nat) (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  let s ← ofExcept (getField input "s" >>= Json.getNat?)
  if h : 0 < x.size then
    let xs := ofArrayPos x h
    let (tc, rc) ← timeIt reps fun _ => Ode.gradient xs s
    let (tt, rt) ← timeIt reps fun _ => odeGradientTape xs s
    let (tc2, _) ← timeIt reps fun _ => Ode.gradient xs s
    IO.println s!"| ode | {file} | {cell tc} | {cell tt} | {ratio tc tt} | — | — | {cell tc2} | \
      {maxAbsDiff rt rc} |"

/-- The `kmeans` rows: `dir` in the closure form, with the copied tape and with the tape by
reference. -/
def kmeansRow (reps : Nat) (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let prow ← ofExcept (getField input "points" >>= getRows)
  let crow ← ofExcept (getField input "centroids" >>= getRows)
  let d := (prow.getD 0 #[]).size
  let P ← ofExcept (matrixOf "points" prow prow.size d)
  match crow.size with
  | 0 => throw (IO.userError s!"{file}: no centroids")
  | k + 1 =>
    let C ← ofExcept (matrixOf "centroids" crow (k + 1) d)
    let (tc, rc) ← timeIt reps fun _ => KMeans.dir P C
    let (tt, rt) ← timeIt reps fun _ => NumLeanADNumLeanTests.Tape.KMeans.dirTape P C
    let (tr, rr) ← timeIt reps fun _ => NumLeanADNumLeanTests.Tape.KMeans.dirTapeRef P C
    let (tc2, _) ← timeIt reps fun _ => KMeans.dir P C
    let check := max (maxAbsDiffIdx rt rc) (maxAbsDiffIdx rr rc)
    IO.println s!"| kmeans | {file} | {cell tc} | {cell tt} | {ratio tc tt} | {cell tr} | \
      {ratio tc tr} | {cell tc2} | {check} |"

/-- The `lse` rows. -/
def lseRow (reps : Nat) (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let x ← ofExcept (getField input "x" >>= getFloats)
  if h : 0 < x.size then
    let xs := ofArrayPos x h
    let (tc, rc) ← timeIt reps fun _ => Lse.gradient xs
    let (tt, rt) ← timeIt reps fun _ => NumLeanADNumLeanTests.Tape.Lse.lseGradientTape xs
    let (tc2, _) ← timeIt reps fun _ => Lse.gradient xs
    IO.println s!"| lse | {file} | {cell tc} | {cell tt} | {ratio tc tt} | — | — | {cell tc2} | \
      {maxAbsDiff rt rc} |"

/-- The maximal entry distance between two parameter tuples of `gmm`. -/
def gmmDist {d k : Nat} (a b : Gmm.Params Float64 d k) : Float :=
  max (max (maxAbsDiff a.1 b.1) (maxAbsDiffIdx a.2.1 b.2.1))
    (max (maxAbsDiffIdx a.2.2.1 b.2.2.1) (maxAbsDiffIdx a.2.2.2 b.2.2.2))

/-- The `gmm` rows: the jacobian in the closure form, with the copied tapes and with the tapes by
reference. -/
def gmmRow (reps : Nat) (file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let d ← ofExcept (getField input "d" >>= Json.getNat?)
  let k ← ofExcept (getField input "k" >>= Json.getNat?)
  let n ← ofExcept (getField input "n" >>= Json.getNat?)
  let m ← ofExcept (getField input "m" >>= Json.getNat?)
  let gamma ← ofExcept (getField input "gamma" >>= getFloat)
  let alpha ← ofExcept (getField input "alpha" >>= getFloats)
  let mu ← ofExcept (getField input "mu" >>= getRows)
  let q ← ofExcept (getField input "q" >>= getRows)
  let l ← ofExcept (getField input "l" >>= getRows)
  let x ← ofExcept (getField input "x" >>= getRows)
  match k with
  | 0 => throw (IO.userError s!"{file}: k = 0")
  | k' + 1 =>
    let alpha' ← ofExcept (vectorOf "alpha" alpha (k' + 1))
    let mu' ← ofExcept (matrixOf "mu" mu (k' + 1) d)
    let q' ← ofExcept (matrixOf "q" q (k' + 1) d)
    let l' ← ofExcept (triMatrixOf "l" l (k' + 1) d)
    let x' ← ofExcept (matrixOf "x" x n d)
    let (tc, rc) ← timeIt reps fun _ => Gmm.jacobianLoops alpha' mu' q' l' x' m gamma
    let (tt, rt) ← timeIt reps fun _ =>
      NumLeanADNumLeanTests.Tape.Gmm.jacobianTape alpha' mu' q' l' x' m gamma
    let (tr, rr) ← timeIt reps fun _ =>
      NumLeanADNumLeanTests.Tape.Gmm.jacobianTapeRef alpha' mu' q' l' x' m gamma
    let (tc2, _) ← timeIt reps fun _ => Gmm.jacobianLoops alpha' mu' q' l' x' m gamma
    let check := max (gmmDist rt rc) (gmmDist rr rc)
    IO.println s!"| gmm | {file} | {cell tc} | {cell tt} | {ratio tc tt} | {cell tr} | \
      {ratio tc tr} | {cell tc2} | {check} |"

/-- The maximal entry distance between two parameter pairs of `lstm`. -/
def lstmDist {l b : Nat} (a c : Lstm.Params Float64 l b) : Float :=
  max (maxAbsDiffIdx a.1 c.1) (maxAbsDiffIdx a.2 c.2)

/-- The `lstm` rows: the jacobian in the closure form, the dense one-pass tape, the by-reference
tape, and (in place of the second closure column) the dense two-pass tape `tape2`. -/
def lstmRow (reps : Nat) (file : String) : IO Unit := do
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
  match sq.size with
  | 0 => throw (IO.userError s!"{file}: empty sequence")
  | c + 1 =>
    let Q ← ofExcept (matrixOf "sequence" sq (c + 1) b)
    let (tc, rc) ← timeIt reps fun _ => Lstm.jacobian W E S Q
    let (tt, rt) ← timeIt reps fun _ => NumLeanADNumLeanTests.Tape.Lstm.jacobianTape W E S Q
    let (tr, rr) ← timeIt reps fun _ => NumLeanADNumLeanTests.Tape.Lstm.jacobianTapeRef W E S Q
    let (t2, r2) ← timeIt reps fun _ => NumLeanADNumLeanTests.Tape.Lstm.jacobianTape2 W E S Q
    let check := max (max (lstmDist rt rc) (lstmDist rr rc)) (lstmDist r2 rc)
    IO.println s!"| lstm | {file} | {cell tc} | {cell tt} | {ratio tc tt} | {cell tr} | \
      {ratio tc tr} | tape2: {cell t2} ({ratio tc t2}) | {check} |"

/-- `--reps N`. -/
def parseReps (args : List String) : Option Nat :=
  match args with
  | "--reps" :: v :: _ => String.toNat? v
  | _ :: rest => parseReps rest
  | [] => none

end NumLeanADTapeBench

open NumLeanADTapeBench in
/-- The driver: the table over the `llsq` and `ode` reference inputs. -/
def main (args : List String) : IO Unit := do
  let reps := (parseReps args).getD 50
  let load ← (do
    let s ← IO.FS.readFile "/proc/loadavg"
    return (s.splitOn " ").take 3 |> String.intercalate " ") <|> pure "?"
  IO.println s!"Tape form against closure form at Float64 (`tapebench`), {reps} reps after one \
    warm-up, load average {load}"
  IO.println ""
  IO.println "| eval | input | closure med | min µs | tape med | min µs | closure/tape | \
    variant med | min µs | closure/variant | closure again med | min µs | max |tape − closure| |"
  IO.println "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|"
  for n in ["n16", "n64"] do
    for m in ["m4", "m8", "m16", "m32", "m64", "m128"] do
      llsqRow reps s!"llsq-{n}-{m}.json"
  for file in ["ode-n4-s1.json", "ode-n4-s10.json", "ode-n16-s1.json", "ode-n16-s10.json"] do
    odeRow reps file
  for file in ["kmeans-k2-n8-d2.json", "kmeans-k3-n16-d4.json"] do
    kmeansRow reps file
  for file in ["lse-n4.json", "lse-n16.json", "lse-n128.json"] do
    lseRow reps file
  for file in ["gmm-d2-k5-n10.json", "gmm-d10-k5-n10.json"] do
    gmmRow reps file
  for file in ["lstm-l2-c4.json", "lstm-l2-c16.json", "lstm-l4-c16.json"] do
    lstmRow reps file
  IO.println ""
  IO.println "The engine's tape form of `llsq` (`TapeEngine.llsqGradientStack`):"
  IO.println ""
  IO.println "| input | closure med | min µs | engine tape med | min µs | closure/engine | \
    hand `gradientTape` med | min µs | hand `gradientTapeAcc` med | min µs | max |engine − closure| |"
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|"
  for n in ["n16", "n64"] do
    for m in ["m4", "m32", "m128"] do
      llsqEngineRow reps s!"llsq-{n}-{m}.json"
