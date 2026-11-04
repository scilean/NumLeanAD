import NumLeanADGradBench
import NumLeanADGradBench.Json
import NumLeanADNumLeanTests.TapePrograms

/-!
# The tape form against the closure form, compiled, at `Float64`

`lake build tapebench && taskset -c <core> .lake/build/bin/tapebench [--reps N]`.

One row per `llsq` reference input (`benchmarks/gradbench/reference/llsq-*.json`): the closure-form
`Llsq.gradient` the engine emits, the hand-written tape form `gradientTape` (Horner's step tape
`Unit`) and `gradientTapeAcc` (the accumulator taped per Horner step), and the `ode` inputs:
`Ode.gradient` against `odeGradientTape` (`NumLeanADNumLeanTests/TapePrograms.lean`). Each runs
once as a warm-up and then `reps` times (default 50); the table has the median and minimum wall time
in µs and the ratio of medians, closure over tape. `check` is the maximal entry distance between the
tape result and the closure result. Single-threaded: pin it with `taskset`.
-/

open Lean NumLean NumLeanADGradBench NumLeanADNumLeanTests.Tape

namespace NumLeanADTapeBench

/-- The timed application behind an opaque `IO` boundary (`NumLeanADMicroBench.call`). -/
@[noinline] def call {α : Type} (p : Unit → α) : IO α := pure (p ())

/-- The median of the samples (upper median for an even count). -/
def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

/-- Nanoseconds as `µs` with one decimal. -/
def micros (ns : Nat) : String := s!"{ns / 1000}.{(ns % 1000) / 100}"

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

/-- The reference directory, relative to the package root. -/
def refDir : String := "benchmarks/gradbench/reference"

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
  let (tc, rc) ← timeIt reps fun _ => Llsq.gradient xs n
  let (tt, rt) ← timeIt reps fun _ => gradientTape xs n
  let (ta, ra) ← timeIt reps fun _ => gradientTapeAcc xs n
  let (tc2, _) ← timeIt reps fun _ => Llsq.gradient xs n
  let check := max (maxAbsDiff rt rc) (maxAbsDiff ra rc)
  IO.println s!"| llsq | {file} | {cell tc} | {cell tt} | {ratio tc tt} | {cell ta} | \
    {ratio tc ta} | {cell tc2} | {check} |"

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
    tapeAcc med | min µs | closure/tapeAcc | closure again med | min µs | max |tape − closure| |"
  IO.println "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|"
  for n in ["n16", "n64"] do
    for m in ["m4", "m8", "m16", "m32", "m64", "m128"] do
      llsqRow reps s!"llsq-{n}-{m}.json"
  for file in ["ode-n4-s1.json", "ode-n4-s10.json", "ode-n16-s1.json", "ode-n16-s10.json"] do
    odeRow reps file
