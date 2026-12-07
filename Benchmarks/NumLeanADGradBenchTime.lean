/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADGradBench
import NumLeanADGradBench.Json

/-!
# Compiled timing of the GradBench primals at `Float64`

`lake build gradbench-time && .lake/build/bin/gradbench-time [--inputs llsq,lse-n128] [--reps N]`.
One row per reference input (`Benchmarks/gradbench/reference/index.json`) and served function, the primal and the gradient where the tool has it (decoded by
`NumLeanADGradBench.prepare`, as in the tool) runs once as a warm-up, then `BENCH_REPS` times
(default 20, or `--reps`); the table has the median and minimum wall time of the computation in µs,
the median time of encoding its result to `Json` (measured separately, outside the computation), and
the start of the output. Single-threaded, so `taskset -c <core>` pins it to a quiet core.
-/

open Lean NumLeanADGradBench

/-- The reference directory, relative to the package root. -/
def refDir : String := "Benchmarks/gradbench/reference"

/-- A parsed reference file. -/
def loadJson (file : String) : IO Json := do
  NumLeanADGradBench.ofExcept (Json.parse (← IO.FS.readFile (refDir ++ "/" ++ file)))

/-- The median of the samples (upper median for an even count). -/
def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

/-- Nanoseconds as `µs` with one decimal. -/
def micros (ns : Nat) : String := s!"{ns / 1000}.{(ns % 1000) / 100}"

/-- `--inputs a,b` (substrings of the file names) and `--reps N`. -/
partial def parseArgs (args : List String) (sel : List String) (reps : Option Nat) :
    List String × Option Nat :=
  match args with
  | "--inputs" :: v :: rest =>
    let parts : List String := (String.splitOn v ",").map fun (x : String) => x.trimAscii.toString
    parseArgs rest (parts.filter fun x => x ≠ "") reps
  | "--reps" :: v :: rest => parseArgs rest sel (String.toNat? v)
  | _ :: rest => parseArgs rest sel reps
  | [] => (sel, reps)

/-- `--message FILE --reps N`: the `evaluate` message in `FILE` (one JSON object with `module`,
`function`, `input`, as in a GradBench log) prepared once and computed `N` times, the result not
encoded: what a profile of the computation alone samples (`Benchmarks/scripts/prof/`). Prints the
median and minimum in µs. -/
def runMessage (file : String) (reps : Nat) : IO Unit := do
  let m ← NumLeanADGradBench.ofExcept (Json.parse (← IO.FS.readFile file))
  let md ← NumLeanADGradBench.ofExcept (m.getObjVal? "module" >>= Json.getStr?)
  let fn ← NumLeanADGradBench.ofExcept (m.getObjVal? "function" >>= Json.getStr?)
  let input ← NumLeanADGradBench.ofExcept (m.getObjVal? "input")
  let some p ← prepare md fn input | throw (IO.userError s!"{md}/{fn}: unsupported")
  let mut times : Array Nat := #[]
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    let _ ← call p
    let t1 ← IO.monoNanosNow
    times := times.push (t1 - t0)
  let mn := times.foldl min (times.getD 0 0)
  IO.println s!"{md} {fn}: {reps} reps, median {micros (median times)} µs, min {micros mn} µs"

/-- The driver: the table for the selected reference inputs, or one message (`--message`). -/
def main (args : List String) : IO Unit := do
  if let "--message" :: file :: rest := args then
    let reps := (match rest with | "--reps" :: v :: _ => v.toNat? | _ => none).getD 10
    return ← runMessage file reps
  let (sel, repsArg) := parseArgs args [] none
  let reps := repsArg.getD (((← IO.getEnv "BENCH_REPS").bind String.toNat?).getD 20)
  let index ← loadJson "index.json"
  let files ← NumLeanADGradBench.ofExcept (index.getObjVal? "files" >>= Json.getArr?)
  let files ← files.mapM fun (f : Json) => NumLeanADGradBench.ofExcept f.getStr?
  let files := files.filter fun f => sel.isEmpty || sel.any fun s => (f.splitOn s).length > 1
  let load ← (do
    let s ← IO.FS.readFile "/proc/loadavg"
    return (s.splitOn " ").take 3 |> String.intercalate " ") <|> pure "?"
  IO.println s!"GradBench primals at Float64, compiled (`gradbench-time`), {reps} reps after one warm-up, load average {load}"
  IO.println ""
  IO.println "| eval | function | input | median µs | min µs | encode µs | output |"
  IO.println "|---|---|---|---:|---:|---:|---|"
  for file in files do
    let j ← loadJson file
    let ev ← NumLeanADGradBench.ofExcept (j.getObjVal? "eval" >>= Json.getStr?)
    let input ← NumLeanADGradBench.ofExcept (j.getObjVal? "input")
    let some info := findModule ev
      | IO.println s!"| {ev} | — | {file} | — | — | — | unknown module |"; continue
    -- the primal, then the gradient where the tool serves it
    for fn in info.functions do
      let some p ← prepare ev fn input
        | IO.println s!"| {ev} | {fn} | {file} | — | — | — | unsupported |"; continue
      let v := (← call p).get
      let mut times : Array Nat := #[]
      let mut encodeTimes : Array Nat := #[]
      let mut sink : Nat := 0
      for _ in [0:reps] do
        let t0 ← IO.monoNanosNow
        let r ← call p
        let t1 ← IO.monoNanosNow
        let y ← call fun _ => r.get
        let t2 ← IO.monoNanosNow
        sink := sink + y.compress.length
        times := times.push (t1 - t0)
        encodeTimes := encodeTimes.push (t2 - t1)
      if sink = 0 then IO.println "(empty output)"
      let mn := times.foldl min (times.getD 0 0)
      IO.println s!"| {ev} | {fn} | {file} | {micros (median times)} | {micros mn} | {micros (median encodeTimes)} | `{v.compress.take 36}` |"
