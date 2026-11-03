module

meta import NumLeanADGradBenchTests.Common

/-!
# Timing of the GradBench primals at `Float64`

Run with `lake lean NumLeanADGradBenchTests/Timing.lean` (`lake env lean` lacks the dynlib flags).
For every reference input (`benchmarks/gradbench/reference/index.json`) the primal runs once as a
warm-up and then `BENCH_REPS` times (default 5); the table has the median and minimum wall time in
µs, and the start of the encoded output (so that the call cannot be dropped). Inputs are decoded
by `NumLeanADGradBench.prepare`, as in the GradBench tool. `BENCH_INPUTS` selects inputs: a comma
separated list of substrings of the file names (e.g. `llsq,lse-n128`); default all.
`NumLeanADGradBench` is precompiled (`precompileModules`), so the primals run natively; the loop
around them is interpreted.
-/

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Timing

/-- Wall time of one call in nanoseconds, and its value. -/
def timeOnce {α : Type} (f : Unit → α) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let v := f ()
  let t1 ← IO.monoNanosNow
  return (t1 - t0, v)

def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0 else s[s.size / 2]!

def main : IO Unit := do
  let reps := ((← IO.getEnv "BENCH_REPS").bind String.toNat?).getD 5
  let sel := ((← IO.getEnv "BENCH_INPUTS").map fun v =>
    (v.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")).getD []
  let index ← loadJson "index.json"
  let files ← ofExcept (index.getObjVal? "files" >>= Json.getArr?)
  let files ← files.mapM fun f => ofExcept f.getStr?
  let files := files.filter fun f => sel.isEmpty || sel.any fun s => (f.splitOn s).length > 1
  let load ← (do
    let s ← IO.FS.readFile "/proc/loadavg"
    return (s.splitOn " ").take 3 |> String.intercalate " ") <|> pure "?"
  IO.println s!"GradBench primals at Float64, {reps} reps after one warm-up, load average {load}"
  IO.println ""
  IO.println "| eval | input | median µs | min µs | value |"
  IO.println "|---|---|---:|---:|---|"
  for file in files do
    let j ← loadJson file
    let ev ← ofExcept (j.getObjVal? "eval" >>= Json.getStr?)
    let input ← ofExcept (j.getObjVal? "input")
    let some p ← prepare ev (primalFunction ev) input
      | IO.println s!"| {ev} | {file} | — | — | unsupported |"; continue
    let (_, v) ← timeOnce p
    let mut times : Array Nat := #[]
    for _ in [0:reps] do
      let (t, _) ← timeOnce p
      times := times.push t
    let v := v.compress.take 28
    let med := median times
    let mn := times.foldl min (times.getD 0 0)
    IO.println s!"| {ev} | {file} | {med / 1000}.{(med % 1000) / 100} | {mn / 1000}.{(mn % 1000) / 100} | `{v}` |"

end NumLeanADGradBenchTests.Timing

#eval NumLeanADGradBenchTests.Timing.main
