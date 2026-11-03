module

meta import NumLeanADGradBenchTests.Common

/-!
# Timing of the GradBench primals at `Float64`

Run with `lake lean NumLeanADGradBenchTests/Timing.lean` (`lake env lean` lacks the dynlib flags).
For every reference input (`benchmarks/gradbench/reference/index.json`) the primal runs once as a
warm-up and then `BENCH_REPS` times (default 5); the table has the median and minimum wall time in
µs, and the value (so that the call cannot be dropped). `BENCH_INPUTS` selects inputs: a comma
separated list of substrings of the file names (e.g. `llsq,lse-n128`); default all.
`NumLeanADGradBench` is precompiled (`precompileModules`), so the primals run natively; the loop
around them is interpreted.
-/

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Timing

/-- The primal of a reference file as a closure over its loaded input, or `none` if the eval or
the shapes are not supported. The parsing is the one of `<Eval>Test.lean`. -/
def prepare (ev : String) (j : Json) : IO (Option (Unit → Float)) := do
  match ev with
  | "hello" =>
    let x ← ofExcept (j.getObjVal? "input" >>= getFloat)
    return some fun _ => Hello.square (R := Float64) x
  | "llsq" =>
    let x ← ofExcept (getInput j "x" >>= getFloats)
    let n ← ofExcept (getInput j "n" >>= Json.getNat?)
    let xs := ofArray x
    return some fun _ => Llsq.primal xs n
  | "lse" =>
    let x ← ofExcept (getInput j "x" >>= getFloats)
    if h : 0 < x.size then
      let xs := ofArrayPos x h
      return some fun _ => Lse.primal xs
    else return none
  | "ode" =>
    let x ← ofExcept (getInput j "x" >>= getFloats)
    let s ← ofExcept (getInput j "s" >>= Json.getNat?)
    let xs := ofArray x
    return some fun _ => (toArray (Ode.primal xs s)).foldl (· + ·) 0
  | "det" =>
    let a ← ofExcept (getInput j "A" >>= getFloats)
    let ell ← ofExcept (getInput j "ell" >>= Json.getNat?)
    let A := ofArrayMatD a ell ell
    return some fun _ => Det.primal ell A
  | "kmeans" =>
    let (p, n, d) ← ofExcept (getInput j "points" >>= getFloatMatrix)
    let (c, k, _) ← ofExcept (getInput j "centroids" >>= getFloatMatrix)
    let P := ofArrayMatD p n d
    let C := ofArrayMatD c (k - 1 + 1) d
    return some fun _ => KMeans.cost P C
  | "gmm" =>
    let d ← ofExcept (getInput j "d" >>= Json.getNat?)
    let k ← ofExcept (getInput j "k" >>= Json.getNat?)
    let n ← ofExcept (getInput j "n" >>= Json.getNat?)
    let m ← ofExcept (getInput j "m" >>= Json.getNat?)
    let gamma ← ofExcept (getInput j "gamma" >>= getFloat)
    let alpha ← ofExcept (getInput j "alpha" >>= getFloats)
    let (mu, _, _) ← ofExcept (getInput j "mu" >>= getFloatMatrix)
    let (q, _, _) ← ofExcept (getInput j "q" >>= getFloatMatrix)
    let (l, _, _) ← ofExcept (getInput j "l" >>= getFloatMatrix)
    let (x, _, _) ← ofExcept (getInput j "x" >>= getFloatMatrix)
    let t := Gmm.triSize d
    let k1 := k - 1 + 1
    let alpha' := ofArrayVecD alpha k1
    let mu' := ofArrayMatD mu k1 d
    let q' := ofArrayMatD q k1 d
    let l' := ofArrayMatD l k1 t
    let x' := ofArrayMatD x n d
    return some fun _ => Gmm.objective (k := k - 1) alpha' mu' q' l' x' m gamma
  | "lstm" =>
    let (mp, rows, cols) ← ofExcept (getInput j "main_params" >>= getFloatMatrix)
    let (ep, _, _) ← ofExcept (getInput j "extra_params" >>= getFloatMatrix)
    let (st, _, _) ← ofExcept (getInput j "state" >>= getFloatMatrix)
    let (sq, c, _) ← ofExcept (getInput j "sequence" >>= getFloatMatrix)
    let l := rows / 2
    let b := cols / 4
    let W := ofArrayMainParams mp l b
    let E := ofArrayMatD ep 3 b
    let S := ofArrayState st l b
    let Q := ofArrayMatD sq (c - 1 + 1) b
    return some fun _ => Lstm.objective (c := c - 1) W E S Q
  | _ => return none

/-- Wall time of one call in nanoseconds, and its value. -/
def timeOnce (f : Unit → Float) : IO (Nat × Float) := do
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
    let some f ← prepare ev j
      | IO.println s!"| {ev} | {file} | — | — | unsupported |"; continue
    let (_, v) ← timeOnce f
    let mut times : Array Nat := #[]
    for _ in [0:reps] do
      let (t, _) ← timeOnce f
      times := times.push t
    let med := median times
    let mn := times.foldl min (times.getD 0 0)
    IO.println s!"| {ev} | {file} | {med / 1000}.{(med % 1000) / 100} | {mn / 1000}.{(mn % 1000) / 100} | {v} |"

end NumLeanADGradBenchTests.Timing

#eval NumLeanADGradBenchTests.Timing.main
