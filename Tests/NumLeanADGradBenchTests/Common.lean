/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench
public import NumLeanADGradBench.Json

@[expose] public section

/-!
# Reference checks of the GradBench primals at `Float64`

`Benchmarks/gradbench/reference/*.json` hold `{"eval", "input", "outputs": {…}}`. A check runs the
tool's own path: `NumLeanADGradBench.prepare module fn input` for every function of the module that
the tool implements and the file has an output for, flattens both JSON values to their numbers and
applies GradBench's criterion `|a − b| / max 1 (|a| + |b|) ≤ 1e-4` per value. A mismatch, a shape
error or a function without a check throws, so the build fails; the `ok <file>` lines are pinned
with `#guard_msgs`. Run with `lake build NumLeanADGradBenchTests`.
-/

namespace NumLeanADGradBenchTests

open Lean NumLean NumLeanADGradBench

/-- The reference directory, relative to the package root (where `lake build` runs). -/
def refDir : String := "Benchmarks/gradbench/reference"

/-- A parsed reference file. -/
def loadJson (file : String) : IO Json := do
  ofExcept (Json.parse (← IO.FS.readFile (refDir ++ "/" ++ file)))

/-- GradBench's criterion: `|a − b| / max 1 (|a| + |b|) ≤ 1e-4`. -/
def close (a b : Float) : Bool :=
  Float.abs (a - b) / max 1 (Float.abs a + Float.abs b) ≤ 1e-4

/-- Every number of a JSON value, depth first (arrays in order, objects by key). -/
partial def flattenJson : Json → Array Float
  | .num n => #[n.toFloat]
  | .arr a => a.flatMap flattenJson
  | .obj kvs => kvs.foldl (fun acc _ v => acc ++ flattenJson v) #[]
  | _ => #[]

/-- `none` if all pairs are close, else the first bad index with the two values. -/
def firstMismatch (got expected : Array Float) : Option (Nat × Float × Float) :=
  if got.size ≠ expected.size then some (got.size, got.size.toFloat, expected.size.toFloat)
  else
    (List.range got.size).findSome? fun i =>
      match got[i]?, expected[i]? with
      | some g, some e => if close g e then none else some (i, g, e)
      | _, _ => some (i, 0, 0)

/-- Check one reference file through the tool's path; throws on any mismatch, prints `ok <file>`. -/
def check (module file : String) : IO Unit := do
  let j ← loadJson file
  let input ← ofExcept (j.getObjVal? "input")
  let outputs ← ofExcept (j.getObjVal? "outputs")
  let some info := findModule module | throw (IO.userError s!"{file}: unknown module {module}")
  let mut checked := 0
  for fn in info.functions do
    let .ok expected := outputs.getObjVal? fn | continue
    let some p ← prepare module fn input
      | throw (IO.userError s!"{file}: {module}/{fn} is listed but not implemented")
    let got := flattenJson (← call p).get
    let expected := flattenJson expected
    match firstMismatch got expected with
    | none => checked := checked + 1
    | some (i, g, e) =>
      throw (IO.userError
        s!"MISMATCH {file} {fn} at {i}: got {g}, expected {e} (sizes {got.size}/{expected.size})")
  if checked = 0 then throw (IO.userError s!"{file}: no output to check")
  IO.println s!"ok {file}"

/-- Check every file of a module. -/
def checkAll (module : String) (files : List String) : IO Unit := files.forM (check module)

end NumLeanADGradBenchTests
