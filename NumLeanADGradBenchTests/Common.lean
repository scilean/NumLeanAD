module

public import NumLeanADGradBench
public import NumLeanADGradBench.Json

@[expose] public section

/-!
# Reference checks of the GradBench primals at `Float64`

`benchmarks/gradbench/reference/*.json` (from GradBench's `tools/manual`, HEAD 4bac478) hold
`{"eval", "input", "outputs": {…}}`. The checks load a file with `Lean.Json`, build the tensors with
the decoders of `NumLeanADGradBench/Json.lean`, run the primal at `R := Float64` and apply
GradBench's criterion `|a − b| / max 1 (|a| + |b|) ≤ 1e-4` per value, printing one line per file.
-/

namespace NumLeanADGradBenchTests

open Lean NumLean NumLeanADGradBench

/-- The reference directory, relative to the package root (where `lake build` runs). -/
def refDir : String := "benchmarks/gradbench/reference"

def loadJson (file : String) : IO Json := do
  let s ← IO.FS.readFile (refDir ++ "/" ++ file)
  ofExcept (Json.parse s)

/-- GradBench's criterion: `|a − b| / max 1 (|a| + |b|) ≤ 1e-4`. -/
def close (a b : Float) : Bool :=
  Float.abs (a - b) / max 1 (Float.abs a + Float.abs b) ≤ 1e-4

/-- `none` if all pairs are close, else the first bad index with the two values. -/
def firstMismatch (got expected : Array Float) : Option (Nat × Float × Float) :=
  if got.size ≠ expected.size then some (got.size, got.size.toFloat, expected.size.toFloat)
  else
    (List.range got.size).findSome? fun i =>
      match got[i]?, expected[i]? with
      | some g, some e => if close g e then none else some (i, g, e)
      | _, _ => some (i, 0, 0)

/-- One line per file: `ok <file>` or `MISMATCH <file> at <index>: got …, expected …`. -/
def report (file : String) (got expected : Array Float) : IO Unit :=
  match firstMismatch got expected with
  | none => IO.println s!"ok        {file}"
  | some (i, g, e) =>
    IO.println s!"MISMATCH  {file} at {i}: got {g}, expected {e} (sizes {got.size}/{expected.size})"

end NumLeanADGradBenchTests
