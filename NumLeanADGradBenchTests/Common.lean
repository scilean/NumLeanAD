module

public import NumLeanADGradBench
public import Lean.Data.Json

@[expose] public section

/-!
# Reference checks of the GradBench primals at `Float64`

`benchmarks/gradbench/reference/*.json` (from GradBench's `tools/manual`, HEAD 4bac478) hold
`{"eval", "input", "outputs": {…}}`. The checks load a file with `Lean.Json`, build the tensors with
`Tensor.ofFn` from the arrays, run the primal at `R := Float64` and apply GradBench's criterion
`|a − b| / max 1 (|a| + |b|) ≤ 1e-4` per value, printing one line per file.
-/

namespace NumLeanADGradBenchTests

open Lean NumLean

/-- The reference directory, relative to the package root (where `lake build` runs). -/
def refDir : String := "benchmarks/gradbench/reference"

def ofExcept {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def loadJson (file : String) : IO Json := do
  let s ← IO.FS.readFile (refDir ++ "/" ++ file)
  ofExcept (Json.parse s)

def getFloat (j : Json) : Except String Float := (·.toFloat) <$> j.getNum?

def getFloats (j : Json) : Except String (Array Float) := do (← j.getArr?).mapM getFloat

/-- A nested array `[[…], …]` flattened row-major, with its row count and width. -/
def getFloatMatrix (j : Json) : Except String (Array Float × Nat × Nat) := do
  let rows ← (← j.getArr?).mapM getFloats
  let width := if h : 0 < rows.size then rows[0].size else 0
  return (rows.flatten, rows.size, width)

/-- The input `x` of a reference file. -/
def getInput (j : Json) (field : String) : Except String Json :=
  j.getObjVal? "input" >>= (·.getObjVal? field)

/-- The output `field` of a reference file. -/
def getOutput (j : Json) (field : String) : Except String Json :=
  j.getObjVal? "outputs" >>= (·.getObjVal? field)

/-- `Float64^[a.size]` from an array (`Tensor.ofFn`). -/
def ofArray (a : Array Float) : Float64^[a.size] :=
  Tensor.ofFn fun i => a[i]

/-- `Float64^[a.size - 1 + 1]` from a nonempty array, for the primals on `R^[n + 1]`. -/
def ofArrayPos (a : Array Float) (h : 0 < a.size) : Float64^[a.size - 1 + 1] :=
  Tensor.ofFn fun i => a[i.val]'(by have := i.isLt; omega)

/-- `Float64^[rows, cols]` from a row-major flat array. -/
def ofArrayMatrix (a : Array Float) (rows cols : Nat) (h : a.size = rows * cols) :
    Float64^[rows, cols] :=
  Tensor.ofFn fun ij => a[ij.1.val * cols + ij.2.val]'(by
    rw [h]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right ij.1.isLt ij.2.isLt)

/-- The entries of a vector tensor. -/
def toArray {n : Nat} (x : Float64^[n]) : Array Float :=
  Array.ofFn fun (i : Fin n) => x[i]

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

namespace NumLeanADGradBenchTests

open Lean NumLean

/-! Constructors without size proofs (missing entries read as `0`), for the nested layouts of
`gmm` and `lstm`; the sizes are checked by the tests before use. -/

def ofArrayVecD (a : Array Float) (n : Nat) : Float64^[n] :=
  Tensor.ofFn fun i => a.getD i.val 0

def ofArrayMatD (a : Array Float) (r c : Nat) : Float64^[r, c] :=
  Tensor.ofFn fun ij => a.getD (ij.1.val * c + ij.2.val) 0

/-- `lstm`'s `main_params` (`2l` rows of `4b`) as `Float64^[l, 2, 4, b]`. -/
def ofArrayMainParams (a : Array Float) (l b : Nat) : Float64^[l, 2, 4, b] :=
  Tensor.ofFn fun idx =>
    a.getD (((idx.1.val * 2 + idx.2.1.val) * 4 + idx.2.2.1.val) * b + idx.2.2.2.val) 0

/-- `lstm`'s `state` (`2l` rows of `b`) as `Float64^[l, 2, b]`. -/
def ofArrayState (a : Array Float) (l b : Nat) : Float64^[l, 2, b] :=
  Tensor.ofFn fun idx => a.getD ((idx.1.val * 2 + idx.2.1.val) * b + idx.2.2.val) 0

end NumLeanADGradBenchTests

namespace NumLeanADGradBenchTests

open Lean NumLean

/-! Index maps and nested arrays, for `ba` and `ht`. -/

def getInts (j : Json) : Except String (Array Int) := do (← j.getArr?).mapM Json.getInt?

/-- A nested array `[[[…]]]` flattened row-major, with its three sizes. -/
def getFloatTensor3 (j : Json) : Except String (Array Float × Nat × Nat × Nat) := do
  let mats ← (← j.getArr?).mapM getFloatMatrix
  let (n2, n3) := if h : 0 < mats.size then (mats[0].2.1, mats[0].2.2) else (0, 0)
  return ((mats.map (·.1)).flatten, mats.size, n2, n3)

def ofArray3D (a : Array Float) (n1 n2 n3 : Nat) : Float64^[n1, n2, n3] :=
  Tensor.ofFn fun idx => a.getD ((idx.1.val * n2 + idx.2.1.val) * n3 + idx.2.2.val) 0

/-- A checked lookup table from `Nat` entries (`Tensor.LookupMap.mk?`). -/
def mkLookup (m n : Nat) (a : Array Nat) : IO (Tensor.LookupMap m n) := do
  match Tensor.LookupMap.mk? m n (Buffer.ofArray (a.map (·.toUInt64))) with
  | some map => pure map
  | none => throw (IO.userError s!"lookup table of {a.size} entries is not a map Fin {m} → Fin {n}")

/-- Row-major entries of a matrix tensor. -/
def toArrayMat {r c : Nat} (x : Float64^[r, c]) : Array Float :=
  (Array.ofFn fun (i : Fin r) => Array.ofFn fun (j : Fin c) => x[i, j]).flatten

end NumLeanADGradBenchTests
