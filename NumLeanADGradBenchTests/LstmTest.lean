module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Lstm

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let (mp, rows, cols) ← ofExcept (getInput j "main_params" >>= getFloatMatrix)
  let (ep, erows, ecols) ← ofExcept (getInput j "extra_params" >>= getFloatMatrix)
  let (st, srows, scols) ← ofExcept (getInput j "state" >>= getFloatMatrix)
  let (sq, c, qcols) ← ofExcept (getInput j "sequence" >>= getFloatMatrix)
  let expected ← ofExcept (getOutput j "objective" >>= getFloat)
  let l := rows / 2
  let b := cols / 4
  if rows = 2 * l ∧ cols = 4 * b ∧ erows = 3 ∧ ecols = b ∧ srows = 2 * l ∧ scols = b ∧ qcols = b
      ∧ 0 < c then
    let got := NumLeanADGradBench.Lstm.objective (c := c - 1) (ofArrayMainParams mp l b)
      (ofArrayMatD ep 3 b) (ofArrayState st l b) (ofArrayMatD sq (c - 1 + 1) b)
    report file #[got] #[expected]
  else
    IO.println s!"MISMATCH  {file}: inconsistent shapes"

def files : List String := ["lstm-l2-c4.json", "lstm-l2-c16.json", "lstm-l4-c16.json"]

end NumLeanADGradBenchTests.Lstm

#eval NumLeanADGradBenchTests.Lstm.files.forM NumLeanADGradBenchTests.Lstm.run
