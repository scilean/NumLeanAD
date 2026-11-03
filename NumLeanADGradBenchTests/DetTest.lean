module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Det

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let a ← ofExcept (getInput j "A" >>= getFloats)
  let ell ← ofExcept (getInput j "ell" >>= Json.getNat?)
  let expected ← ofExcept (getOutput j "primal" >>= getFloat)
  if h : a.size = ell * ell then
    report file #[Det.primal ell (ofArrayMatrix a ell ell h)] #[expected]
  else
    IO.println s!"MISMATCH  {file}: A has {a.size} entries, ell = {ell}"

def files : List String := ["det-l2.json", "det-l3.json", "det-l5.json"]

end NumLeanADGradBenchTests.Det

#eval NumLeanADGradBenchTests.Det.files.forM NumLeanADGradBenchTests.Det.run
