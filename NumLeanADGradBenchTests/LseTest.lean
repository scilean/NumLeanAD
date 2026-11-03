module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Lse

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let x ← ofExcept (getInput j "x" >>= getFloats)
  let expected ← ofExcept (getOutput j "primal" >>= getFloat)
  if h : 0 < x.size then
    report file #[Lse.primal (ofArrayPos x h)] #[expected]
  else
    IO.println s!"MISMATCH  {file}: empty input"

def files : List String := ["lse-n4.json", "lse-n16.json", "lse-n128.json"]

end NumLeanADGradBenchTests.Lse

#eval NumLeanADGradBenchTests.Lse.files.forM NumLeanADGradBenchTests.Lse.run
