module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Saddle

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let start ← ofExcept (getInput j "start" >>= getFloats)
  let expected ← ofExcept (getOutput j "rr" >>= getFloats)
  let r := NumLeanADGradBench.Saddle.primal (ofArrayVecD start 2)
  report file (toArray r.1 ++ toArray r.2) expected

def files : List String := ["saddle-s1.json"]

end NumLeanADGradBenchTests.Saddle

#eval NumLeanADGradBenchTests.Saddle.files.forM NumLeanADGradBenchTests.Saddle.run
