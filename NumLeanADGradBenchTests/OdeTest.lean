module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Ode

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let x ← ofExcept (getInput j "x" >>= getFloats)
  let s ← ofExcept (getInput j "s" >>= Json.getNat?)
  let expected ← ofExcept (getOutput j "primal" >>= getFloats)
  report file (toArray (Ode.primal (ofArray x) s)) expected

def files : List String :=
  ["ode-n4-s1.json", "ode-n16-s1.json", "ode-n4-s10.json", "ode-n16-s10.json"]

end NumLeanADGradBenchTests.Ode

#eval NumLeanADGradBenchTests.Ode.files.forM NumLeanADGradBenchTests.Ode.run
