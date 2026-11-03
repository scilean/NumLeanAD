module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Particle

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let w ← ofExcept (getInput j "w" >>= getFloat)
  let expected ← ofExcept (getOutput j "rr" >>= getFloat)
  report file #[NumLeanADGradBench.Particle.primal (R := Float64) w] #[expected]

def files : List String := ["particle-w0.json"]

end NumLeanADGradBenchTests.Particle

#eval NumLeanADGradBenchTests.Particle.files.forM NumLeanADGradBenchTests.Particle.run
