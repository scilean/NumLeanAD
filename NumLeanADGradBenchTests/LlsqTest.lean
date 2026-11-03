module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Llsq

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let x ← ofExcept (getInput j "x" >>= getFloats)
  let n ← ofExcept (getInput j "n" >>= Json.getNat?)
  let expected ← ofExcept (getOutput j "primal" >>= getFloat)
  report file #[Llsq.primal (ofArray x) n] #[expected]

def files : List String :=
  ["llsq-n16-m4.json", "llsq-n16-m8.json", "llsq-n16-m16.json", "llsq-n16-m32.json",
   "llsq-n16-m64.json", "llsq-n16-m128.json", "llsq-n64-m4.json", "llsq-n64-m8.json",
   "llsq-n64-m16.json", "llsq-n64-m32.json", "llsq-n64-m64.json", "llsq-n64-m128.json"]

end NumLeanADGradBenchTests.Llsq

#eval NumLeanADGradBenchTests.Llsq.files.forM NumLeanADGradBenchTests.Llsq.run
