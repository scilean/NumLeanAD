module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Hello

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let x ← ofExcept (j.getObjVal? "input" >>= getFloat)
  let expected ← ofExcept (getOutput j "square" >>= getFloat)
  report file #[Hello.square (R := Float64) x] #[expected]

def files : List String := ["hello-x1.0.json", "hello-x3.5.json"]

end NumLeanADGradBenchTests.Hello

#eval NumLeanADGradBenchTests.Hello.files.forM NumLeanADGradBenchTests.Hello.run
