module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Gmm

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let d ← ofExcept (getInput j "d" >>= Json.getNat?)
  let k ← ofExcept (getInput j "k" >>= Json.getNat?)
  let n ← ofExcept (getInput j "n" >>= Json.getNat?)
  let m ← ofExcept (getInput j "m" >>= Json.getNat?)
  let gamma ← ofExcept (getInput j "gamma" >>= getFloat)
  let alpha ← ofExcept (getInput j "alpha" >>= getFloats)
  let (mu, _, _) ← ofExcept (getInput j "mu" >>= getFloatMatrix)
  let (q, _, _) ← ofExcept (getInput j "q" >>= getFloatMatrix)
  let (l, _, lw) ← ofExcept (getInput j "l" >>= getFloatMatrix)
  let (x, _, _) ← ofExcept (getInput j "x" >>= getFloatMatrix)
  let expected ← ofExcept (getOutput j "objective" >>= getFloat)
  let t := NumLeanADGradBench.Gmm.triSize d
  if alpha.size = k ∧ mu.size = k * d ∧ q.size = k * d ∧ l.size = k * t ∧ lw = t ∧ x.size = n * d
      ∧ 0 < k then
    let k1 := k - 1 + 1
    let got := NumLeanADGradBench.Gmm.objective (k := k - 1) (ofArrayVecD alpha k1)
      (ofArrayMatD mu k1 d) (ofArrayMatD q k1 d) (ofArrayMatD l k1 t) (ofArrayMatD x n d) m gamma
    report file #[got] #[expected]
  else
    IO.println s!"MISMATCH  {file}: inconsistent shapes"

def files : List String := ["gmm-d2-k5-n10.json", "gmm-d10-k5-n10.json"]

end NumLeanADGradBenchTests.Gmm

#eval NumLeanADGradBenchTests.Gmm.files.forM NumLeanADGradBenchTests.Gmm.run
