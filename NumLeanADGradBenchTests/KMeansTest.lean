module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.KMeans

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let (p, n, d) ← ofExcept (getInput j "points" >>= getFloatMatrix)
  let (c, k, d') ← ofExcept (getInput j "centroids" >>= getFloatMatrix)
  let expected ← ofExcept (getOutput j "cost" >>= getFloat)
  if hp : p.size = n * d then
    if hc : c.size = (k - 1 + 1) * d then
      if _hd : d' = d then
        report file #[KMeans.cost (ofArrayMatrix p n d hp) (ofArrayMatrix c (k - 1 + 1) d hc)]
          #[expected]
      else IO.println s!"MISMATCH  {file}: widths {d} and {d'}"
    else IO.println s!"MISMATCH  {file}: centroids shape"
  else IO.println s!"MISMATCH  {file}: points shape"

def files : List String := ["kmeans-k2-n8-d2.json", "kmeans-k3-n16-d4.json"]

end NumLeanADGradBenchTests.KMeans

#eval NumLeanADGradBenchTests.KMeans.files.forM NumLeanADGradBenchTests.KMeans.run
