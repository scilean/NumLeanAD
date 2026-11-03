module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Ba

/-- The input is one camera, point, weight and feature, duplicated `n`, `m`, `p` times, with
observations `(i % n, i % m)` (`ba.hpp` `from_json`); the reference output is the repeated pair
`reproj_error.elements` and the repeated `w_err.element`. -/
def run (file : String) : IO Unit := do
  let j ← loadJson file
  let n ← ofExcept (getInput j "n" >>= Json.getNat?)
  let m ← ofExcept (getInput j "m" >>= Json.getNat?)
  let p ← ofExcept (getInput j "p" >>= Json.getNat?)
  let cam ← ofExcept (getInput j "cam" >>= getFloats)
  let x ← ofExcept (getInput j "x" >>= getFloats)
  let w ← ofExcept (getInput j "w" >>= getFloat)
  let feat ← ofExcept (getInput j "feat" >>= getFloats)
  let obj ← ofExcept (getOutput j "objective")
  let elements ← ofExcept (obj.getObjVal? "reproj_error" >>= (·.getObjVal? "elements") >>= getFloats)
  let welem ← ofExcept (obj.getObjVal? "w_err" >>= (·.getObjVal? "element") >>= getFloat)
  let cams : Float64^[n, 11] := Tensor.ofFn fun ij => cam.getD ij.2.val 0
  let X : Float64^[m, 3] := Tensor.ofFn fun ij => x.getD ij.2.val 0
  let ws : Float64^[p] := Tensor.replicate w
  let feats : Float64^[p, 2] := Tensor.ofFn fun ij => feat.getD ij.2.val 0
  let obs : NumLeanADGradBench.Ba.Obs n m p :=
    { cam := ← mkLookup p n ((Array.range p).map (· % n))
      pt := ← mkLookup p m ((Array.range p).map (· % m)) }
  let (reproj, werr) := NumLeanADGradBench.Ba.objective cams X ws feats obs
  let expected := ((Array.range p).map fun _ => elements).flatten ++ (Array.range p).map fun _ => welem
  report file (toArrayMat reproj ++ toArray werr) expected

def files : List String := ["ba-ba1.json"]

end NumLeanADGradBenchTests.Ba

#eval NumLeanADGradBenchTests.Ba.files.forM NumLeanADGradBenchTests.Ba.run
