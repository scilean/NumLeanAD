module

meta import NumLeanADGradBenchTests.Common

open Lean NumLean NumLeanADGradBench

meta section

namespace NumLeanADGradBenchTests.Ht

def run (file : String) : IO Unit := do
  let j ← loadJson file
  let theta ← ofExcept (getInput j "theta" >>= getFloats)
  let data ← ofExcept (getInput j "data")
  let model ← ofExcept (data.getObjVal? "model")
  let parents ← ofExcept (model.getObjVal? "parents" >>= getInts)
  let (rel, nb, _, _) ← ofExcept (model.getObjVal? "base_relatives" >>= getFloatTensor3)
  let (inv, _, _, _) ← ofExcept (model.getObjVal? "inverse_base_absolutes" >>= getFloatTensor3)
  let (bp, nv, bpw) ← ofExcept (model.getObjVal? "base_positions" >>= getFloatMatrix)
  let (wts, _, ww) ← ofExcept (model.getObjVal? "weights" >>= getFloatMatrix)
  let tris ← ofExcept (model.getObjVal? "triangles" >>= Json.getArr?)
  let tris ← ofExcept (tris.mapM getInts)
  let mirrored ← ofExcept (model.getObjVal? "is_mirrored" >>= Json.getBool?)
  let corr ← ofExcept (data.getObjVal? "correspondences" >>= getInts)
  let (pts, np, _) ← ofExcept (data.getObjVal? "points" >>= getFloatMatrix)
  let (us, nus, _) ← ofExcept (getInput j "us" >>= getFloatMatrix)
  let expected ← ofExcept (getOutput j "objective" >>= getFloats)
  unless theta.size = 26 ∧ nb = 22 ∧ parents.size = 22 ∧ bpw = 4 ∧ ww = 22 ∧ corr.size = np do
    IO.println s!"MISMATCH  {file}: inconsistent shapes"; return
  let nt := tris.size
  let parentsMap ← mkLookup 22 23 (parents.map fun x => if x < 0 then 22 else x.toNat)
  let tri := fun (k : Nat) => mkLookup nt nv (tris.map fun t => (t.getD k 0).toNat)
  let hmodel : NumLeanADGradBench.Ht.Model Float64 _ nv nt :=
    { parents := parentsMap
      baseRelatives := ofArray3D rel 22 4 4
      inverseBaseAbsolutes := ofArray3D inv 22 4 4
      basePositions := ofArrayMatD bp nv 4
      weights := ofArrayMatD wts nv 22
      tri0 := ← tri 0, tri1 := ← tri 1, tri2 := ← tri 2
      isMirrored := mirrored }
  let points := ofArrayMatD pts np 3
  let thetaT : Float64^[26] := Tensor.ofFn fun i => theta.getD i.val 0
  let corrNat := corr.map Int.toNat
  if nus = 0 then
    let corrMap ← mkLookup np nv corrNat
    report file (toArrayMat (NumLeanADGradBench.Ht.objectiveSimple thetaT hmodel corrMap points)) expected
  else
    let corrMap ← mkLookup np nt corrNat
    let usT := ofArrayMatD us np 2
    report file (toArrayMat (NumLeanADGradBench.Ht.objectiveComplicated thetaT usT hmodel corrMap points))
      expected

def files : List String := ["ht-simple-small-hand1.json", "ht-complicated-small-hand1.json"]

end NumLeanADGradBenchTests.Ht

#eval NumLeanADGradBenchTests.Ht.files.forM NumLeanADGradBenchTests.Ht.run
