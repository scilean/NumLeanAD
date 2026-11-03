module

public import NumLeanADGradBench.Common

@[expose] public section

/-!
# GradBench `ba`: bundle adjustment objective

`cpp/gradbench/evals/ba.hpp` (ADBench's `ba.h`). A camera is `R^[11]` = `[r₁ r₂ r₃ C₁ C₂ C₃ f u₀ v₀ k₁ k₂]`
(Rodrigues rotation, centre, focal length, principal point, radial distortion). For observation
`i` with camera `obs.cam i` and point `obs.pt i`:
`proj = radialDistort(k, π(R (X − C))) f + (u₀, v₀)`, `reprojErr_i = w_i (proj − feat_i)`, and
`wErr_i = 1 − w_i²`. The observation maps are NumLean's checked `Tensor.LookupMap` (functional
`get`). Rodrigues keeps the reference's branch `if ‖rot‖² ≠ 0`, written `0 < ‖rot‖²` (a generic `R` has
decidable `<` but no `DecidableEq`; a value branch, see the end).
-/

namespace NumLeanADGradBench.Ba

open NumLean

/-- The observations: camera and point of each. -/
structure Obs (n m p : Nat) where
  cam : Tensor.LookupMap p n
  pt : Tensor.LookupMap p m

variable {R Rs : Type} [RealModelOps R Rs]

/-- The next index modulo 3. -/
def rot3 (i : Fin 3) (k : Nat) : Fin 3 := ⟨(i.val + k) % 3, Nat.mod_lt _ (by decide)⟩

/-- `a × b` as `ofFn`: `(a × b)_i = a_{i+1} b_{i+2} − a_{i+2} b_{i+1}` (indices mod 3). -/
def cross (a b : R^[3]) : R^[3] :=
  Tensor.ofFn fun i => a[rot3 i 1] * b[rot3 i 2] - a[rot3 i 2] * b[rot3 i 1]

/-- `rodrigues_rotate_point`. -/
def rodriguesRotatePoint (rot pt : R^[3]) : R^[3] :=
  let sqtheta := sum 3 fun i => rot[i] * rot[i]
  if 0 < sqtheta then
    let theta := ROps.sqrt sqtheta
    let costheta := ROps.cos theta
    let sintheta := ROps.sin theta
    let thetaInv := 1 / theta
    let w : R^[3] := Tensor.ofFn fun i => rot[i] * thetaInv
    let wxp := cross w pt
    let tmp := (sum 3 fun i => w[i] * pt[i]) * (1 - costheta)
    Tensor.ofFn fun i => pt[i] * costheta + wxp[i] * sintheta + w[i] * tmp
  else
    let rxp := cross rot pt
    Tensor.ofFn fun i => pt[i] + rxp[i]

/-- `radial_distort`: `proj (1 + k₁ r² + k₂ r⁴)`. -/
def radialDistort (rad proj : R^[2]) : R^[2] :=
  let rsq := sum 2 fun i => proj[i] * proj[i]
  let L := 1 + rad[0] * rsq + rad[1] * rsq * rsq
  Tensor.ofFn fun i => proj[i] * L

/-- `project`: the pixel position of `X` in camera `cam`. -/
def project (cam : R^[11]) (X : R^[3]) : R^[2] :=
  let Xo : R^[3] := Tensor.ofFn fun i => X[i] - cam[(⟨3 + i.val, by omega⟩ : Fin 11)]
  let Xcam := rodriguesRotatePoint (Tensor.ofFn fun i : Fin 3 => cam[(⟨i.val, by omega⟩ : Fin 11)]) Xo
  let proj : R^[2] := Tensor.ofFn fun i => Xcam[i.castSucc] / Xcam[2]
  let distorted := radialDistort (Tensor.ofFn fun i : Fin 2 => cam[(⟨9 + i.val, by omega⟩ : Fin 11)]) proj
  Tensor.ofFn fun i => distorted[i] * cam[6] + cam[(⟨7 + i.val, by omega⟩ : Fin 11)]

/-- The reprojection errors `w_i (proj(cam_{obs.cam i}, X_{obs.pt i}) − feat_i)`, as `R^[p, 2]`. -/
def reprojErr {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2] :=
  Tensor.ofFn fun ij =>
    let i := ij.1
    let cam : R^[11] := Tensor.ofFn fun k => cams[obs.cam.get i, k]
    let x : R^[3] := Tensor.ofFn fun k => X[obs.pt.get i, k]
    let proj := project cam x
    w[i] * (proj[ij.2] - feats[ij])

/-- The weight errors `1 − w_i²`. -/
def wErr {p : Nat} (w : R^[p]) : R^[p] :=
  Tensor.ofFn fun i => 1 - w[i] * w[i]

/-- GradBench `ba/objective`: `(reproj_err, w_err)`. The differentiated inputs are `cams`, `X`,
`w`; `feats` and `obs` are data. -/
def objective {n m p : Nat} (cams : R^[n, 11]) (X : R^[m, 3]) (w : R^[p]) (feats : R^[p, 2])
    (obs : Obs n m p) : R^[p, 2] × R^[p] :=
  (reprojErr cams X w feats obs, wErr w)

-- AD rules the (sparse) jacobian needs: `Tensor.ofFn` (rows gathered through `LookupMap.get`,
-- a constant index), `getElem` with constant and pair indices, `sum`, `ROps.sqrt`, `ROps.sin`,
-- `ROps.cos`, division, `HMul.hMul`, `HAdd.hAdd`, `HSub.hSub`, `ite` on the value condition
-- `0 < sqtheta` (the reference's branch; the derivative rule for `ite` with the same condition),
-- `Prod.mk`. Note `project` is evaluated once per output component (`ofFn` over `R^[p, 2]`), i.e.
-- twice per observation; the engine's `ofFn` rule decides whether that is shared.

end NumLeanADGradBench.Ba
