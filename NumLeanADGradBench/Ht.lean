module

public import NumLeanADGradBench.Common
public import NumLeanADGradBench.Ba

@[expose] public section

/-!
# GradBench `ht`: hand tracking residuals

`cpp/gradbench/evals/ht.hpp` (ADBench's `hand_light_matrix.h`). The 26 parameters `theta` are
`[global rotation (3), global translation (3), 4 per finger × 5]`; `toPoseParams` lays them out as
`R^[3, 25]` (columns: rotation, scale `1`, translation, then one per bone, as `to_pose_params`).
Per bone `b`: `relative_b = baseRelative_b · hom(euler(pose col b+3))`, `absolute_b = absolute_{parent b}
· relative_b` (a fold over the bones, parents first; the root has parent `22`), `transform_b =
absolute_b · inverseBaseAbsolute_b`; vertex `v`: `pos_v = Σ_b weight_{v,b} (transform_b p_v)_{0..2}`,
mirrored if the model says so, then `Rg · pos_v + translation` with `Rg = angleAxis(theta_{0..2})`
scaled by the ones column. Residuals: simple `points_i − pos_{corr i}`; complicated with the
barycentric `us_i` on triangle `corr i`. The hand model has 22 bones (`t26` ⇒ 25 pose columns), so
the bone count is fixed; vertex, triangle and point counts are generic. Index maps are
`Tensor.LookupMap`. Matrix layouts are row-major as in the JSON (`ht.hpp` transposes them back).
-/

namespace NumLeanADGradBench.Ht

open NumLean
open NumLeanAD (finOfMem)

/-- Bones of the ADBench hand. -/
abbrev nBones : Nat := 22

/-- The hand model with its skeleton, skinning weights and mesh. -/
structure Model (R Rs : Type) [RealModelOps R Rs] (nv nt : Nat) where
  /-- Parent of each bone; `nBones` means none (the reference's `-1`). Parents precede children. -/
  parents : Tensor.LookupMap nBones (nBones + 1)
  baseRelatives : R^[nBones, 4, 4]
  inverseBaseAbsolutes : R^[nBones, 4, 4]
  /-- Homogeneous base positions, one row per vertex. -/
  basePositions : R^[nv, 4]
  /-- Skinning weights, one row per vertex. -/
  weights : R^[nv, nBones]
  /-- The three vertices of each triangle. -/
  tri0 : Tensor.LookupMap nt nv
  tri1 : Tensor.LookupMap nt nv
  tri2 : Tensor.LookupMap nt nv
  isMirrored : Bool

variable {R Rs : Type} [RealModelOps R Rs]

/-- The `3 × 3` identity. -/
def identity3 : R^[3, 3] := Tensor.ofFn fun ij => if ij.1 = ij.2 then 1 else 0

/-- Entry `(i, j)` of the cross-product matrix `[n]ₓ`. -/
def crossEntry (n : R^[3]) (i j : Fin 3) : R :=
  if i = j then 0 else if Ba.rot3 i 1 = j then -n[Ba.rot3 i 2] else n[Ba.rot3 i 1]

/-- `angle_axis_to_rotation_matrix`: `R = nnᵀ(1 − c) + c I + s [n]ₓ`, identity below `‖aa‖ < 10⁻⁴`
(the reference's value branch). -/
def angleAxisToRotationMatrix (aa : R^[3]) : R^[3, 3] :=
  let norm := ROps.sqrt (sum 3 fun i => aa[i] * aa[i])
  if norm < 0.0001 then identity3
  else
    let n : R^[3] := Tensor.ofFn fun i => aa[i] / norm
    let s := ROps.sin norm
    let c := ROps.cos norm
    Tensor.ofFn fun ij =>
      n[ij.1] * n[ij.2] * (1 - c) + (if ij.1 = ij.2 then c else 0) + s * crossEntry n ij.1 ij.2

/-- Rotation by `t` about coordinate axis `axis`. -/
def rotAxis (axis : Fin 3) (t : R) : R^[3, 3] :=
  let c := ROps.cos t
  let s := ROps.sin t
  Tensor.ofFn fun ij =>
    if ij.1 = axis ∨ ij.2 = axis then (if ij.1 = ij.2 then 1 else 0)
    else if ij.1 = ij.2 then c
    else if Ba.rot3 axis 1 = ij.1 then -s else s

/-- `euler_angles_to_rotation_matrix`: `Rz(xzy₁) · Ry(xzy₂) · Rx(xzy₀)`. -/
def eulerAnglesToRotationMatrix (xzy : R^[3]) : R^[3, 3] :=
  Tensor.matMul (Tensor.matMul (rotAxis 2 xzy[1]) (rotAxis 1 xzy[2])) (rotAxis 0 xzy[0])

/-- `to_pose_params`: `R^[3, 25]`; column 0 rotation, 1 scale (`1`), 2 translation, 3–4 zero
(wrist), then for finger `f` the columns `5 + 4f + k`: `k = 0` rows `(θ₆₊₄f, θ₇₊₄f, 0)`, `k = 1`
`(θ₈₊₄f, 0, 0)`, `k = 2` `(θ₉₊₄f, 0, 0)`, `k = 3` zero. -/
def toPoseParams (theta : R^[26]) : R^[3, 25] :=
  Tensor.ofFn fun rc =>
    have hc : rc.2.val < 25 := rc.2.isLt
    have hr : rc.1.val < 3 := rc.1.isLt
    let c := rc.2.val
    let r := rc.1.val
    if c = 0 then theta[(⟨r, by omega⟩ : Fin 26)]
    else if c = 1 then 1
    else if c = 2 then theta[(⟨3 + r, by omega⟩ : Fin 26)]
    else if c < 5 then 0
    else if (c - 5) % 4 = 0 then
      (if r = 0 then theta[(⟨6 + 4 * ((c - 5) / 4), by omega⟩ : Fin 26)]
       else if r = 1 then theta[(⟨7 + 4 * ((c - 5) / 4), by omega⟩ : Fin 26)] else 0)
    else if (c - 5) % 4 = 1 then
      (if r = 0 then theta[(⟨8 + 4 * ((c - 5) / 4), by omega⟩ : Fin 26)] else 0)
    else if (c - 5) % 4 = 2 then
      (if r = 0 then theta[(⟨9 + 4 * ((c - 5) / 4), by omega⟩ : Fin 26)] else 0)
    else 0

/-- The rotation in homogeneous coordinates. -/
def homogeneous (Rm : R^[3, 3]) : R^[4, 4] :=
  Tensor.ofFn fun ij =>
    if h : ij.1.val < 3 ∧ ij.2.val < 3 then Rm[(⟨ij.1.val, h.1⟩ : Fin 3), (⟨ij.2.val, h.2⟩ : Fin 3)]
    else if ij.1 = ij.2 then 1 else 0

/-- `get_posed_relatives`: `baseRelative_b · hom(euler(pose col b+3))`. -/
def posedRelatives {nv nt : Nat} (model : Model R Rs nv nt) (pose : R^[3, 25]) :
    R^[nBones, 4, 4] :=
  Tensor.ofFn fun bij =>
    let b := bij.1
    have hb : b.val < 22 := b.isLt
    let tr := homogeneous (eulerAnglesToRotationMatrix
      (Tensor.ofFn fun r => pose[r, (⟨b.val + 3, by omega⟩ : Fin 25)]))
    sum 4 fun k => model.baseRelatives[b, bij.2.1, k] * tr[k, bij.2.2]

/-- `relatives_to_absolutes`: a fold over the bones, parents first. -/
def relativesToAbsolutes (parents : Tensor.LookupMap nBones (nBones + 1))
    (rel : R^[nBones, 4, 4]) : R^[nBones, 4, 4] := Id.run do
  let mut acc : R^[nBones, 4, 4] := Tensor.replicate 0
  for_all_fast hb : b in 0...nBones do
    let b := finOfMem b hb
    let par := parents.get b
    let relB : R^[4, 4] := Tensor.ofFn fun ij => rel[b, ij.1, ij.2]
    let absB : R^[4, 4] :=
      if h : par.val < nBones then
        Tensor.matMul (Tensor.ofFn fun ij => acc[(⟨par.val, h⟩ : Fin nBones), ij.1, ij.2]) relB
      else relB
    acc := Tensor.ofFn fun bij => if bij.1 = b then absB[bij.2] else acc[bij]
  return acc

/-- `absolute_b · inverseBaseAbsolute_b`. -/
def transforms {nv nt : Nat} (model : Model R Rs nv nt) (abs : R^[nBones, 4, 4]) :
    R^[nBones, 4, 4] :=
  Tensor.ofFn fun bij =>
    sum 4 fun k => abs[bij.1, bij.2.1, k] * model.inverseBaseAbsolutes[bij.1, k, bij.2.2]

/-- `get_skinned_vertex_positions` with the global transform: `R^[nv, 3]`. -/
def skinnedVertexPositions {nv nt : Nat} (model : Model R Rs nv nt) (pose : R^[3, 25]) :
    R^[nv, 3] :=
  let rel := posedRelatives model pose
  let abs := relativesToAbsolutes model.parents rel
  let T := transforms model abs
  let positions : R^[nv, 3] := Tensor.ofFn fun vj =>
    sum nBones fun b =>
      model.weights[vj.1, b] * sum 4 fun k => T[b, vj.2.castSucc, k] * model.basePositions[vj.1, k]
  let mirrored : R^[nv, 3] := Tensor.ofFn fun vj =>
    if model.isMirrored ∧ vj.2.val = 0 then -positions[vj] else positions[vj]
  let Rg := angleAxisToRotationMatrix (Tensor.ofFn fun r => pose[r, (0 : Fin 25)])
  -- `(Rg · diag(scale))ᵀ`, so that all vertices rotate in one `Tensor.matMul`
  let RgT : R^[3, 3] := Tensor.ofFn fun ij => Rg[ij.2, ij.1] * pose[ij.1, (1 : Fin 25)]
  let rotated := Tensor.matMul mirrored RgT
  Tensor.ofFn fun vj => rotated[vj] + pose[vj.2, (2 : Fin 25)]

/-- GradBench `ht/objective`, simple variant (`us` empty): `points_i − pos_{corr i}`. The
differentiated input is `theta`. -/
def objectiveSimple {nv nt np : Nat} (theta : R^[26]) (model : Model R Rs nv nt)
    (corr : Tensor.LookupMap np nv) (points : R^[np, 3]) : R^[np, 3] :=
  let pos := skinnedVertexPositions model (toPoseParams theta)
  Tensor.ofFn fun ij => points[ij] - pos[corr.get ij.1, ij.2]

/-- GradBench `ht/objective`, complicated variant: the point on triangle `corr i` with barycentric
coordinates `us_i`. The differentiated inputs are `theta` and `us`. -/
def objectiveComplicated {nv nt np : Nat} (theta : R^[26]) (us : R^[np, 2])
    (model : Model R Rs nv nt) (corr : Tensor.LookupMap np nt) (points : R^[np, 3]) : R^[np, 3] :=
  let pos := skinnedVertexPositions model (toPoseParams theta)
  Tensor.ofFn fun ij =>
    let t := corr.get ij.1
    let u0 := us[ij.1, (0 : Fin 2)]
    let u1 := us[ij.1, (1 : Fin 2)]
    points[ij] - (u0 * pos[model.tri0.get t, ij.2] + u1 * pos[model.tri1.get t, ij.2] +
      (1 - u0 - u1) * pos[model.tri2.get t, ij.2])

-- AD rules the jacobian (w.r.t. `theta`, and `us` in the complicated variant) needs:
-- `Tensor.ofFn` (with `ite`/`dite` on indices and `LookupMap.get` constant indices), `getElem`
-- with pair and triple indices, `sum`, `Tensor.matMul` (`3 × 3`, `4 × 4`, and `nv × 3` by `3 × 3`),
-- a `for_all_fast` loop with tensor state `R^[22, 4, 4]` (the skeleton fold), `ROps.sqrt`,
-- `ROps.sin`, `ROps.cos`, division, `HMul.hMul`, `HAdd.hAdd`, `HSub.hSub`,
-- `Neg.neg`, `Tensor.replicate` (constant), `ite` on the value condition `norm < 0.0001` (the
-- reference's branch), and the model's tensors as constants.

end NumLeanADGradBench.Ht
