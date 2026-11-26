/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADGradBench.Common
public import NumLeanADGradBench.Ba
public import NumLeanADGradBench.Kernel

@[expose] public section

/-!
# GradBench `ht`: hand tracking residuals and their Jacobian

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

## The Jacobian and its hypotheses

Every stage is an `autodiff` primitive with its forward rule (`rules := fwd`): the Jacobian has
26 (+ 2) columns and `3 np` rows, so it is the 26 directional derivatives `fwdDeriv` at the unit
directions of `theta` (`jacobianSimple`, `jacobianComplicated`), plus, in the complicated variant,
the two columns of each point's own barycentric coordinates (`baryResidual.fwdDeriv`). The skeleton
fold is a `for_all_fast` loop over `boneStep` (one bone: relative, absolute, written into its row),
the skinning one product of the sparse matrix of the weights times the base positions with the
stacked bone transforms followed by the global map (`Model.skin`, `mappedTransforms`).
`angleAxisToRotationMatrix` branches on the value `‖aa‖ < 10⁻⁴` and divides by `‖aa‖` in the other
branch: its rules take the hypotheses `hnorm : ∀ aa : R^[3], ¬ ROps.sqrt (aa.dot aa) < 0.0001`
(selects the branch, so the program is the rotation) and `hpos : ∀ aa : R^[3], 0 < aa.dot aa`
(discharges `‖aa‖² ≠ 0` and `‖aa‖ ≠ 0` through `Rules/Domain.lean`; implied by `hnorm` but not
provable from it at the operations tier, where the literal `0.0001` has no `toReal` lemma). Both
are false as universal statements: the quantifier is the packaging the global relation forces
(`docs/design/tensor-rules.md`, "Open"). The proofs use them only at the arguments where each condition
arises, never to derive a contradiction (`Tests/NumLeanADGradBenchTests/HypothesesUseTest.lean` checks the
proof terms); the tool asserts both on the global rotation `theta_{0..2}`
of its input before serving the Jacobian (`domainCheck`, thrown in `prepare`; both reference
inputs have `‖theta_{0..2}‖ > 2`).
-/

namespace NumLeanADGradBench.Ht

open NumLean NumLeanAD
open NumLeanAD (finOfMem)

/-- Bones of the ADBench hand. The primals write the literal `22` in their types: the engine's
pattern matcher unfolds the abbreviation in the terms it matches but not in the types of the loop
state, and the `forAllInAcc` rule then fails to match (`the body does not match`). -/
abbrev nBones : Nat := 22

/-- The skinning weights times the base positions as one sparse matrix, row `v`, column `(b, k)`:
`weight_{v,b} · p_{v,k}`, stored where it is not `0`. A vertex has few bones (1.7 of 22 on average
in GradBench's hands), so the matrix has about `7 nv` entries of its `88 nv`. -/
def skinMatrixOf {R Rs : Type} [RealModelOps R Rs] {nv : Nat} (weights : R^[nv, 22])
    (basePositions : R^[nv, 4]) : CsrMatrix R (Fin nv) (Fin 22 × Fin 4) :=
  SparseMatrix.ofDense (Tensor.ofFn fun vbk : Fin nv × (Fin 22 × Fin 4) =>
    weights[vbk.1, vbk.2.1] * basePositions[vbk.1, vbk.2.2])

/-- The hand model with its skeleton, skinning weights and mesh. -/
structure Model (R Rs : Type) [RealModelOps R Rs] (nv nt : Nat) where
  /-- Parent of each bone; `nBones` means none (the reference's `-1`). Parents precede children. -/
  parents : Tensor.LookupMap 22 23
  baseRelatives : R^[22, 4, 4]
  inverseBaseAbsolutes : R^[22, 4, 4]
  /-- Homogeneous base positions, one row per vertex. -/
  basePositions : R^[nv, 4]
  /-- Skinning weights, one row per vertex. -/
  weights : R^[nv, 22]
  /-- The weights times the base positions as a sparse matrix (`skinMatrixOf`), built when the
  model is loaded, as the lookup maps are: data of the model, not differentiated. -/
  skin : CsrMatrix R (Fin nv) (Fin 22 × Fin 4)
  skin_eq : skin = skinMatrixOf weights basePositions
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
(the reference's value branch, on the source expression so that `hnorm` selects it). The divisor
`1 / ‖aa‖` is written on the source expression, not on the `let` `norm` (E18). -/
@[autodiff aa
  (conv := simp -zeta only [angleAxisToRotationMatrix, crossEntry, hnorm, ite_false]
           simp -zeta only [fwdFDeriv_simproc, vecFwdFDeriv_simproc, ops_simp])
  (disch := intros
            first
            | exact Scalar.ne_zero_of_pos (hpos _)
            | exact Scalar.sqrt_ne_zero_of_pos (hpos _))
  (assuming := (hnorm : ∀ aa : R^[3], ¬ ROps.sqrt (aa.dot aa) < 0.0001)
               (hpos : ∀ aa : R^[3], 0 < aa.dot aa))
  (rules := fwd vfwd)]
def angleAxisToRotationMatrix (aa : R^[3]) : R^[3, 3] :=
  if ROps.sqrt (aa.dot aa) < 0.0001 then identity3
  else
    let norm := ROps.sqrt (aa.dot aa)
    let normInv := 1 / ROps.sqrt (aa.dot aa)
    let n : R^[3] := normInv • aa
    let s := ROps.sin norm
    let c := ROps.cos norm
    Tensor.ofFn fun ij =>
      n[ij.1] * n[ij.2] * (1 - c) + (if ij.1 = ij.2 then c else 0) + s * crossEntry n ij.1 ij.2

-- The rule takes the two hypotheses; the program `angleAxisToRotationMatrix.fwdDeriv` does not.
/--
info: @angleAxisToRotationMatrix.arg_aa.HasFwdFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] [inst_1 : ToReal R]
  [inst_2 : LawfulROps R] [inst_3 : LawfulTensorRingOps Rs R] [LawfulTensorKernelOps Rs R],
  (∀ (aa : R^[3]), ¬ROps.sqrt (aa.dot aa) < 1e-4) →
    (∀ (aa : R^[3]), 0 < aa.dot aa) →
      ∀ {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] (f : V → R^[3])
        {f' : V → V → R^[3] × R^[3]},
        HasFwdFDeriv R f f' →
          HasFwdFDeriv R (fun v => angleAxisToRotationMatrix (f v)) fun v dv =>
            let x := f' v dv;
            let a := x.1;
            let da := x.2;
            angleAxisToRotationMatrix.fwdDeriv a da
-/
#guard_msgs in
#check @angleAxisToRotationMatrix.arg_aa.HasFwdFDeriv_rule

/-- Rotation by `t` about coordinate axis `axis`. -/
@[autodiff t (rules := fwd vfwd)]
def rotAxis (axis : Fin 3) (t : R) : R^[3, 3] :=
  let c := ROps.cos t
  let s := ROps.sin t
  Tensor.ofFn fun ij =>
    if ij.1 = axis ∨ ij.2 = axis then (if ij.1 = ij.2 then 1 else 0)
    else if ij.1 = ij.2 then c
    else if Ba.rot3 axis 1 = ij.1 then -s else s

/-- `euler_angles_to_rotation_matrix`: `Rz(xzy₁) · Ry(xzy₂) · Rx(xzy₀)`. -/
@[autodiff xzy (rules := fwd vfwd)]
def eulerAnglesToRotationMatrix (xzy : R^[3]) : R^[3, 3] :=
  (rotAxis 2 xzy[(1 : Fin 3)] *ᵥ rotAxis 1 xzy[(2 : Fin 3)]) *ᵥ rotAxis 0 xzy[(0 : Fin 3)]

/-- `to_pose_params`: `R^[3, 25]`; column 0 rotation, 1 scale (`1`), 2 translation, 3–4 zero
(wrist), then for finger `f` the columns `5 + 4f + k`: `k = 0` rows `(θ₆₊₄f, θ₇₊₄f, 0)`, `k = 1`
`(θ₈₊₄f, 0, 0)`, `k = 2` `(θ₉₊₄f, 0, 0)`, `k = 3` zero. The branches are on the index. -/
@[autodiff theta (rules := fwd vfwd)]
def toPoseParams (theta : R^[26]) : R^[3, 25] :=
  Tensor.ofFn fun rc =>
    if rc.2.val = 0 then theta[(⟨rc.1.val, by omega⟩ : Fin 26)]
    else if rc.2.val = 1 then 1
    else if rc.2.val = 2 then theta[(⟨3 + rc.1.val, by omega⟩ : Fin 26)]
    else if rc.2.val < 5 then 0
    else if (rc.2.val - 5) % 4 = 0 then
      (if rc.1.val = 0 then theta[(⟨6 + 4 * ((rc.2.val - 5) / 4), by omega⟩ : Fin 26)]
       else if rc.1.val = 1 then theta[(⟨7 + 4 * ((rc.2.val - 5) / 4), by omega⟩ : Fin 26)] else 0)
    else if (rc.2.val - 5) % 4 = 1 then
      (if rc.1.val = 0 then theta[(⟨8 + 4 * ((rc.2.val - 5) / 4), by omega⟩ : Fin 26)] else 0)
    else if (rc.2.val - 5) % 4 = 2 then
      (if rc.1.val = 0 then theta[(⟨9 + 4 * ((rc.2.val - 5) / 4), by omega⟩ : Fin 26)] else 0)
    else 0

/-- The rotation in homogeneous coordinates. -/
@[autodiff Rm (rules := fwd vfwd)]
def homogeneous (Rm : R^[3, 3]) : R^[4, 4] :=
  Tensor.ofFn fun ij =>
    if h : ij.1.val < 3 ∧ ij.2.val < 3 then Rm[(⟨ij.1.val, h.1⟩ : Fin 3), (⟨ij.2.val, h.2⟩ : Fin 3)]
    else if ij.1 = ij.2 then 1 else 0

/-- One bone of the skeleton pass (`get_posed_relatives` and `relatives_to_absolutes` for bone
`b`): `relative_b = baseRelative_b · hom(euler(pose col b+3))`, `absolute_b = absolute_{parent b} ·
relative_b` (the root's parent is `nBones`: `relative_b` itself), written into row `b` of the
absolutes `acc`. Parents precede children, so one pass over the bones fills `acc`. -/
@[autodiff pose acc (rules := fwd vfwd)]
def boneStep {nv nt : Nat} (model : Model R Rs nv nt) (pose : R^[3, 25]) (acc : R^[22, 4, 4])
    (b : Fin 22) : R^[22, 4, 4] :=
  let tr := homogeneous (eulerAnglesToRotationMatrix
    (Tensor.ofFn fun r => pose[r, (⟨b.val + 3, by omega⟩ : Fin 25)]))
  let relB := (Tensor.ofFn fun ij : Fin 4 × Fin 4 => model.baseRelatives[b, ij.1, ij.2]) *ᵥ tr
  let absB : R^[4, 4] :=
    if h : (model.parents.get b).val < 22 then
      (Tensor.ofFn fun ij : Fin 4 × Fin 4 =>
        acc[(⟨(model.parents.get b).val, h⟩ : Fin 22), ij.1, ij.2]) *ᵥ relB
    else relB
  Tensor.ofFn fun bij => if bij.1 = b then absB[bij.2] else acc[bij]

/-- The absolute transform of every bone: the skeleton pass over the bones in order. -/
@[autodiff pose
  (rules := fwd vfwd)]
def absolutes {nv nt : Nat} (model : Model R Rs nv nt) (pose : R^[3, 25]) :
    R^[22, 4, 4] := Id.run do
  let mut acc : R^[22, 4, 4] := Tensor.replicate 0
  for_all_fast hb : b in 0...(22 : Nat) do
    acc := boneStep model pose acc (finOfMem b hb)
  return acc

/-- The bone transforms `transform_b = absolute_b · inverseBaseAbsolute_b`, transposed and stacked
along the bones: entry `((b, k), j) = transform_b[j, k]` for the output coordinates `j < 3`. -/
@[autodiff abs (rules := fwd vfwd)]
def boneTransforms {nv nt : Nat} (model : Model R Rs nv nt) (abs : R^[22, 4, 4]) :
    R^[Fin 22 × Fin 4, Fin 3] :=
  -- the product of the two `4 × 4` matrices written out (a `sum` inside this `ofFn` is not taken by
  -- forward mode: an unknown free variable)
  Tensor.ofFn fun bkj : (Fin 22 × Fin 4) × Fin 3 =>
    let b := bkj.1.1
    let k := bkj.1.2
    let j := bkj.2.castSucc
    abs[b, j, (0 : Fin 4)] * model.inverseBaseAbsolutes[b, (0 : Fin 4), k] +
      abs[b, j, (1 : Fin 4)] * model.inverseBaseAbsolutes[b, (1 : Fin 4), k] +
      abs[b, j, (2 : Fin 4)] * model.inverseBaseAbsolutes[b, (2 : Fin 4), k] +
      abs[b, j, (3 : Fin 4)] * model.inverseBaseAbsolutes[b, (3 : Fin 4), k]

/-- The bone transforms followed by the global linear map `M` (mirroring, rotation, scale):
`(B M)[(b, k), j] = Σ_c transform_b[c, k] M[c, j]`, an `88 × 3` matrix, the three terms written out
(E19). -/
@[autodiff abs M (rules := fwd vfwd)]
def mappedTransforms {nv nt : Nat} (model : Model R Rs nv nt) (abs : R^[22, 4, 4]) (M : R^[3, 3]) :
    R^[Fin 22 × Fin 4, Fin 3] :=
  let B := boneTransforms model abs
  Tensor.ofFn fun bkj : (Fin 22 × Fin 4) × Fin 3 =>
    B[bkj.1, (0 : Fin 3)] * M[(0 : Fin 3), bkj.2] + B[bkj.1, (1 : Fin 3)] * M[(1 : Fin 3), bkj.2] +
      B[bkj.1, (2 : Fin 3)] * M[(2 : Fin 3), bkj.2]

/-- `diag(−1, 1, 1)` if the model is mirrored, else the identity. -/
def mirrorMatrix {nv nt : Nat} (model : Model R Rs nv nt) : R^[3, 3] :=
  Tensor.ofFn fun ij =>
    if ij.1 = ij.2 then (if model.isMirrored ∧ ij.1.val = 0 then -1 else 1) else 0

/-- The column of ones, `R^[nv, 1]`. -/
def onesCol (nv : Nat) : R^[nv, 1] := Tensor.replicate 1

/-- `get_skinned_vertex_positions` with the global transform: `R^[nv, 3]`. The skinned position
`Σ_b weight_{v,b} (transform_b p_v)_{0..2}`, mirrored, rotated by `Rg · diag(scale)` and translated,
as `pos = S (B M) + 1 tᵀ`: `S = model.skin` (the weights times the base positions, sparse), `B` the
stacked bone transforms, `M = mirror · (Rg · diag(scale))ᵀ` (`3 × 3`), `t` the translation. The
per-vertex work is one sparse product and one rank-one product, so vectorized forward mode carries
the 26 tangents through `88 × 3` and `3 × 3` matrices, not through `nv × 3` entrywise maps. -/
@[autodiff pose
  (assuming := (hnorm : ∀ aa : R^[3], ¬ ROps.sqrt (aa.dot aa) < 0.0001)
               (hpos : ∀ aa : R^[3], 0 < aa.dot aa))
  (rules := fwd vfwd)]
def skinnedVertexPositions {nv nt : Nat} (model : Model R Rs nv nt) (pose : R^[3, 25]) :
    R^[nv, 3] :=
  let Rg := angleAxisToRotationMatrix (Tensor.ofFn fun r => pose[r, (0 : Fin 25)])
  let RgT : R^[3, 3] := Tensor.ofFn fun ij => Rg[ij.2, ij.1] * pose[ij.1, (1 : Fin 25)]
  let BM := mappedTransforms model (absolutes model pose) (mirrorMatrix model *ᵥ RgT)
  let tRow : R^[1, 3] := Tensor.ofFn fun ij => pose[ij.2, (2 : Fin 25)]
  model.skin *ᵥ BM + (onesCol (R := R) nv) *ᵥ tRow

/-- GradBench `ht/objective`, simple variant (`us` empty): `points_i − pos_{corr i}`. The
differentiated input is `theta`. -/
@[autodiff theta
  (assuming := (hnorm : ∀ aa : R^[3], ¬ ROps.sqrt (aa.dot aa) < 0.0001)
               (hpos : ∀ aa : R^[3], 0 < aa.dot aa))
  (rules := fwd vfwd)]
def objectiveSimple {nv nt np : Nat} (theta : R^[26]) (model : Model R Rs nv nt)
    (corr : Tensor.LookupMap np nv) (points : R^[np, 3]) : R^[np, 3] :=
  let pos := skinnedVertexPositions model (toPoseParams theta)
  Tensor.ofFn fun ij => points[ij] - pos[corr.get ij.1, ij.2]

/-- The residual of one point of the complicated variant: `point − (u₀ P₀ + u₁ P₁ + (1 − u₀ − u₁) P₂)`
for the triangle's vertex positions `P` (one per row). Its derivative in `u` gives the two
barycentric columns of the Jacobian, in `P` the path from `theta`. -/
@[autodiff u P (rules := fwd vfwd)]
def baryResidual (u : R^[2]) (P : R^[3, 3]) (point : R^[3]) : R^[3] :=
  Tensor.ofFn fun j =>
    point[j] - (u[(0 : Fin 2)] * P[(0 : Fin 3), j] + u[(1 : Fin 2)] * P[(1 : Fin 3), j] +
      (1 - u[(0 : Fin 2)] - u[(1 : Fin 2)]) * P[(2 : Fin 3), j])

/-- The three vertex rows of triangle `t`. -/
@[autodiff pos (rules := fwd vfwd)]
def triangleRows {nv nt : Nat} (model : Model R Rs nv nt) (pos : R^[nv, 3]) (t : Fin nt) :
    R^[3, 3] :=
  Tensor.ofFn fun kj =>
    if kj.1.val = 0 then pos[model.tri0.get t, kj.2]
    else if kj.1.val = 1 then pos[model.tri1.get t, kj.2]
    else pos[model.tri2.get t, kj.2]

/-- GradBench `ht/objective`, complicated variant: the point on triangle `corr i` with barycentric
coordinates `us_i`. The differentiated inputs are `theta` and `us`. -/
@[autodiff theta
  (assuming := (hnorm : ∀ aa : R^[3], ¬ ROps.sqrt (aa.dot aa) < 0.0001)
               (hpos : ∀ aa : R^[3], 0 < aa.dot aa))
  (rules := fwd vfwd)]
def objectiveComplicated {nv nt np : Nat} (theta : R^[26]) (us : R^[np, 2])
    (model : Model R Rs nv nt) (corr : Tensor.LookupMap np nt) (points : R^[np, 3]) : R^[np, 3] :=
  let pos := skinnedVertexPositions model (toPoseParams theta)
  Tensor.ofFn fun ij =>
    (baryResidual (Tensor.ofFn fun k => us[ij.1, k]) (triangleRows model pos (corr.get ij.1))
      (Tensor.ofFn fun j => points[ij.1, j]))[ij.2]

/-! ### At `Float64`: the residuals of the complicated variant as one kernel launch

`objectiveComplicated` computes, per point and coordinate, `baryResidual` of three small tensors
(the barycentric coordinates, the triangle's rows, the point), each a heap allocation: at
`c = 100000` points this is most of the objective. `objectiveComplicatedK` computes the residuals
in one launch over `Fin np × Fin 3` of a kernel compiled to C (`Tensor.ofFnK`), the vertices read
through the lookup maps; the skinned positions are computed before, as in the generic program. It
is `objectiveComplicated` at `Float64` (`objectiveComplicatedK_eq`). -/

/-- The residual `point − (u₀ P₀ + u₁ P₁ + (1 − u₀ − u₁) P₂)` of every point and coordinate, one
launch. -/
def baryResidualsK {nv nt np : Nat} (us : Float64^[np, 2]) (model : Model Float64 _ nv nt)
    (corr : Tensor.LookupMap np nt) (points : Float64^[np, 3]) (pos : Float64^[nv, 3]) :
    Float64^[np, 3] :=
  Tensor.ofFnK fun ij =>
    let t := corr.get ij.1
    let u₀ := us[ij.1, (0 : Fin 2)]
    let u₁ := us[ij.1, (1 : Fin 2)]
    points[ij.1, ij.2] - (u₀ * pos[model.tri0.get t, ij.2] + u₁ * pos[model.tri1.get t, ij.2] +
      (1 - u₀ - u₁) * pos[model.tri2.get t, ij.2])

/-- GradBench `ht/objective`, complicated variant, at `Float64` through `baryResidualsK`. -/
def objectiveComplicatedK {nv nt np : Nat} (theta : Float64^[26]) (us : Float64^[np, 2])
    (model : Model Float64 _ nv nt) (corr : Tensor.LookupMap np nt) (points : Float64^[np, 3]) :
    Float64^[np, 3] :=
  baryResidualsK us model corr points (skinnedVertexPositions model (toPoseParams theta))

theorem objectiveComplicatedK_eq {nv nt np : Nat} (theta : Float64^[26]) (us : Float64^[np, 2])
    (model : Model Float64 _ nv nt) (corr : Tensor.LookupMap np nt) (points : Float64^[np, 3]) :
    objectiveComplicatedK theta us model corr points = objectiveComplicated theta us model corr points := by
  simp only [objectiveComplicatedK, baryResidualsK, objectiveComplicated, baryResidual, triangleRows,
    Tensor.Lemmas.ofFnK_eq, Tensor.Lemmas.getElem_ofFn]
  rfl

/-! ### The Jacobian -/

/-- The unit direction `e_c` of `R^[26]`. -/
def unit26 (c : Fin 26) : R^[26] := Tensor.ofFn fun k => if k = c then 1 else 0

/-- GradBench `ht/jacobian`, simple variant: column `c` is the directional derivative of
`objectiveSimple` along `e_c`, as `R^[26, np, 3]` (`J[c, i, j] = ∂ err_{i,j} / ∂ θ_c`). -/
def jacobianSimpleCols {nv nt np : Nat} (theta : R^[26]) (model : Model R Rs nv nt)
    (corr : Tensor.LookupMap np nv) (points : R^[np, 3]) : R^[26, np, 3] :=
  (Tensor.ofFn fun c : Fin 26 =>
    (objectiveSimple.fwdDeriv theta model corr points (unit26 c)).2).uncurry

/-- The 26 directions of `theta` as one batch: the identity, column `c` the basis vector `c`. -/
def eye26 : R^[26, 26] := Tensor.ofFn fun ij => if ij.1 = ij.2 then 1 else 0

/-- GradBench `ht/jacobian`, simple variant, in one vectorized pass (`vecFwdDeriv` at the batch
`eye26`: the primal once, the 26 tangents together), read into `R^[26, np, 3]`.
`jacobianSimpleCols` is the forward pass per direction. -/
def jacobianSimple {nv nt np : Nat} (theta : R^[26]) (model : Model R Rs nv nt)
    (corr : Tensor.LookupMap np nv) (points : R^[np, 3]) : R^[26, np, 3] :=
  let J := (objectiveSimple.vecFwdDeriv theta model corr points (Fin 26) 26 eye26).2
  Tensor.ofFn fun cij : Fin 26 × (Fin np × Fin 3) => J[(cij.2, cij.1)]

/-- The barycentric combination of the complicated variant as a sparse matrix: row `i` holds `u₀`,
`u₁`, `1 − u₀ − u₁` at the three vertices of triangle `corr i` (the entries summed and sorted,
`SparseMatrix.ofCoo`), so that the positions on the triangles are `bary *ᵥ pos`. A constant of the
`theta` columns of the Jacobian. -/
def baryMatrix {nv nt np : Nat} (us : R^[np, 2]) (model : Model R Rs nv nt)
    (corr : Tensor.LookupMap np nt) : CsrMatrix R (Fin np) (Fin nv) :=
  SparseMatrix.ofCoo (CooTensor.ofFn fun e : Fin (np * 3) =>
    let ik : Fin np × Fin 3 := IndexType.fromFin e
    let t := corr.get ik.1
    let u₀ := us[ik.1, (0 : Fin 2)]
    let u₁ := us[ik.1, (1 : Fin 2)]
    if ik.2.val = 0 then ((ik.1, model.tri0.get t), u₀)
    else if ik.2.val = 1 then ((ik.1, model.tri1.get t), u₁)
    else ((ik.1, model.tri2.get t), 1 - u₀ - u₁))

/-- The residuals of the complicated variant with the barycentric combination as a matrix:
`points − bary *ᵥ pos`. `objectiveComplicated` when `bary = baryMatrix us model corr` (in exact
arithmetic: the matrix sums its entries in column order). Differentiated in `theta`, `bary` a
constant: the per-point work of vectorized forward mode is one sparse product. -/
@[autodiff theta
  (assuming := (hnorm : ∀ aa : R^[3], ¬ ROps.sqrt (aa.dot aa) < 0.0001)
               (hpos : ∀ aa : R^[3], 0 < aa.dot aa))
  (rules := vfwd)]
def residualsBary {nv nt np : Nat} (theta : R^[26]) (bary : CsrMatrix R (Fin np) (Fin nv))
    (model : Model R Rs nv nt) (points : R^[np, 3]) : R^[np, 3] :=
  points - bary *ᵥ skinnedVertexPositions model (toPoseParams theta)

/-- The residuals as functions of all the barycentric coordinates at once, the positions given. -/
@[autodiff us (rules := fwd)]
def baryResiduals {nv nt np : Nat} (us : R^[np, 2]) (model : Model R Rs nv nt)
    (corr : Tensor.LookupMap np nt) (points : R^[np, 3]) (pos : R^[nv, 3]) : R^[np, 3] :=
  Tensor.ofFn fun ij =>
    let t := corr.get ij.1
    points[ij] - (us[ij.1, (0 : Fin 2)] * pos[model.tri0.get t, ij.2] +
      us[ij.1, (1 : Fin 2)] * pos[model.tri1.get t, ij.2] +
      (1 - us[ij.1, (0 : Fin 2)] - us[ij.1, (1 : Fin 2)]) * pos[model.tri2.get t, ij.2])

/-- GradBench `ht/jacobian`, complicated variant: the `theta` columns as the batch
`((Fin np × Fin 3) × Fin 26)` of the vectorized pass (`J[((i, j), c)] = ∂ err_{i,j} / ∂ θ_c`, the
layout the tool writes row by row) and the two barycentric columns of every point as `R^[np, 3, 2]` (`Ju[i, j, k] = ∂ err_{i,j} / ∂ us_{i,k}`).
The `theta` columns are one vectorized pass of `residualsBary` at `eye26`. Residual `i` depends on
`us_i` only, so the barycentric columns are two forward passes of `baryResiduals`, in the
directions `e_k` of every point at once (`ofFn fun ik' => if ik'.2 = k then 1 else 0`): entry
`(i, j)` of pass `k` is `∂ err_{i,j} / ∂ us_{i,k}`. -/
def jacobianComplicated {nv nt np : Nat} (theta : R^[26]) (us : R^[np, 2])
    (model : Model R Rs nv nt) (corr : Tensor.LookupMap np nt) (points : R^[np, 3]) :
    Tensor R ((Fin np × Fin 3) × Fin 26) × R^[np, 3, 2] :=
  let pos := skinnedVertexPositions model (toPoseParams theta)
  let J := (residualsBary.vecFwdDeriv theta (baryMatrix us model corr) model points (Fin 26) 26 eye26).2
  let d0 := (baryResiduals.fwdDeriv us model corr points pos
    (Tensor.ofFn fun ik => if ik.2.val = 0 then 1 else 0)).2
  let d1 := (baryResiduals.fwdDeriv us model corr points pos
    (Tensor.ofFn fun ik => if ik.2.val = 1 then 1 else 0)).2
  (J,
   Tensor.ofFn fun ijk : Fin np × Fin 3 × Fin 2 =>
     if ijk.2.2.val = 0 then d0[(ijk.1, ijk.2.1)] else d1[(ijk.1, ijk.2.1)])

/-- The hypotheses of the Jacobian's rules on the data: the global rotation `theta_{0..2}` (the one
argument of `angleAxisToRotationMatrix`) satisfies `0 < aa.dot aa` and `¬ ‖aa‖ < 0.0001`. -/
def domainCheck (theta : R^[26]) : Bool :=
  let aa : R^[3] := Tensor.ofFn fun r => theta[(⟨r.val, by omega⟩ : Fin 26)]
  decide (0 < aa.dot aa) && !decide (ROps.sqrt (aa.dot aa) < 0.0001)

-- AD rules the Jacobian needs, all through `autodiff` primitives with their forward rules:
-- `toPoseParams` (`ofFn` with `ite` on indices), `rotAxis`, `eulerAnglesToRotationMatrix`
-- (`Tensor.matMul`), `homogeneous` (`dite` on indices), `boneStep` (a `dite` on the parent, the
-- row write as `ofFn`), `absolutes` (the `for_all_fast` loop), `boneTransforms`, `mappedTransforms`
-- (`ofFn` of products), the sparse products `model.skin *ᵥ …`, `bary *ᵥ …` and the dense
-- `onesCol nv *ᵥ tRow` (`Rules/NumLean/SparseMatMul.lean`: one product of the batch read as a
-- matrix), `angleAxisToRotationMatrix` (`Tensor.dot`, `ROps.sqrt`, `ROps.sin`, `ROps.cos`, division
-- under `hpos`, the branch under `hnorm`), `skinnedVertexPositions`, `baryResidual`, `triangleRows`,
-- `objectiveSimple`, `objectiveComplicated`, `residualsBary`, `baryResiduals`.

end NumLeanADGradBench.Ht
