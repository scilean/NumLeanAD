module

public import NumLeanAD.Rules.NumLean.MatMul
public import NumLeanAD.Rules.NumLean.VecMatMul
public import NumLeanAD.AD.HasVecFwdFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Vectorized forward mode on `Tensor`

The batch of `M` tangents of a scalar is `R^[M]` (entry `m` the tangent `m`), of `R^[J]` the
matrix `Tensor R (J × M)` (column `m` the tangent `m`), so that the batched derivative of a linear
map is the map applied to the matrix: `A *ᵥ dX` is one `matMul` for the 26 directions of `ht`
instead of 26 `matVecMul`s. The rules follow from the forward rules by
`HasVecFwdFDeriv.of_fwd` and a computation of the columns.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)
open scoped NumLean
open VecTangent

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  {I J M : Type} {nI nJ nM : ℕ} [IndexType I nI] [IndexType J nJ] [IndexType M nM]

/-! ### The batches -/

/-- The batch of `M` tangents of the scalar: `R^[M]`. -/
noncomputable instance vecTangentScalar :
    letI := rclikeOfOps R
    VecTangent R M R (Tensor R M) :=
  letI := rclikeOfOps R
  { col := fun dX m => dX[m]
    col_add := fun a b m => NumLean.Tensor.getElem_add a b m
    col_smul := fun c a m => by
      rw [NumLean.Tensor.getElem_smul, smul_eq_mul]
    ext := fun a b h => NumLean.Tensor.ext h }

/-- The batch of `M` tangents of `R^[J]`: the matrix `R^[J, M]`, column `m` the tangent `m`. -/
noncomputable instance vecTangentTensor :
    letI := rclikeOfOps R
    VecTangent R M (Tensor R J) (Tensor R (J × M)) :=
  letI := rclikeOfOps R
  { col := fun dX m => Tensor.ofFn fun j => dX[j, m]
    col_add := fun a b m => by
      ext j
      simp only [NumLean.Tensor.getElem_ofFn, NumLean.Tensor.getElem_add]
    col_smul := fun c a m => by
      ext j
      simp only [NumLean.Tensor.getElem_ofFn, NumLean.Tensor.getElem_smul]
    ext := fun a b h => by
      ext ⟨j, m⟩
      have := congrArg (·[j]) (h m)
      simpa only [NumLean.Tensor.getElem_ofFn] using this }

@[simp] theorem col_scalar (dX : Tensor R M) (m : M) :
    letI := rclikeOfOps R
    col R dX m = dX[m] := rfl

@[simp] theorem col_tensor (dX : Tensor R (J × M)) (m : M) :
    letI := rclikeOfOps R
    col R dX m = Tensor.ofFn fun j => dX[j, m] := rfl

/-- The outer product of a scalar batch with a vector: `spread dY z = z ⊗ dY`. -/
noncomputable instance vecSpreadTensor :
    letI := rclikeOfOps R
    VecSpread R M (Tensor R M) (Tensor R J) (Tensor R (J × M)) :=
  letI := rclikeOfOps R
  { spread := fun a z => Tensor.ofFn fun jm => z[jm.1] * a[jm.2]
    col_spread := fun a z m => by
      ext j
      simp only [col_tensor, col_scalar, NumLean.Tensor.getElem_ofFn,
        NumLean.Tensor.getElem_smul, smul_eq_mul, mul_comm] }

/-- A scalar times a scalar batch: `spread dY z = z • dY`. -/
noncomputable instance vecSpreadScalar :
    letI := rclikeOfOps R
    VecSpread R M (Tensor R M) R (Tensor R M) :=
  letI := rclikeOfOps R
  { spread := fun a z => z • a
    col_spread := fun a z m => by
      simp only [col_scalar, NumLean.Tensor.getElem_smul, smul_eq_mul, mul_comm] }

/-! ### `dot` -/

section Rules

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
/-- `⟪f x, g x⟫`: the batch `z *ᵥ dY + y *ᵥ dZ` (a `vecMatMul` of the other operand with the
batch matrix). -/
@[data_synth]
theorem Tensor.dot.arg_a0a1.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [NormedAddCommGroup XI] [NormedSpace R XI]
      [VecTangent R M X XI] (f g : X → Tensor R I)
      {f' g' : X → XI → Tensor R I × Tensor R (I × M)}
      (hf : HasVecFwdFDeriv R M f f') (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => (f x).dot (g x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y.dot z, (z *ᵥ dY : Tensor R M) + (y *ᵥ dZ : Tensor R M))) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  have hb := isBoundedBilinearMap_dot (R := R) (Rs := Rs) (I := I)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R M)
    (df := fun x => (hb.deriv (f x, g x)).comp ((df x).prod (dg x)))
    (fun x => (hb.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x)))
    (fun x dX => ?_) (fun x dX m => ?_)
  · show (f' x dX).1.dot (g' x dX).1 = (f x).dot (g x)
    rw [hfv, hgv]
  · show ((g' x dX).1 *ᵥ (f' x dX).2 + (f' x dX).1 *ᵥ (g' x dX).2 : Tensor R M)[m]
      = (hb.deriv (f x, g x)) ((df x).prod (dg x) (col R dX m))
    rw [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply, hfc, hgc, hfv, hgv,
      NumLean.Tensor.getElem_add, NumLean.Tensor.getElem_vecMatMul,
      NumLean.Tensor.getElem_vecMatMul]
    dsimp only
    have e (u v : Tensor R I) : u.dot v = ∑ i : I, u[i] * v[i] := Tensor.inner_eq_sum u v
    rw [e, e]
    simp only [col_tensor, NumLean.Tensor.getElem_ofFn]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Rules

end NumLeanAD
