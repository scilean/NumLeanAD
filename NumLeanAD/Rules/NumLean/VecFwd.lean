module

public import NumLeanAD.Rules.NumLean.MatMul
public import NumLeanAD.Rules.NumLean.VecMatMul
public import NumLeanAD.Rules.NumLean.RealFun
public import NumLeanAD.Rules.NumLean.Trig
public import NumLeanAD.Rules.NumLean.GetElem
public import NumLeanAD.Rules.NumLean.OfFn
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

-- the scalar's `NormedSpace R R` as the generic rules state it (`NormedField.toNormedSpace`), not
-- through `RCLike.innerProductSpace`: the matcher compares the instances of a premise's codomain
-- syntactically
attribute [local instance 2000] NormedField.toNormedSpace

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
    ofCols := fun v => Tensor.ofFn v
    col_ofCols := fun v m => NumLean.Tensor.getElem_ofFn v m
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
    ofCols := fun v => Tensor.ofFn fun jm : J × M => (v jm.2)[jm.1]
    col_ofCols := fun v m => by
      ext j
      simp only [NumLean.Tensor.getElem_ofFn]
    col_add := fun a b m => by
      ext j
      simp only [NumLean.Tensor.getElem_ofFn, NumLean.Tensor.getElem_add]
    col_smul := fun c a m => by
      ext j
      simp only [NumLean.Tensor.getElem_ofFn, NumLean.Tensor.getElem_smul]
    ext := fun a b h => by
      ext ⟨j, m⟩
      have := congrArg (fun t : Tensor R J => t[j]) (h m)
      simpa only [NumLean.Tensor.getElem_ofFn] using this }

@[simp, ops_simp] theorem col_scalar (dX : Tensor R M) (m : M) :
    letI := rclikeOfOps R
    col (X := R) R dX m = dX[m] := rfl

@[simp, ops_simp] theorem col_tensor (dX : Tensor R (J × M)) (m : M) :
    letI := rclikeOfOps R
    col (X := Tensor R J) R dX m = Tensor.ofFn fun j => dX[j, m] := rfl

@[simp, ops_simp] theorem ofCols_scalar (v : M → R) :
    letI := rclikeOfOps R
    ofCols (K := R) (X := R) (XI := Tensor R M) v = Tensor.ofFn v := rfl

@[simp, ops_simp] theorem ofCols_tensor (v : M → Tensor R J) :
    letI := rclikeOfOps R
    ofCols (K := R) (X := Tensor R J) (XI := Tensor R (J × M)) v =
      Tensor.ofFn fun jm : J × M => (v jm.2)[jm.1] := rfl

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

@[simp, ops_simp] theorem spread_tensor (a : Tensor R M) (z : Tensor R J) :
    letI := rclikeOfOps R
    VecSpread.spread (K := R) (I := M) (Y := Tensor R J) (YI := Tensor R (J × M)) a z =
      Tensor.ofFn fun jm : J × M => z[jm.1] * a[jm.2] := rfl

@[simp, ops_simp] theorem spread_scalar (a : Tensor R M) (z : R) :
    letI := rclikeOfOps R
    VecSpread.spread (K := R) (I := M) (Y := R) (YI := Tensor R M) a z = z • a := rfl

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

/-! ### Scalar functions -/

set_option linter.unusedVariables false in
/-- `h (f x)` with `h' = c`: the batch scaled, `c x • dY`. -/
theorem hasVecFwdFDeriv_comp_scalar :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [NormedAddCommGroup XI] [NormedSpace R XI]
      [VecTangent R M X XI] (h : R → R) (c : X → R) (f : X → R) {f' : X → XI → R × Tensor R M}
      (hf : HasVecFwdFDeriv R M f f') (hh : ∀ x, HasDerivAt h (c x) (f x)),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => h (f x))
      (fun x dX => let' (y, dY) := f' x dX; (h y, c x • dY)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ h c f f' hf hh
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R M)
    (df := fun x => c x • df x) (fun x => (hh x).comp_hasFDerivAt x (hfd x))
    (fun x dX => ?_) (fun x dX m => ?_)
  · show h (f' x dX).1 = h (f x)
    rw [hfv]
  · show col R (c x • (f' x dX).2) m = (c x • df x) (col R dX m)
    rw [col_smul, ← hfc]
    rfl

@[data_synth]
theorem ROps.exp.arg_x.HasVecFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasVecFwdFDeriv R M (XI := Tensor R M) (YI := Tensor R M) (fun x : R => ROps.exp x)
      (fun x dX => let e := ROps.exp x; (e, e • dX)) := by
  letI := rclikeOfOps R
  refine HasVecFwdFDeriv.of_fwd ROps.exp.arg_x.HasFwdFDeriv_simple_rule (fun _ _ => rfl) (fun x dX m => ?_)
  simp only [col_scalar, NumLean.Tensor.getElem_smul, smul_eq_mul, mul_comm]

@[data_synth]
theorem ROps.sin.arg_x.HasVecFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasVecFwdFDeriv R M (XI := Tensor R M) (YI := Tensor R M) (fun x : R => ROps.sin x)
      (fun x dX => (ROps.sin x, ROps.cos x • dX)) := by
  letI := rclikeOfOps R
  refine HasVecFwdFDeriv.of_fwd ROps.sin.arg_x.HasFwdFDeriv_simple_rule (fun _ _ => rfl) (fun x dX m => ?_)
  simp only [col_scalar, NumLean.Tensor.getElem_smul, smul_eq_mul, mul_comm]

@[data_synth]
theorem ROps.cos.arg_x.HasVecFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasVecFwdFDeriv R M (XI := Tensor R M) (YI := Tensor R M) (fun x : R => ROps.cos x)
      (fun x dX => (ROps.cos x, (-ROps.sin x) • dX)) := by
  letI := rclikeOfOps R
  refine HasVecFwdFDeriv.of_fwd ROps.cos.arg_x.HasFwdFDeriv_simple_rule (fun _ _ => rfl) (fun x dX m => ?_)
  simp only [col_scalar, NumLean.Tensor.getElem_smul, smul_eq_mul, mul_comm]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sqrt.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [NormedAddCommGroup XI] [NormedSpace R XI]
      [VecTangent R M X XI] (f : X → R) {f' : X → XI → R × Tensor R M}
      (hf : HasVecFwdFDeriv R M f f') (hx : ∀ x, f x ≠ 0),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => ROps.sqrt (f x))
      (fun x dX => let' (y, dY) := f' x dX; let s := ROps.sqrt y; (s, (1 / (2 * s)) • dY)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf hx
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_comp_scalar ROps.sqrt (fun x => 1 / (2 * ROps.sqrt (f x))) f hf
      fun x => Scalar.hasDerivAt_sqrt (f x) (toReal_ne_zero (hx x))) ?_
  funext x dX
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.log.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [NormedAddCommGroup XI] [NormedSpace R XI]
      [VecTangent R M X XI] (f : X → R) {f' : X → XI → R × Tensor R M}
      (hf : HasVecFwdFDeriv R M f f') (hx : ∀ x, f x ≠ 0),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => ROps.log (f x))
      (fun x dX => let' (y, dY) := f' x dX; (ROps.log y, y⁻¹ • dY)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf hx
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_comp_scalar ROps.log (fun x => (f x)⁻¹) f hf
      fun x => Scalar.hasDerivAt_log (f x) (toReal_ne_zero (hx x))) ?_
  funext x dX
  simp only [hf.1]

/-! ### `x[i]` and `Tensor.ofFn` -/

/-- `x[i]`: the row `i` of the batch. -/
@[data_synth]
theorem GetElem.getElem.arg_xs.HasVecFwdFDeriv_simple_rule (i : I) :
    letI := rclikeOfOps R
    HasVecFwdFDeriv R M (XI := Tensor R (I × M)) (YI := Tensor R M)
      (fun x : Tensor R I => x[i]) (fun x dX => (x[i], Tensor.ofFn fun m => dX[i, m])) := by
  letI := rclikeOfOps R
  refine HasVecFwdFDeriv.of_fwd (GetElem.getElem.arg_xs.HasFwdFDeriv_simple_rule i)
    (fun _ _ => rfl) (fun x dX m => ?_)
  simp only [col_scalar, col_tensor, NumLean.Tensor.getElem_ofFn]

set_option linter.unusedVariables false in
/-- `Tensor.ofFn fun i => f x i`: every entry's value and batch computed once (`ys`, a `Vector`
over the flat index), the values and the batch matrix read from it. -/
@[data_synth]
theorem Tensor.ofFn.arg_f.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [NormedAddCommGroup XI] [NormedSpace R XI]
      [VecTangent R M X XI] (f : X → I → R) {f' : I → X → XI → R × Tensor R M}
      (hf : ∀ i, HasVecFwdFDeriv R M (fun x => f x i) (f' i)),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R (I × M))
      (fun x => Tensor.ofFn (fun i => f x i))
      (fun x dX =>
        let ys := Vector.ofFn fun k : Fin nI => f' (IndexType.fromFin k) x dX
        (Tensor.ofFn fun i => ys[IndexType.toFin i].1,
         Tensor.ofFn fun im : I × M => ys[IndexType.toFin im.1].2[im.2])) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f f' hf
  have hv : ∀ i x dX, (f' i x dX).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R (I × M))
    (df := fun x => (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp
      (ContinuousLinearMap.pi fun i => df i x))
    (fun x => ?_) (fun x dX => ?_) (fun x dX m => ?_)
  · have h : HasFDerivAt (fun x => Tensor.ofFnCLM (R := R) (Rs := Rs) (fun i => f x i))
        ((Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => df i x)) x := by
      refine (Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x ?_
      refine hasFDerivAt_pi'.2 fun i => ?_
      rw [ContinuousLinearMap.proj_pi]
      exact hdf i x
    simpa only [Tensor.ofFnCLM_apply] using h
  · show Tensor.ofFn (fun i => (Vector.ofFn fun k : Fin nI =>
        f' (IndexType.fromFin k) x dX)[IndexType.toFin i].1) = Tensor.ofFn fun i => f x i
    congr 1
    funext i
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, IndexType.fromFin_toFin, hv]
  · rw [ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply]
    dsimp only
    ext i
    simp only [col_tensor, NumLean.Tensor.getElem_ofFn, Fin.getElem_fin, Vector.getElem_ofFn,
      Fin.eta, IndexType.fromFin_toFin, ContinuousLinearMap.pi_apply]
    rw [hdf']
    rfl

end Rules

end NumLeanAD
