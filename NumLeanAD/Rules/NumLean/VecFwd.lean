/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.MatMul
public import NumLeanAD.Rules.NumLean.BatchMatMul
public import NumLeanAD.Rules.NumLean.VecMatMul
public import NumLeanAD.Rules.NumLean.RealFun
public import NumLeanAD.Rules.NumLean.Trig
public import NumLeanAD.Rules.NumLean.GetElem
public import NumLeanAD.Rules.NumLean.OfFn
public import NumLeanAD.Rules.NumLean.ForAllIn
public import NumLeanAD.AD.HasVecFwdFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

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

-- a constant's batch is `0`: its columns are `0` and the products with them vanish on emit
attribute [data_synth_simp] VecTangent.col_zero


/-- The batch of `M` tangents of the scalar: `R^[M]`. -/
noncomputable instance vecTangentScalar :
    letI := rclikeOfOps R
    VecTangent R M R (Tensor R M) :=
  letI := rclikeOfOps R
  { col := fun dX m => dX[m]
    ofCols := fun v => Tensor.ofFn v
    col_ofCols := fun v m => NumLean.Tensor.Lemmas.getElem_ofFn v m
    col_zero := fun m => NumLean.Tensor.Lemmas.getElem_zero m
    col_add := fun a b m => NumLean.Tensor.Lemmas.getElem_add a b m
    col_neg := fun a m => NumLean.Tensor.Lemmas.getElem_neg a m
    col_sub := fun a b m => NumLean.Tensor.Lemmas.getElem_sub a b m
    col_smul := fun c a m => by
      rw [NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul] }

instance vecTangentScalar_ext :
    letI := rclikeOfOps R
    VecTangent.Ext R M R (Tensor R M) :=
  letI := rclikeOfOps R
  ⟨fun _ _ h => NumLean.Tensor.Lemmas.ext h⟩

/-- The batch of `M` tangents of `R^[J]`: the matrix `R^[J, M]`, column `m` the tangent `m`. -/
noncomputable instance vecTangentTensor :
    letI := rclikeOfOps R
    VecTangent R M (Tensor R J) (Tensor R (J × M)) :=
  letI := rclikeOfOps R
  { col := fun dX m => Tensor.ofFn fun j => dX[j, m]
    ofCols := fun v =>
      let cs := Vector.ofFn fun k : Fin nM => v (IndexType.fromFin k)
      Tensor.ofFn fun jm : J × M => cs[IndexType.toFin jm.2][jm.1]
    col_ofCols := fun v m => by
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_ofFn, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
        IndexType.fromFin_toFin]
    col_zero := fun m => by
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_zero]
    col_add := fun a b m => by
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_add]
    col_neg := fun a m => by
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_neg]
    col_sub := fun a b m => by
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_sub]
    col_smul := fun c a m => by
      ext j
      simp only [NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_smul] }

instance vecTangentTensor_ext :
    letI := rclikeOfOps R
    VecTangent.Ext R M (Tensor R J) (Tensor R (J × M)) :=
  letI := rclikeOfOps R
  ⟨fun a b h => by
    ext ⟨j, m⟩
    have := congrArg (fun t : Tensor R J => t[j]) (h m)
    simpa only [col, NumLean.Tensor.Lemmas.getElem_ofFn] using this⟩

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
      let cs := Vector.ofFn fun k : Fin nM => v (IndexType.fromFin k)
      Tensor.ofFn fun jm : J × M => cs[IndexType.toFin jm.2][jm.1] := rfl

/-- The outer product of a scalar batch with a vector: `spread dY z = z ⊗ dY`. -/
noncomputable instance vecSpreadTensor :
    letI := rclikeOfOps R
    VecSpread R M (Tensor R M) (Tensor R J) (Tensor R (J × M)) :=
  letI := rclikeOfOps R
  { spread := fun a z => Tensor.ofFn fun jm => z[jm.1] * a[jm.2]
    col_spread := fun a z m => by
      ext j
      simp only [col_tensor, col_scalar, NumLean.Tensor.Lemmas.getElem_ofFn,
        NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, mul_comm] }

/-- A scalar times a scalar batch: `spread dY z = z • dY`. -/
noncomputable instance vecSpreadScalar :
    letI := rclikeOfOps R
    VecSpread R M (Tensor R M) R (Tensor R M) :=
  letI := rclikeOfOps R
  { spread := fun a z => z • a
    col_spread := fun a z m => by
      simp only [col_scalar, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, mul_comm] }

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
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (f g : X → Tensor R I)
      {f' g' : X → XI → Tensor R I × Tensor R (I × M)}
      (hf : HasVecFwdFDeriv R M f f') (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R M) (fun x => (f x).dot (g x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y.dot z, (z *ᵥ dY : Tensor R M) + (y *ᵥ dZ : Tensor R M))) := by
  let := IndexType.fintype I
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
      NumLean.Tensor.Lemmas.getElem_add, NumLean.Tensor.Lemmas.getElem_vecMatMul,
      NumLean.Tensor.Lemmas.getElem_vecMatMul]
    dsimp only
    have e (u v : Tensor R I) : u.dot v = ∑ i : I, u[i] * v[i] := Tensor.inner_eq_sum u v
    rw [e, e]
    simp only [col_tensor, NumLean.Tensor.Lemmas.getElem_ofFn]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Scalar functions -/

set_option linter.unusedVariables false in
/-- `h (f x)` with `h' = c`: the batch scaled, `c x • dY`. -/
theorem hasVecFwdFDeriv_comp_scalar :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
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
  simp only [col_scalar, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, mul_comm]

@[data_synth]
theorem ROps.sin.arg_x.HasVecFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasVecFwdFDeriv R M (XI := Tensor R M) (YI := Tensor R M) (fun x : R => ROps.sin x)
      (fun x dX => (ROps.sin x, ROps.cos x • dX)) := by
  letI := rclikeOfOps R
  refine HasVecFwdFDeriv.of_fwd ROps.sin.arg_x.HasFwdFDeriv_simple_rule (fun _ _ => rfl) (fun x dX m => ?_)
  simp only [col_scalar, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, mul_comm]

@[data_synth]
theorem ROps.cos.arg_x.HasVecFwdFDeriv_simple_rule :
    letI := rclikeOfOps R
    HasVecFwdFDeriv R M (XI := Tensor R M) (YI := Tensor R M) (fun x : R => ROps.cos x)
      (fun x dX => (ROps.cos x, (-ROps.sin x) • dX)) := by
  letI := rclikeOfOps R
  refine HasVecFwdFDeriv.of_fwd ROps.cos.arg_x.HasFwdFDeriv_simple_rule (fun _ _ => rfl) (fun x dX m => ?_)
  simp only [col_scalar, NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, mul_comm]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sqrt.arg_x.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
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
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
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
  simp only [col_scalar, col_tensor, NumLean.Tensor.Lemmas.getElem_ofFn]

set_option linter.unusedVariables false in
/-- `Tensor.ofFn fun i => f x i`: every entry's value and batch computed once (`ys`, a `Vector`
over the flat index), the values and the batch matrix read from it. -/
@[data_synth]
theorem Tensor.ofFn.arg_f.HasVecFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (f : X → I → R) {f' : I → X → XI → R × Tensor R M}
      (hf : ∀ i, HasVecFwdFDeriv R M (fun x => f x i) (f' i)),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R (I × M))
      (fun x => Tensor.ofFn (fun i => f x i))
      (fun x dX =>
        let ys := Vector.ofFn fun k : Fin nI => f' (IndexType.fromFin k) x dX
        (Tensor.ofFn fun i => ys[IndexType.toFin i].1,
         Tensor.ofFn fun im : I × M => ys[IndexType.toFin im.1].2[im.2])) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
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
    simp only [col_tensor, NumLean.Tensor.Lemmas.getElem_ofFn, Fin.getElem_fin, Vector.getElem_ofFn,
      Fin.eta, IndexType.fromFin_toFin, ContinuousLinearMap.pi_apply]
    rw [hdf']
    rfl

/-! ### `*ᵥ`: the forward derivative per column, `matMul` kernels -/

set_option linter.unusedVariables false in
/-- `f x *ᵥ g x` (matrix–matrix, `R^[n, m]` by `R^[m, k]`): per tangent `q` of the batch,
`y *ᵥ col dZ q + col dY q *ᵥ z` (two `matMul`s), the columns assembled by `ofCols`. A batched kernel
contracting the batch matrices directly is a NumLean gap. -/
@[data_synth]
theorem Tensor.matMul.arg_a0a1.HasVecFwdFDeriv_rule {n m k : ℕ} :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (f : X → R^[n, m]) (g : X → R^[m, k])
      {f' : X → XI → R^[n, m] × Tensor R ((Fin n × Fin m) × M)}
      {g' : X → XI → R^[m, k] × Tensor R ((Fin m × Fin k) × M)}
      (hf : HasVecFwdFDeriv R M f f') (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R ((Fin n × Fin k) × M))
      (fun x => f x *ᵥ g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y *ᵥ z, ofCols (K := R) (X := R^[n, k]) fun q : M =>
          y *ᵥ col (K := R) (X := R^[m, k]) dZ q + col (K := R) (X := R^[n, m]) dY q *ᵥ z)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  have hb := isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin n) (J := Fin m) (L := Fin k)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R ((Fin n × Fin k) × M))
    (df := fun x => (hb.deriv (f x, g x)).comp ((df x).prod (dg x)))
    (fun x => (hb.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x)))
    (fun x dX => ?_) (fun x dX q => ?_)
  · show (f' x dX).1 *ᵥ (g' x dX).1 = f x *ᵥ g x
    rw [hfv, hgv]
  · show col R (ofCols (K := R) (X := R^[n, k]) fun q : M =>
        (f' x dX).1 *ᵥ col (K := R) (X := R^[m, k]) (g' x dX).2 q
          + col (K := R) (X := R^[n, m]) (f' x dX).2 q *ᵥ (g' x dX).1) q = _
    rw [col_ofCols, ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, hfc, hgc, hfv, hgv]

set_option linter.unusedVariables false in
/-- `batchMatMul (f x) (g x)` (`R^[b, n, m]` by `R^[b, m, k]`): per tangent `q`, the two batched
products of `batchMatMul`'s forward rule, the columns assembled by `ofCols`. -/
@[data_synth]
theorem Tensor.batchMatMul.arg_a0a1.HasVecFwdFDeriv_rule {b n m k : ℕ} :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (f : X → R^[b, n, m]) (g : X → R^[b, m, k])
      {f' : X → XI → R^[b, n, m] × Tensor R ((Fin b × Fin n × Fin m) × M)}
      {g' : X → XI → R^[b, m, k] × Tensor R ((Fin b × Fin m × Fin k) × M)}
      (hf : HasVecFwdFDeriv R M f f') (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R ((Fin b × Fin n × Fin k) × M))
      (fun x => Tensor.batchMatMul (f x) (g x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (Tensor.batchMatMul y z, ofCols (K := R) (X := R^[b, n, k]) fun q : M =>
          Tensor.batchMatMul y (col (K := R) (X := R^[b, m, k]) dZ q) +
            Tensor.batchMatMul (col (K := R) (X := R^[b, n, m]) dY q) z)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  have hb := isBoundedBilinearMap_batchMatMul (R := R) (Rs := Rs) (S := Fin b) (I := Fin n)
    (J := Fin m) (L := Fin k)
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI)
    (YI := Tensor R ((Fin b × Fin n × Fin k) × M))
    (df := fun x => (hb.deriv (f x, g x)).comp ((df x).prod (dg x)))
    (fun x => (hb.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x)))
    (fun x dX => ?_) (fun x dX q => ?_)
  · show Tensor.batchMatMul (f' x dX).1 (g' x dX).1 = Tensor.batchMatMul (f x) (g x)
    rw [hfv, hgv]
  · show col R (ofCols (K := R) (X := R^[b, n, k]) fun q : M =>
        Tensor.batchMatMul (f' x dX).1 (col (K := R) (X := R^[b, m, k]) (g' x dX).2 q)
          + Tensor.batchMatMul (col (K := R) (X := R^[b, n, m]) (f' x dX).2 q) (g' x dX).1) q = _
    rw [col_ofCols, ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, hfc, hgc, hfv, hgv]

/-! ### `for_all_fast` loops -/

set_option linter.unusedVariables false in
/-- A `for_all_fast` loop: the batch of the accumulator rides along (`Fin.foldl`'s rule). -/
@[data_synth]
theorem forAllInAcc.arg_initf.HasVecFwdFDeriv_rule {α : Type} [LE α] [LT α] [DecidableLT α]
    [NumLean.RcoNativeStep α] (xs : Std.Rco α) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] {A : Type*} [NormedAddCommGroup A] [NormedSpace R A]
      {AI : Type*} [BatchOps AI] [SMul R AI] [VecTangent R M A AI]
      (init : X → A) {init' : X → XI → A × AI} (hinit : HasVecFwdFDeriv R M init init')
      (f : X → A → (i : α) → i ∈ xs → A) {f' : (i : α) → i ∈ xs → X × A → XI × AI → A × AI}
      (hf : ∀ i h, HasVecFwdFDeriv R M (fun xa : X × A => f xa.1 xa.2 i h) (f' i h)),
    HasVecFwdFDeriv R M
      (fun x => forAllInAcc xs (init x) (fun acc i h => f x acc i h))
      (fun x dX =>
        let' (a₀, dA₀) := init' x dX
        let' (a, dA) := forAllInAcc xs (a₀, dA₀) (fun adA i h =>
          let' (a, dA) := adA
          f' i h (x, a) (dX, dA))
        (a, dA)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ A _ _ AI _ _ _ init init' hinit f f' hf
  simp only [forAllInAcc_eq_fin_foldl]
  exact Fin.foldl.arg_initf.HasVecFwdFDeriv_rule init hinit
    (fun x acc i => f x acc (NumLean.rcoNativeEntries xs)[i.1].1 (NumLean.rcoNativeEntries xs)[i.1].2)
    (fun i => hf _ _)

/-! ### `•` of a tensor by a scalar (the `Tensor`'s own `SMul`, as forward mode's `tensor_rule`) -/

set_option linter.unusedVariables false in
/-- `f x • g x`: `c • dX` plus the scalar batch spread along `x` (`x ⊗ dC`). -/
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasVecFwdFDeriv_tensor_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (f : X → R) (g : X → Tensor R I)
      {f' : X → XI → R × Tensor R M} {g' : X → XI → Tensor R I × Tensor R (I × M)}
      (hf : HasVecFwdFDeriv R M f f') (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R (I × M)) (fun w => f w • g w)
      (fun w dW =>
        let' (c, dC) := f' w dW
        let' (x, dX) := g' w dW
        (c • x, c • dX + Tensor.ofFn fun im : I × M => x[im.1] * dC[im.2])) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ f g f' g' hf hg
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R (I × M))
    (df := fun w => f w • dg w + (df w).smulRight (g w)) (fun w => (hfd w).smul (hgd w))
    (fun w dW => ?_) (fun w dW m => ?_)
  · show (f' w dW).1 • (g' w dW).1 = f w • g w
    rw [hfv, hgv]
  · rw [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hfc, hgc]
    ext i
    simp only [col_tensor, col_scalar, NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_add,
      NumLean.Tensor.Lemmas.getElem_smul, smul_eq_mul, hfv, hgv]
    ring

set_option linter.unusedVariables false in
/-- `c • g x` with a constant `c`. -/
@[data_synth 1100]
theorem HSMul.hSMul.arg_a1.HasVecFwdFDeriv_tensor_rule (c : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {XI : Type*} [BatchOps XI] [SMul R XI]
      [VecTangent R M X XI] (g : X → Tensor R I)
      {g' : X → XI → Tensor R I × Tensor R (I × M)} (hg : HasVecFwdFDeriv R M g g'),
    HasVecFwdFDeriv R M (XI := XI) (YI := Tensor R (I × M)) (fun w => c • g w)
      (fun w dW =>
        let' (x, dX) := g' w dW
        (c • x, c • dX)) := by
  letI := rclikeOfOps R
  intro _ XI _ _ _ g g' hg
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := M) (XI := XI) (YI := Tensor R (I × M))
    (df := fun w => c • dg w) (fun w => (hgd w).const_smul c) (fun w dW => ?_) (fun w dW m => ?_)
  · show c • (g' w dW).1 = c • g w
    rw [hgv]
  · rw [smul_apply, hgc]
    ext i
    simp only [col_tensor, NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_smul]

end Rules

end NumLeanAD
