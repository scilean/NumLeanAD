/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.VecFwd
public import NumLeanAD.Data.Sparse.Batch
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr
meta import NumLeanAD.Meta.Tactic.DataSynth.SimpAttr

/-!
# Vectorized forward mode on `Tensor` over a sparse batch

The batch index `SparseDir n`, the batch of `Y` the stored `(direction, tangent)` entries
`SparseBatch n Y` (`Data/Sparse/Batch.lean`). A linear step is a `map` over the stored directions
(the forward tangent per direction), a sum of two batches their merge: the directions that do not
move a value cost nothing. `ofFn` assembles the entries' batches over the union of their directions.
The rules mirror the dense ones (`VecFwd.lean`). `docs/design/vectorized.md`.
-/

@[expose] public section

set_option linter.style.haveILetI false

attribute [local instance 2000] NormedField.toNormedSpace

namespace NumLeanAD

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)
open scoped NumLean
open VecTangent

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
  {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ] {n : ℕ}

@[simp] theorem col_sparse {K : Type} [RCLike K] {X : Type} [NormedAddCommGroup X] [NormedSpace K X]
    (s : SparseBatch n X) (d : SparseDir n) :
    col (K := K) (X := X) s d = SparseBatch.toFun s d.toFin := rfl

/-! ### The operations of a sparse batch as programs -/

section Ops

variable {X : Type} [NormedAddCommGroup X]

@[ops_simp] theorem SparseBatch.add_eq (a b : SparseBatch n X) :
    a + b = (SparseRep.merge (n := n) a b : SparseBatch n X) := rfl
@[ops_simp] theorem SparseBatch.zero_eq : (0 : SparseBatch n X) = ([] : SparseRep n X) := rfl
@[ops_simp] theorem SparseBatch.neg_eq (a : SparseBatch n X) : -a = SparseBatch.map Neg.neg a := rfl
@[ops_simp] theorem SparseBatch.sub_eq (a b : SparseBatch n X) :
    a - b = (SparseRep.merge (n := n) a (SparseBatch.map Neg.neg b) : SparseBatch n X) := rfl
@[ops_simp] theorem SparseBatch.smul_eq {K : Type} [NormedField K] [NormedSpace K X] (c : K)
    (a : SparseBatch n X) : c • a = SparseBatch.map (c • ·) a := rfl

/-- The zero laws on emit (a constant's batch is `0`): a sparse batch has no lawful `+`, so they are
stated here. -/
@[data_synth_simp, ops_simp] theorem SparseBatch.zero_add (a : SparseBatch n X) : 0 + a = a :=
  SparseRep.merge_nil_left (n := n) a
@[data_synth_simp, ops_simp] theorem SparseBatch.add_zero (a : SparseBatch n X) : a + 0 = a :=
  SparseRep.merge_nil_right (n := n) a
@[data_synth_simp, ops_simp] theorem SparseBatch.smul_zero {K : Type} [NormedField K]
    [NormedSpace K X] (c : K) : c • (0 : SparseBatch n X) = 0 := rfl

end Ops

/-! ### The batches of `R` and `R^[I]`

As in the dense case (`vecTangentScalar`, `vecTangentTensor`), instances at the scalar and the tensor
themselves: they carry the scalar's and the tensor's arguments (`ToReal R`, the tensor's classes),
so a rule's pattern needs no copy of an instance to expose them; such a copy would mention
`rclikeOfOps R`, which is a let-bound instance in a goal under `assuming`, and not match. -/

noncomputable instance vecTangentSparseScalar :
    letI := rclikeOfOps R
    VecTangent R (SparseDir n) R (SparseBatch n R) :=
  letI := rclikeOfOps R
  SparseBatch.vecTangent

noncomputable instance vecTangentSparseTensor :
    letI := rclikeOfOps R
    VecTangent R (SparseDir n) (Tensor R I) (SparseBatch n (Tensor R I)) :=
  letI := rclikeOfOps R
  SparseBatch.vecTangent

/-! ### `x[i]` -/

set_option linter.unusedVariables false in
/-- `(f x)[i]`: the entry `i` of every stored tangent. (An `fn` rule: a `simple` rule on the
variable itself does not match over a sparse batch.) -/
@[data_synth]
theorem GetElem.getElem.arg_xs.HasVecFwdFDeriv_sparse_rule (i : I) :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → Tensor R I)
      {f' : X → XI → Tensor R I × SparseBatch n (Tensor R I)}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => (f x)[i])
      (fun x dX => let' (y, dY) := f' x dX; (y[i], SparseBatch.map (fun t => t[i]) dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f f' hf
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨_, dg, hgd, hgd'⟩ := GetElem.getElem.arg_xs.HasFwdFDeriv_simple_rule (R := R) (Rs := Rs) i
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := SparseDir n) (XI := XI) (YI := SparseBatch n R)
    (df := fun x => (dg (f x)).comp (df x)) (fun x => (hgd (f x)).comp x (hfd x))
    (fun x dX => ?_) (fun x dX d => ?_)
  · show (f' x dX).1[i] = (f x)[i]
    rw [hfv]
  · simp only [col_sparse]
    rw [SparseBatch.toFun_map _ (fun a b => NumLean.Tensor.Lemmas.getElem_add a b i),
      ContinuousLinearMap.comp_apply, hfc, hgd']
    rfl

/-! ### Scalar functions -/

set_option linter.unusedVariables false in
/-- `h (f x)` with `h' = c`: the batch scaled, `c x • dY`. -/
theorem hasVecFwdFDeriv_sparse_comp_scalar :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (h : R → R) (c : X → R) (f : X → R)
      {f' : X → XI → R × SparseBatch n R}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f') (hh : ∀ x, HasDerivAt h (c x) (f x)),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => h (f x))
      (fun x dX => let' (y, dY) := f' x dX; (h y, c x • dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ h c f f' hf hh
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := SparseDir n) (XI := XI) (YI := SparseBatch n R)
    (df := fun x => c x • df x) (fun x => (hh x).comp_hasFDerivAt x (hfd x))
    (fun x dX => ?_) (fun x dX m => ?_)
  · show h (f' x dX).1 = h (f x)
    rw [hfv]
  · show col R (c x • (f' x dX).2) m = (c x • df x) (col R dX m)
    rw [col_smul, ← hfc]
    rfl

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.exp.arg_x.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R) {f' : X → XI → R × SparseBatch n R}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => ROps.exp (f x))
      (fun x dX => let' (y, dY) := f' x dX; let e := ROps.exp y; (e, e • dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f f' hf
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_sparse_comp_scalar ROps.exp (fun x => ROps.exp (f x)) f hf
      fun x => Scalar.hasDerivAt_exp (f x)) ?_
  funext x dX
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sin.arg_x.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R) {f' : X → XI → R × SparseBatch n R}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => ROps.sin (f x))
      (fun x dX => let' (y, dY) := f' x dX; (ROps.sin y, ROps.cos y • dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f f' hf
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_sparse_comp_scalar ROps.sin (fun x => ROps.cos (f x)) f hf
      fun x => Scalar.hasDerivAt_sin (f x)) ?_
  funext x dX
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.cos.arg_x.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R) {f' : X → XI → R × SparseBatch n R}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => ROps.cos (f x))
      (fun x dX => let' (y, dY) := f' x dX; (ROps.cos y, (-ROps.sin y) • dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f f' hf
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_sparse_comp_scalar ROps.cos (fun x => -ROps.sin (f x)) f hf
      fun x => Scalar.hasDerivAt_cos (f x)) ?_
  funext x dX
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.sqrt.arg_x.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R) {f' : X → XI → R × SparseBatch n R}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f') (hx : ∀ x, f x ≠ 0),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => ROps.sqrt (f x))
      (fun x dX => let' (y, dY) := f' x dX; let s := ROps.sqrt y; (s, (1 / (2 * s)) • dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f f' hf hx
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_sparse_comp_scalar ROps.sqrt (fun x => 1 / (2 * ROps.sqrt (f x))) f hf
      fun x => Scalar.hasDerivAt_sqrt (f x) (toReal_ne_zero (hx x))) ?_
  funext x dX
  simp only [hf.1]

set_option linter.unusedVariables false in
@[data_synth]
theorem ROps.log.arg_x.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R) {f' : X → XI → R × SparseBatch n R}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f') (hx : ∀ x, f x ≠ 0),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => ROps.log (f x))
      (fun x dX => let' (y, dY) := f' x dX; (ROps.log y, y⁻¹ • dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f f' hf hx
  refine hasVecFwdFDeriv_from_hasVecFwdFDeriv
    (hasVecFwdFDeriv_sparse_comp_scalar ROps.log (fun x => (f x)⁻¹) f hf
      fun x => Scalar.hasDerivAt_log (f x) (toReal_ne_zero (hx x))) ?_
  funext x dX
  simp only [hf.1]

/-! ### Bilinear operations: `dot`, `*ᵥ`, `•` -/

set_option linter.unusedVariables false in
/-- `B (f x, g x)` for a bounded bilinear `B`: the batch `B (y, dZ) + B (dY, z)`, two maps over the
stored directions and their merge. -/
theorem hasVecFwdFDeriv_sparse_bilinear {K : Type} [RCLike K]
    {Y Z W : Type} [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]
    [NormedAddCommGroup W] [NormedSpace K W] {B : Y × Z → W} (hb : IsBoundedBilinearMap K B)
    {X : Type} [NormedAddCommGroup X] [NormedSpace K X] {XI : Type} [BatchOps XI] [SMul K XI]
    [VecTangent K (SparseDir n) X XI] (f : X → Y) (g : X → Z)
    {f' : X → XI → Y × SparseBatch n Y} {g' : X → XI → Z × SparseBatch n Z}
    (hf : HasVecFwdFDeriv K (SparseDir n) f f') (hg : HasVecFwdFDeriv K (SparseDir n) g g') :
    HasVecFwdFDeriv K (SparseDir n) (XI := XI) (YI := SparseBatch n W) (fun x => B (f x, g x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (B (y, z), SparseBatch.map (fun dz => B (y, dz)) dZ + SparseBatch.map (fun dy => B (dy, z)) dY)) := by
  obtain ⟨hfv, df, hfd, hfc⟩ := hf
  obtain ⟨hgv, dg, hgd, hgc⟩ := hg
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := SparseDir n) (XI := XI) (YI := SparseBatch n W)
    (df := fun x => (hb.deriv (f x, g x)).comp ((df x).prod (dg x)))
    (fun x => (hb.hasFDerivAt (f x, g x)).comp x ((hfd x).prodMk (hgd x)))
    (fun x dX => ?_) (fun x dX d => ?_)
  · show B ((f' x dX).1, (g' x dX).1) = B (f x, g x)
    rw [hfv, hgv]
  · show SparseBatch.toFun (_ + _) d.toFin = _
    rw [SparseBatch.toFun_add, SparseBatch.toFun_map _ (fun a b => hb.add_right _ a b),
      SparseBatch.toFun_map _ (fun a b => hb.add_left a b _), ContinuousLinearMap.comp_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply, hfc, hgc, hfv, hgv]
    rfl

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.dot.arg_a0a1.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f g : X → Tensor R I)
      {f' g' : X → XI → Tensor R I × SparseBatch n (Tensor R I)}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f') (hg : HasVecFwdFDeriv R (SparseDir n) g g'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n R) (fun x => (f x).dot (g x))
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y.dot z, SparseBatch.map (fun dz => y.dot dz) dZ + SparseBatch.map (fun dy => dy.dot z) dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f g f' g' hf hg
  exact hasVecFwdFDeriv_sparse_bilinear (isBoundedBilinearMap_dot (R := R) (Rs := Rs) (I := I))
    f g hf hg

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.matMul.arg_a0a1.HasVecFwdFDeriv_sparse_rule {a b c : ℕ} :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R^[a, b]) (g : X → R^[b, c])
      {f' : X → XI → R^[a, b] × SparseBatch n (R^[a, b])}
      {g' : X → XI → R^[b, c] × SparseBatch n (R^[b, c])}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f') (hg : HasVecFwdFDeriv R (SparseDir n) g g'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n (R^[a, c])) (fun x => f x *ᵥ g x)
      (fun x dX =>
        let' (y, dY) := f' x dX
        let' (z, dZ) := g' x dX
        (y *ᵥ z, SparseBatch.map (fun dz => y *ᵥ dz) dZ + SparseBatch.map (fun dy => dy *ᵥ z) dY)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f g f' g' hf hg
  exact hasVecFwdFDeriv_sparse_bilinear
    (isBoundedBilinearMap_matMul (R := R) (Rs := Rs) (I := Fin a) (J := Fin b) (L := Fin c)) f g hf hg

set_option linter.unusedVariables false in
/-- `f x • g x` (the `Tensor`'s own `SMul`). -/
@[data_synth 1100]
theorem HSMul.hSMul.arg_a0a1.HasVecFwdFDeriv_sparse_tensor_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → R) (g : X → Tensor R I)
      {f' : X → XI → R × SparseBatch n R} {g' : X → XI → Tensor R I × SparseBatch n (Tensor R I)}
      (hf : HasVecFwdFDeriv R (SparseDir n) f f') (hg : HasVecFwdFDeriv R (SparseDir n) g g'),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n (Tensor R I)) (fun w => f w • g w)
      (fun w dW =>
        let' (c, dC) := f' w dW
        let' (x, dX) := g' w dW
        (c • x, SparseBatch.map (fun dx => c • dx) dX + SparseBatch.map (fun dc => dc • x) dC)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ f g f' g' hf hg
  exact hasVecFwdFDeriv_sparse_bilinear (isBoundedBilinearMap_smul (𝕜 := R) (E := Tensor R I))
    f g hf hg

/-! ### `Tensor.ofFn`: the entries' batches over the union of their directions -/

/-- The batch of a tensor from its entries' batches: for every direction some entry stores, the
tensor of the entries' tangents in that direction. -/
def SparseBatch.stack (v : I → SparseBatch n R) : SparseBatch n (Tensor R I) :=
  let dirs := (List.finRange n).filter fun d =>
    (List.finRange nI).any fun k =>
      List.any (v (IndexType.fromFin k) : SparseRep n R) fun p => p.1 == d
  (dirs.map fun d => (d, Tensor.ofFn fun i => SparseBatch.toFun (v i) d) : SparseRep n (Tensor R I))

theorem SparseBatch.toFun_stack (v : I → SparseBatch n R) (d : Fin n) :
    letI := rclikeOfOps R
    SparseBatch.toFun (SparseBatch.stack v) d = Tensor.ofFn fun i => SparseBatch.toFun (v i) d := by
  letI := rclikeOfOps R
  show SparseRep.toFun (List.map _ (List.filter _ (List.finRange n))) d = _
  rw [SparseRep.toFun_map_dirs (X := Tensor R I) _ ((List.nodup_finRange n).filter _)]
  split_ifs with h
  · rfl
  · ext i
    rw [NumLean.Tensor.Lemmas.getElem_ofFn, NumLean.Tensor.Lemmas.getElem_zero]
    refine Eq.symm <| SparseRep.toFun_eq_zero (X := R) (v i : SparseRep n R) _ fun p hp e => h ?_
    refine List.mem_filter.2 ⟨List.mem_finRange d, ?_⟩
    refine List.any_eq_true.2 ⟨IndexType.toFin i, List.mem_finRange _, ?_⟩
    rw [IndexType.fromFin_toFin]
    exact List.any_eq_true.2 ⟨p, hp, by simp [e]⟩

set_option linter.unusedVariables false in
/-- `Tensor.ofFn fun i => f x i`: every entry's value and batch computed once (`ys`), the batch the
entries' batches stacked over their directions. -/
@[data_synth]
theorem Tensor.ofFn.arg_f.HasVecFwdFDeriv_sparse_rule :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] (f : X → I → R) {f' : I → X → XI → R × SparseBatch n R}
      (hf : ∀ i, HasVecFwdFDeriv R (SparseDir n) (fun x => f x i) (f' i)),
    HasVecFwdFDeriv R (SparseDir n) (XI := XI) (YI := SparseBatch n (Tensor R I))
      (fun x => Tensor.ofFn (fun i => f x i))
      (fun x dX =>
        let ys := Vector.ofFn fun k : Fin nI => f' (IndexType.fromFin k) x dX
        (Tensor.ofFn fun i => ys[IndexType.toFin i].1,
         SparseBatch.stack fun i => ys[IndexType.toFin i].2)) := by
  letI := rclikeOfOps R
  let := IndexType.fintype I
  intro X _ _ XI _ _ _ f f' hf
  have hv : ∀ i x dX, (f' i x dX).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  refine hasVecFwdFDeriv_from_hasFDerivAt (I := SparseDir n) (XI := XI)
    (YI := SparseBatch n (Tensor R I))
    (df := fun x => (Tensor.ofFnCLM (R := R) (Rs := Rs)).comp
      (ContinuousLinearMap.pi fun i => df i x))
    (fun x => ?_) (fun x dX => ?_) (fun x dX d => ?_)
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
  · show SparseBatch.toFun (SparseBatch.stack _) d.toFin = _
    rw [SparseBatch.toFun_stack, ContinuousLinearMap.comp_apply, Tensor.ofFnCLM_apply]
    congr 1
    funext i
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, IndexType.fromFin_toFin,
      ContinuousLinearMap.pi_apply]
    rw [hdf']
    rfl

/-! ### `for_all_fast` loops -/

set_option linter.unusedVariables false in
/-- A `for_all_fast` loop: the batch of the accumulator rides along. -/
@[data_synth]
theorem forAllInAcc.arg_initf.HasVecFwdFDeriv_sparse_rule {α : Type} [LE α] [LT α] [DecidableLT α]
    [NumLean.RcoNativeStep α] (xs : Std.Rco α) :
    letI := rclikeOfOps R
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace R X] {XI : Type} [BatchOps XI] [SMul R XI]
      [VecTangent R (SparseDir n) X XI] {A : Type} [NormedAddCommGroup A] [NormedSpace R A]
      {AI : Type} [BatchOps AI] [SMul R AI] [VecTangent R (SparseDir n) A AI]
      (init : X → A) {init' : X → XI → A × AI} (hinit : HasVecFwdFDeriv R (SparseDir n) init init')
      (f : X → A → (i : α) → i ∈ xs → A) {f' : (i : α) → i ∈ xs → X × A → XI × AI → A × AI}
      (hf : ∀ i h, HasVecFwdFDeriv R (SparseDir n) (fun xa : X × A => f xa.1 xa.2 i h) (f' i h)),
    HasVecFwdFDeriv R (SparseDir n)
      (fun x => forAllInAcc xs (init x) (fun acc i h => f x acc i h))
      (fun x dX =>
        let' (a₀, dA₀) := init' x dX
        let' (a, dA) := forAllInAcc xs (a₀, dA₀) (fun adA i h =>
          let' (a, dA) := adA
          f' i h (x, a) (dX, dA))
        (a, dA)) := by
  letI := rclikeOfOps R
  intro X _ _ XI _ _ _ A _ _ AI _ _ _ init init' hinit f f' hf
  simp only [forAllInAcc_eq_fin_foldl]
  exact Fin.foldl.arg_initf.HasVecFwdFDeriv_rule init hinit
    (fun x acc i => f x acc (NumLean.rcoNativeEntries xs)[i.1].1 (NumLean.rcoNativeEntries xs)[i.1].2)
    (fun i => hf _ _)

end NumLeanAD
