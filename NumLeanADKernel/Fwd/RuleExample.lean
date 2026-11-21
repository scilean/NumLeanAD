import NumLeanADKernel.Fwd.Examples
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# A launch as a primitive of NumLeanAD

`axpyT a x y` is the launch of `axpy` on tensors (the reference semantics), a function generic in the scalar.
`axpyT.arg_a0a1a2.HasFwdFDeriv_rule` is its `data_synth` rule: one premise per argument, and the tangent is the
tangent output of the launch of the derivative program `axpyT.fwd`. `axpyT.arg_a1a2.HasFwdFDeriv_rule` is the rule
at a constant `a`: the flags differ, so it is another derivative program (`axpyT.fwdXY`, without a tangent of `a`). With it NumLeanAD's engine differentiates a
function that calls the launch (the examples at the end).

The rule is an instance of `WKernel.Lemmas.hasFwdFDeriv_evalTensorAt`; the proposition `WKernel.Smooth` is
`axpy_smooth`, and the closedness of the active variables is evaluated.
-/

open KernelLang NumLean NumLean.Tensor NumLeanAD NumLeanADNumLeanTests

namespace NumLeanADKernel

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {n : Nat}

/-- `a x + y` by a launch of `axpy` in groups of 64. -/
def axpyT (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).evalTensorAt (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 0

/-- The tangent of `axpyT`: the tangent output of the launch of the derivative program, differentiated in `a`,
`x` and `y`. -/
def axpyT.fwd (a da : R) (x dx y dy : R^[n]) : R^[n] :=
  ((axpy 64).fwd [true] [true, true]).evalTensorAt (a, da, (n : Int), ()) (↑x, ↑dx, ↑y, ↑dy, ()) [(n + 63) / 64] 1 0

variable {X : Type} [NormedAddCommGroup X]

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
@[data_synth]
theorem axpyT.arg_a0a1a2.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (a : X → R) (x y : X → R^[n]) {a' x' y'}
      (ha : HasFwdFDeriv R a a') (hx : HasFwdFDeriv R x x') (hy : HasFwdFDeriv R y y'),
    HasFwdFDeriv R (fun w => axpyT (a w) (x w) (y w))
      (fun w dw =>
        let' (av, da) := a' w dw
        let' (xv, dxv) := x' w dw
        let' (yv, dyv) := y' w dw
        (axpyT av xv yv, axpyT.fwd av da xv dxv yv dyv)) := by
  let := rclikeOfOps R
  intro _ a x y a' x' y' ha hx hy
  have ea := fun w dw => (HasTan.of_hasFwdFDeriv ha w dw).1
  have ex := fun w dw => (HasTan.of_hasFwdFDeriv_tensor hx w dw).1
  have ey := fun w dw => (HasTan.of_hasFwdFDeriv_tensor hy w dw).1
  have hp : ∀ w dw : X, (VMap.ofMask (maskOf [true]) (axpy 64).sig.params).Rel w dw
      (fun q : X => ((a q, (n : Int), ()) : Env R _)) ((a w, (a' w dw).2, (n : Int), ()) : Env R _) :=
    fun w dw => ((VMap.Rel.id_const (Γ := []) ()).keep_const (τ := .int) (n : Int)).dual (τ := .real)
      (HasTan.of_hasFwdFDeriv ha w dw).2
  have hb : ∀ w dw : X, (VMap.ofMask (maskOf [true, true]) (axpy 64).sig.bufs).BufsRel w dw
      (fun q : X => (((AnyBuf.ofTensor (x q)).view, (AnyBuf.ofTensor (y q)).view, ()) : Bufs R _))
      (((AnyBuf.ofTensor (x w)).view, (AnyBuf.ofTensor (x' w dw).2).view, (AnyBuf.ofTensor (y w)).view,
        (AnyBuf.ofTensor (y' w dw).2).view, ()) : Bufs R _) :=
    fun w dw => ((VMap.BufsRel.nil.tensor (x := y) (HasTan.of_hasFwdFDeriv_tensor hy w dw).2).tensor (x := x)
      (HasTan.of_hasFwdFDeriv_tensor hx w dw).2)
  have h0 : HasFwdFDeriv R (fun _ : X => (0 : R^[n])) (fun _ _ => (0, 0)) :=
    hasFwdFDeriv_from_hasFDerivAt (df := fun _ => 0) (fun w => hasFDerivAt_const 0 w) (fun _ _ => rfl)
  have h := WKernel.Lemmas.hasFwdFDeriv_evalTensorAt (axpy 64) [true] [true, true] [] _ (by simp) (by kernel_rfl)
    (params := fun q : X => ((a q, (n : Int), ()) : Env R _))
    (ins := fun q : X => ((AnyBuf.ofTensor (x q), AnyBuf.ofTensor (y q), ()) : Ins R (axpy 64).sig.bufs))
    (params' := fun w dw : X => ((a w, (a' w dw).2, (n : Int), ()) : Env R _))
    (ins' := fun w dw : X => ((AnyBuf.ofTensor (x w), AnyBuf.ofTensor (x' w dw).2, AnyBuf.ofTensor (y w),
      AnyBuf.ofTensor (y' w dw).2, ()) : Ins R ((axpy 64).fwd [true] [true, true]).sig.bufs))
    hp hb [(n + 63) / 64] (fun w => axpy_smooth 64 _ _ _ [true] [true, true]) .here (.there .here) rfl h0
  refine hasFwdFDeriv_from_hasFwdFDeriv h ?_
  funext w dw
  show (axpyT (a' w dw).1 (x' w dw).1 (y' w dw).1,
    axpyT.fwd (a' w dw).1 (a' w dw).2 (x' w dw).1 (x' w dw).2 (y' w dw).1 (y' w dw).2) = _
  rw [ea, ex, ey]
  rfl

/-- The tangent of `axpyT` at a fixed `a`: the derivative program differentiated in `x` and `y` only. It has no
tangent parameter for `a`. -/
def axpyT.fwdXY (a : R) (x dx y dy : R^[n]) : R^[n] :=
  ((axpy 64).fwd [] [true, true]).evalTensorAt (a, (n : Int), ()) (↑x, ↑dx, ↑y, ↑dy, ()) [(n + 63) / 64] 1 0

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- The rule at a scalar that does not depend on the variable: another choice of what is differentiated, so
another derivative program. (A premise on a constant scalar is not one the engine can fill, as for NumLean's
`Axpy.axpy`.) -/
@[data_synth 1100]
theorem axpyT.arg_a1a2.HasFwdFDeriv_rule (a : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (x y : X → R^[n]) {x' y'}
      (hx : HasFwdFDeriv R x x') (hy : HasFwdFDeriv R y y'),
    HasFwdFDeriv R (fun w => axpyT a (x w) (y w))
      (fun w dw =>
        let' (xv, dxv) := x' w dw
        let' (yv, dyv) := y' w dw
        (axpyT a xv yv, axpyT.fwdXY a xv dxv yv dyv)) := by
  let := rclikeOfOps R
  intro _ x y x' y' hx hy
  have ex := fun w dw => (HasTan.of_hasFwdFDeriv_tensor hx w dw).1
  have ey := fun w dw => (HasTan.of_hasFwdFDeriv_tensor hy w dw).1
  have hp : ∀ w dw : X, (VMap.ofMask (maskOf []) (axpy 64).sig.params).Rel w dw
      (fun _ : X => ((a, (n : Int), ()) : Env R _)) ((a, (n : Int), ()) : Env R _) :=
    fun w dw => ((VMap.Rel.id_const (Γ := []) ()).keep_const (τ := .int) (n : Int)).keep_const (τ := .real) a
  have hb : ∀ w dw : X, (VMap.ofMask (maskOf [true, true]) (axpy 64).sig.bufs).BufsRel w dw
      (fun q : X => (((AnyBuf.ofTensor (x q)).view, (AnyBuf.ofTensor (y q)).view, ()) : Bufs R _))
      (((AnyBuf.ofTensor (x w)).view, (AnyBuf.ofTensor (x' w dw).2).view, (AnyBuf.ofTensor (y w)).view,
        (AnyBuf.ofTensor (y' w dw).2).view, ()) : Bufs R _) :=
    fun w dw => ((VMap.BufsRel.nil.tensor (x := y) (HasTan.of_hasFwdFDeriv_tensor hy w dw).2).tensor (x := x)
      (HasTan.of_hasFwdFDeriv_tensor hx w dw).2)
  have h0 : HasFwdFDeriv R (fun _ : X => (0 : R^[n])) (fun _ _ => (0, 0)) :=
    hasFwdFDeriv_from_hasFDerivAt (df := fun _ => 0) (fun w => hasFDerivAt_const 0 w) (fun _ _ => rfl)
  have h := WKernel.Lemmas.hasFwdFDeriv_evalTensorAt (axpy 64) [] [true, true] [] _ (by simp) (by kernel_rfl)
    (params := fun _ : X => ((a, (n : Int), ()) : Env R _))
    (ins := fun q : X => ((AnyBuf.ofTensor (x q), AnyBuf.ofTensor (y q), ()) : Ins R (axpy 64).sig.bufs))
    (params' := fun _ _ : X => ((a, (n : Int), ()) : Env R _))
    (ins' := fun w dw : X => ((AnyBuf.ofTensor (x w), AnyBuf.ofTensor (x' w dw).2, AnyBuf.ofTensor (y w),
      AnyBuf.ofTensor (y' w dw).2, ()) : Ins R ((axpy 64).fwd [] [true, true]).sig.bufs))
    hp hb [(n + 63) / 64] (fun w => axpy_smooth 64 _ _ _ [] [true, true]) .here (.there .here) rfl h0
  refine hasFwdFDeriv_from_hasFwdFDeriv h ?_
  funext w dw
  show (axpyT a (x' w dw).1 (y' w dw).1, axpyT.fwdXY a (x' w dw).1 (x' w dw).2 (y' w dw).1 (y' w dw).2) = _
  rw [ex, ey]
  rfl

/-! ### The engine on functions that call the launch -/

variable (a : R) (y : R^[n])

/--
info: fun x x' =>
  let y₁ := axpyT a x y;
  let y₂ := axpyT.fwdXY a x x' y 0;
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => axpyT a x y) f' := ⟨_, by data_synth_trace⟩

-- the launch inside a bigger function: `+` before it and `dot` after it
/--
info: fun x x' =>
  let y₁ := x + x;
  let y₂ := x' + x';
  let y₁_1 := axpyT a y₁ y;
  let y₂ := axpyT.fwdXY a y₁ y₂ y 0;
  let y₁ := y₁_1.dot x;
  let y₂ := y₁_1.dot x' + y₂.dot x;
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => (axpyT a (x + x) y).dot x) f' := ⟨_, by data_synth_trace⟩

end NumLeanADKernel
