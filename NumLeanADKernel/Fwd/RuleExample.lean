import NumLeanADKernel.Fwd.Examples
import NumLeanADKernel.Fwd.Launch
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

/-! ### The launch itself: `WKernel.run`

The same on the launch of every backend, `WKernel.run` over `[WKernelOps R]`. A launch takes its proof of
independence: `axpy_independent` for the program, and from it `WKernel.Lemmas.fwd_independentAll` for the
derivative program, for every input and in every model. So the forward derivative is a function (`axpyR.fwd`,
one launch that returns the value and the tangent) and the rule is an ordinary rule of the engine. -/

section Run

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R] [LawfulROps R] [TensorRingOps Rs R]
  [LawfulTensorRingOps Rs R] in
/-- The stores of a group of `axpy` to the output: at most one per work item, at its own index. -/
theorem axpy_outKeys (l : Nat) (params : Env R (axpy l).sig.params) (bufs : Bufs R (axpy l).sig.bufs)
    (gdims : List Nat) (g : Nat) :
    ∃ (c : Fin l → Bool) (v : Fin l → R),
      ((axpy l).evalGroup params bufs gdims g).filterMap (Write.realAt 0) =
        (List.finRange l).flatMap fun lid : Fin l => bif c lid then [(((g * l + lid.val : Nat) : Int), v lid)] else [] := by
  obtain ⟨K, E, hs⟩ : ∃ K E, axpy.step0 l = Stmt.ite K (Stmt.store Var.here Expr.gid E) Stmt.skip := ⟨_, _, rfl⟩
  have h0 : (axpy l).evalGroup params bufs gdims g =
      ([] : List (Write R (axpy l).sig.outs)) ++ (List.finRange l).flatMap fun lid =>
        Write.toOuts (S := (axpy l).asig) ((axpy.step0 l).writes
          (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g () (axpy l).initState.sh lid.val)
          ((axpy l).initState (R := R)).pv[lid]) :=
    WStmt.Lemmas.out_eval_step (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g (axpy.step0 l) ()
      (axpy l).initState
  refine ⟨fun lid => K.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid],
    fun lid => E.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid], ?_⟩
  rw [h0, List.nil_append, List.filterMap_flatMap]
  congr 1
  funext lid
  rw [hs]
  show List.filterMap (Write.realAt 0) (Write.toOuts (S := (axpy l).asig) (shared := [])
      (bif K.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid] then
        [{ target := Var.here, idx := ((g * l + lid.val : Nat) : Int), val := E.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid] }]
      else [])) =
    bif K.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid] then
      [(((g * l + lid.val : Nat) : Int), E.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid])]
    else []
  cases K.eval (wctx (S := (axpy l).asig) l ((axpy l).gparams params gdims g) bufs g ()
      (axpy l).initState.sh lid.val) ((axpy l).initState (R := R)).pv[lid] <;> rfl

omit [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R] [LawfulROps R] [TensorRingOps Rs R]
  [LawfulTensorRingOps Rs R] in
/-- **The launch of `axpy` is independent**, for every input, group size, grid and output size. -/
theorem axpy_independent (l : Nat) (params : Env R (axpy l).sig.params) (bufs : Bufs R (axpy l).sig.bufs)
    (gdims : List Nat) (m : Nat) : (axpy l).Independent params bufs gdims m := by
  refine ⟨fun g _ => WStmt.Lemmas.raceFree_of_allSteps (S := (axpy l).asig) (axpy l).lsize
    ((axpy l).gparams params gdims g) bufs g (axpy l).body ?_ () (axpy l).initState, ?_⟩
  · show WStmt.AllSteps _ ((WStmt.step (axpy.step0 l)).seq WStmt.skip)
    exact ⟨WStmt.Lemmas.stepSafe_of_noShared _ _ _ _ _ rfl, trivial⟩
  · unfold WKernel.outStores WKernel.stores
    rw [List.filterMap_flatMap]
    choose c v hcv using fun g => axpy_outKeys l params bufs gdims g
    rw [show (fun g => ((axpy l).evalGroup params bufs gdims g).filterMap (Write.realAt 0)) = _ from funext hcv,
      Lemmas.flatMap_flatMap_product]
    rw [show (fun p : Nat × Fin l => bif c p.1 p.2 then [(((p.1 * l + p.2.val : Nat) : Int), v p.1 p.2)] else []) =
      fun p => if c p.1 p.2 = true then [(((p.1 * l + p.2.val : Nat) : Int), v p.1 p.2)] else [] from
        funext fun p => by cases c p.1 p.2 <;> rfl]
    refine Stores.Lemmas.independent_flatMap_ite _ (List.nodup_range.product (List.nodup_finRange l)) _ _ _
      (fun p _ q _ _ _ h => ?_)
    have h' : p.1 * l + p.2.val = q.1 * l + q.2.val := by exact_mod_cast h
    have hlt1 := p.2.isLt
    have hlt2 := q.2.isLt
    have e2 : p.2.val = q.2.val := by
      have h1 : (p.1 * l + p.2.val) % l = p.2.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
      have h2 : (q.1 * l + q.2.val) % l = q.2.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      rw [← h1, ← h2, h']
    have e1 : p.1 = q.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l) (by omega)
    exact Prod.ext e1 (Fin.ext e2)

variable [WKernelOps R]

/-- `a x + y` by a launch of `axpy` in groups of 64, on the tensors of any backend. -/
def axpyR (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

/-- The derivative program of `axpy` in `x` and `y`: two outputs, the value and the tangent. (`axpy` has no
private variable of reals, so no variable is active.) -/
def axpyR.fwdKernel : WKernel :=
  (axpy 64).fwd [] [true, true] [] (fun _ => false)

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] [WKernelOps R] in
/-- **The launch of the derivative program is independent**, for every input and in every model: from the
independence of `axpy`, by `WKernel.Lemmas.fwd_independentAll`. -/
theorem axpyR.fwdKernel_independent (a : R) (x dx y dy : R^[n]) :
    axpyR.fwdKernel.IndependentAll (R := R) ((a, (n : Int), ()) : Env R axpyR.fwdKernel.sig.params)
      (Ins.views _ ((AnyBuf.ofTensor x, AnyBuf.ofTensor dx, AnyBuf.ofTensor y, AnyBuf.ofTensor dy, ()) :
        Ins R axpyR.fwdKernel.sig.bufs)) [(n + 63) / 64] [n, n] := by
  have hp : (VMap.ofMask (maskOf []) (axpy 64).sig.params).PrimEq (R := R) ((a, (n : Int), ()) : Env R _)
      ((a, (n : Int), ()) : Env R _) :=
    ((VMap.PrimEq.id (Γ := []) ()).keep (τ := .int) (n : Int)).keep (τ := .real) a
  have hb : (VMap.ofMask (maskOf [true, true]) (axpy 64).sig.bufs).BufsSh (R := R)
      (((AnyBuf.ofTensor x).view, (AnyBuf.ofTensor y).view, ()) : Bufs R _)
      (((AnyBuf.ofTensor x).view, (AnyBuf.ofTensor dx).view, (AnyBuf.ofTensor y).view, (AnyBuf.ofTensor dy).view,
        ()) : Bufs R _) :=
    (VMap.BufsSh.nil.dual (AnyBuf.ofTensor y).view (AnyBuf.ofTensor dy).view rfl).dual
      (AnyBuf.ofTensor x).view (AnyBuf.ofTensor dx).view rfl
  have hI := axpy_independent (R := R) 64 ((a, (n : Int), ()) : Env R _)
    (((AnyBuf.ofTensor x).view, (AnyBuf.ofTensor y).view, ()) : Bufs R _) [(n + 63) / 64] n
  exact WKernel.Lemmas.fwd_independentAll (axpy 64) [] [true, true] [] (fun _ => false) hp hb [(n + 63) / 64] .here
    rfl (.there .here) rfl n hI

/-- The forward derivative of `axpyR` in `x` and `y`: **one launch** of the derivative program, on the tensors of
any backend, that returns the value and the tangent. -/
def axpyR.fwd (a : R) (x dx y dy : R^[n]) : R^[n] × R^[n] :=
  let r := axpyR.fwdKernel.runAll ((a, (n : Int), ()) : Env R axpyR.fwdKernel.sig.params)
    ((AnyBuf.ofTensor x, AnyBuf.ofTensor dx, AnyBuf.ofTensor y, AnyBuf.ofTensor dy, ()) :
      Ins R axpyR.fwdKernel.sig.bufs)
    [(n + 63) / 64] (ms := [n, n]) ((0 : R^[n]), (0 : R^[n]), ()) (axpyR.fwdKernel_independent a x dx y dy)
  (r.1, r.2.1)

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- **The rule of the launch `axpyR`** in `x` and `y`: the forward derivative is one launch of the derivative
program. On a device it is one device launch. -/
@[data_synth 1100]
theorem axpyR.arg_a1a2.HasFwdFDeriv_rule (a : R) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (x y : X → R^[n]) {x' y'}
      (hx : HasFwdFDeriv R x x') (hy : HasFwdFDeriv R y y'),
    HasFwdFDeriv R (fun w => axpyR a (x w) (y w))
      (fun w dw =>
        let' (xv, dxv) := x' w dw
        let' (yv, dyv) := y' w dw
        axpyR.fwd a xv dxv yv dyv) := by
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
  have hs := fun w : X => WKernel.Lemmas.smooth_of_smoothFree (R := R) (axpy 64) [] (by kernel_smooth_free)
    ((a, (n : Int), ()) : Env R _) (((AnyBuf.ofTensor (x w)).view, (AnyBuf.ofTensor (y w)).view, ()) : Bufs R _)
    [(n + 63) / 64] [] [true, true] (fun _ => false)
  have h0 : HasFwdFDeriv R (fun _ : X => (0 : R^[n])) (fun _ _ => (0, 0)) :=
    hasFwdFDeriv_from_hasFDerivAt (df := fun _ => 0) (fun w => hasFDerivAt_const 0 w) (fun _ _ => rfl)
  have h := WKernel.Lemmas.hasFwdFDeriv_run (axpy 64) [] [true, true] [] (fun _ => false) (by simp) (by kernel_rfl)
    (params := fun _ : X => ((a, (n : Int), ()) : Env R _))
    (ins := fun q : X => ((AnyBuf.ofTensor (x q), AnyBuf.ofTensor (y q), ()) : Ins R (axpy 64).sig.bufs))
    (params' := fun _ _ : X => ((a, (n : Int), ()) : Env R _))
    (ins' := fun w dw : X => ((AnyBuf.ofTensor (x w), AnyBuf.ofTensor (x' w dw).2, AnyBuf.ofTensor (y w),
      AnyBuf.ofTensor (y' w dw).2, ()) : Ins R ((axpy 64).fwd [] [true, true] [] (fun _ => false)).sig.bufs))
    hp hb [(n + 63) / 64] hs .here rfl (.there .here) rfl h0
    (fun w => axpy_independent (R := R) 64 _ _ _ n)
    (fun w dw => axpyR.fwdKernel_independent a (x w) (x' w dw).2 (y w) (y' w dw).2)
  refine hasFwdFDeriv_from_hasFwdFDeriv h ?_
  funext w dw
  show axpyR.fwd a (x' w dw).1 (x' w dw).2 (y' w dw).1 (y' w dw).2 = _
  rw [ex, ey]
  rfl

end Run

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

-- the launch of every backend: the forward derivative is one launch of the derivative program
/--
info: fun x x' =>
  let y := axpyR.fwd a x x' y 0;
  y
-/
#guard_msgs in
example [WKernelOps R] : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => axpyR a x y) f' := ⟨_, by data_synth_trace⟩

-- one launch at `Float64` (the interpreter): the value and the tangent of `2 x + y` in the direction `dx`
/-- info: ([102.000000,104.000000,106.000000], [20.000000,40.000000,60.000000]) -/
#guard_msgs in
#eval axpyR.fwd (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])
  (⊞ i => (10 * (i.val.toFloat + 1) : Float) : Float64^[3]) (⊞ _ => (100 : Float) : Float64^[3]) 0

end NumLeanADKernel
