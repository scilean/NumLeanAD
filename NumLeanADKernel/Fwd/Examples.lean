/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Basic
import NumLeanADKernel.Fwd.Tensor
import NumLeanADKernel.Fwd.Staged
import NumLean.Kernel.Lib.Gemm.RegB

/-!
# Forward mode of work-group programs: examples

* the derivative programs of `axpy` and `groupDot`, as OpenCL C;
* `Kernel.Smooth` discharged by walking the program (`axpy`, `groupDot`: no operation that may fail to have a
  derivative; `gemmTiled` with the derivative rule of `fma`), by a check for the flags (`shade`: a comparison of
  values that are not differentiated), and reduced to conditions on the inputs (`rsqrt`: a square root and a
  division); what is not differentiated asks for nothing (`rsqrt_smooth_inactive`, `gate_smooth`);
* `axpy_hasDerivAt`: the theorem of forward mode at a concrete program and a concrete choice of what is
  differentiated; `axpy_hasFwdFDeriv`: the same on tensors, in the form of NumLeanAD (`HasFwdFDeriv`);
* the derivative programs run at `Float64` against the exact derivatives.
-/

open NumLean NumLean.KernelLang NumLean.Tensor

namespace NumLeanADKernel

/-! ### The derivative programs -/

/-- `z = a x + y` differentiated in `a` and in `x`: the parameters are `(a, da, n)`, the buffers `[x, dx, y]` and
the outputs `[z, dz]`. -/
def axpyFwd (l : Nat) : Kernel := (axpy l).fwd (params := [true]) (bufs := [true])

example (l : Nat) : (axpyFwd l).sig.params = [.real, .real, .int] := rfl
example (l : Nat) : (axpyFwd l).sig.bufs = [.real, .real, .real] := rfl
example (l : Nat) : (axpyFwd l).sig.outs = [.real, .real] := rfl

/-- The dot product of a group differentiated in both vectors: the shared array has a tangent array, and the
barrier is where it was. -/
def groupDotFwd (l : Nat) : Kernel := (groupDot l).fwd (bufs := [true, true])

example (l : Nat) : (groupDotFwd l).sig.bufs = [.real, .real, .real, .real] := rfl
example (l : Nat) : (groupDotFwd l).shared = [.real, .real] := rfl
example (l : Nat) : (groupDotFwd l).sharedSizes = [l, l] := rfl

/-! ### The proposition, discharged -/

attribute [local instance] nnfOfOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ToReal R] [LawfulROps R] in
/-- `axpy` has no operation that may fail to have a derivative: it is smooth at every input. -/
theorem axpy_smooth (l : Nat) (params : Env R (axpy l).sig.params) (bufs : Bufs R (axpy l).sig.bufs)
    (gdims : List Nat) (pa ba : List Bool) : (axpy l).Smooth params bufs gdims pa ba :=
  Kernel.Lemmas.smooth_of_smoothFree _ [] (by kernel_smooth_free) _ _ _ pa ba

omit [ToReal R] [LawfulROps R] in
theorem groupDot_smooth (l : Nat) (params : Env R (groupDot l).sig.params) (bufs : Bufs R (groupDot l).sig.bufs)
    (gdims : List Nat) (pa ba : List Bool) : (groupDot l).Smooth params bufs gdims pa ba :=
  Kernel.Lemmas.smooth_of_smoothFree _ [] (by kernel_smooth_free) _ _ _ pa ba

/-- `z = x / sqrt(x x + eps)`: a square root and a division. -/
def rsqrt (l : Nat) : Kernel := kernel% (eps : real) (n : int) [x] -> [z] items l =>
  if gid * ↑(l) + lid < n then
    z[gid * ↑(l) + lid] := x[gid * ↑(l) + lid] / sqrt(x[gid * ↑(l) + lid] * x[gid * ↑(l) + lid] + eps)

derive_steps rsqrt

/-- Differentiated in `x`, the proposition of `rsqrt` is two conditions on the inputs, at every work item that
stores: the argument of the square root is not zero, and the divisor is not zero. Both hold when `eps` is
positive. -/
theorem rsqrt_smooth (l : Nat) (eps : R) (n : Int) (x : BufView R .real) (gdims : List Nat) (heps : 0 < eps)
    (rules : List PrimRule := []) (acts : Nat → Bool := (rsqrt l).activity [] [true] rules) :
    (rsqrt l).Smooth (eps, n, ()) (x, ()) gdims [] [true] rules acts := by
  intro g _
  refine ⟨fun lid => ?_, trivial⟩
  simp only [Stmt.Smooth, Expr.Smooth, Expr.loadN, RUn.SmoothAt, RBin.SmoothAt, true_and, and_true, implies_true]
  intro _
  have h : 0 < toReal (x.read ((g : Int) * (l : Int) + (lid.val : Int)) *
      x.read ((g : Int) * (l : Int) + (lid.val : Int)) + eps) := by
    rw [LawfulRCOps.toReal_add (K := R), LawfulROps.toReal_mul]
    have he : 0 < toReal eps := by
      have := (Lemmas.lt_iff_toReal 0 eps).mp heps
      rwa [Lemmas.toReal_zero] at this
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) he
  exact ⟨fun _ => NumLeanAD.Scalar.ne_zero_of_toReal_pos h, fun _ => NumLeanAD.Scalar.ne_zero_of_toReal_pos (by
    show 0 < toReal (ROps.sqrt _)
    rw [LawfulROps.toReal_sqrt]
    exact Real.sqrt_pos.mpr h)⟩

omit [ToReal R] [LawfulROps R] in
/-- **What is not differentiated asks for nothing.** With no flag, the same program is smooth at every input,
`eps = 0` and `x = 0` included: its operands are not active, so the square root and the division are constant
near the point. -/
theorem rsqrt_smooth_inactive (l : Nat) (eps : R) (n : Int) (x : BufView R .real) (gdims : List Nat) :
    (rsqrt l).Smooth (eps, n, ()) (x, ()) gdims := by
  intro g _
  refine ⟨fun lid => ?_, trivial⟩
  simp only [Stmt.Smooth, Expr.Smooth, Expr.loadN, RUn.SmoothAt, RBin.SmoothAt, true_and, and_true, implies_true]
  exact fun _ => ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩

/-- `z = x` or `2 x`, by a comparison of a parameter with a constant. -/
def gate (l : Nat) : Kernel := kernel% (h : real) (n : int) [x] -> [z] items l =>
  if gid * ↑(l) + lid < n then
    z[gid * ↑(l) + lid] := select(h < 0.5, x[gid * ↑(l) + lid], 2.0 * x[gid * ↑(l) + lid])

omit [ToReal R] [LawfulROps R] in
/-- **A comparison of values that are not differentiated is free**: differentiated in `x`, the program is smooth
for every `h`, the threshold `h = 0.5` included. (Differentiated in `h`, it would ask for `h ≠ 0.5`.) -/
theorem gate_smooth (l : Nat) (h : R) (n : Int) (x : BufView R .real) (gdims : List Nat) :
    (gate l).Smooth (h, n, ()) (x, ()) gdims [] [true] := by
  intro g _
  refine ⟨fun lid => ?_, trivial⟩
  simp only [Stmt.Smooth, Expr.Smooth, Expr.loadN, RBin.SmoothAt, true_and, and_true, implies_true]
  exact fun _ hact => (Bool.false_ne_true hact).elim

/-- Geometry, a weight chosen by a comparison of the geometry, and a weighted sum. -/
def shade (l : Nat) : Kernel := kernel% (h : real) (n : int) [x] -> [z] items l =>
  let s := real((gid * ↑(l) + lid)) * h - 1.0
  let w := select(s < 0.0, 2.0, 3.0)
  let mut acc : real := 0
  acc := acc + w * x[gid * ↑(l) + lid]
  if gid * ↑(l) + lid < n then
    z[gid * ↑(l) + lid] := acc

-- The active private variables, by the number of variables in scope at the declaration (`s` is 1, `w` is 2,
-- `acc` is 3). Differentiated in `x`: only `acc`. Differentiated in `h` too: `s` and `acc`; `w` is not, it is
-- constant near a point where `s ≠ 0`.
/-- info: ([false, false, false, true], [false, true, false, true]) -/
#guard_msgs in
#eval ((List.range 4).map ((shade 8).activity [] [true] []), (List.range 4).map ((shade 8).activity [true] [true] []))

/-- The choice of the analysis is closed: nothing active is assigned to a variable without a tangent. -/
example (l : Nat) : (shade l).Closed [] [true] = true := by kernel_rfl
example (ts : Nat) : (gemmTiled ts).Closed [] [true, true] fwd_rules% = true := by kernel_rfl

omit [ToReal R] [LawfulROps R] in
/-- **Differentiated in `x`, `shade` is smooth at every input**: the comparison `s < 0` is of values that are
not differentiated, so nothing is asked of it (not `s ≠ 0`). The check for the flags is evaluated. -/
theorem shade_smooth (l : Nat) (h : R) (n : Int) (x : BufView R .real) (gdims : List Nat) :
    (shade l).Smooth (h, n, ()) (x, ()) gdims [] [true] :=
  Kernel.Lemmas.smooth_of_smoothCheck _ [] [true] [] _ (by kernel_rfl) _ _ _

/-- Differentiated in `h` the check fails: the comparison is of an active value, and `Smooth` asks for
`s ≠ 0` at every work item. -/
example : (shade 8).smoothCheck [true] [true] = false := by kernel_rfl

omit [ToReal R] [LawfulROps R] in
/-- **The tiled matrix product is smooth at every input**, with the rule of `fma`: its only real operation is the
fused multiply-add, and the proposition of the rule (the primitive `fma` of the program is the fused multiply-add)
is `rfl`. -/
theorem gemmTiled_smooth (ts : Nat) (params : Env R (gemmTiled ts).sig.params)
    (bufs : Bufs R (gemmTiled ts).sig.bufs) (gdims : List Nat) (pa ba : List Bool) :
    (gemmTiled ts).Smooth params bufs gdims pa ba fwd_rules% :=
  Kernel.Lemmas.smooth_of_smoothFree _ fwd_rules% (by kernel_smooth_free) _ _ _ pa ba

/-- The registered rules, and the proof that they are right. -/
example : fwd_rules% = [fmaRule, tanhRule] := rfl
example : ∀ r ∈ fwd_rules%, r.Correct := fwd_rules_correct%

/-! ### The theorem at a program -/

/-- **The derivative of `axpy` in `a`.** The entry `j` of the output of the launch, as a function of `a`, has the
derivative that the launch of the derivative program stores in its tangent output (the output number `1`), when it
is given the tangent `1` for `a`. -/
theorem axpy_hasDerivAt (l m : Nat) (n : Int) (x y : BufView R .real) (gdims : List Nat) (init : Nat → R) (a : R)
    (j : Nat) :
    HasDerivAt (fun a => Stores.run m ((axpy l).outStores (a, n, ()) (x, y, ()) gdims 0) init j)
      (Stores.run m (((axpy l).fwd (params := [true])).outStores (a, 1, n, ()) (x, y, ()) gdims 1) (fun _ => 0) j)
      a := by
  have hp : (VMap.ofMask (maskOf [true]) (axpy l).sig.params).Rel a (1 : R) (fun a : R => ((a, n, ()) : Env R _))
      ((a, 1, n, ()) : Env R _) :=
    ((VMap.Rel.id_const (Γ := []) ()).keep_const (τ := .int) n).dual (τ := .real) (HasTan.self a 1)
  have hb : (VMap.ofMask (maskOf []) (axpy l).sig.bufs).BufsRel a (1 : R) (fun _ : R => ((x, y, ()) : Bufs R _))
      ((x, y, ()) : Bufs R _) :=
    ((VMap.BufsRel.nil (p₀ := a) (dp := (1 : R))).keep_const y).keep_const x
  exact (Kernel.Lemmas.fwd_run (axpy l) [true] [] [] _ (by simp) rfl hp hb gdims (axpy_smooth l _ _ gdims [true] []) .here (.there .here) rfl m
    (fun _ => init) (fun _ => 0) (fun _ => HasTan.const _) j).2.hasDerivAt

/-- **`axpy` on tensors, in NumLeanAD's form.** The launch as a function of the tensor `x` has the forward
derivative whose tangent is the tangent output (the output number `1`) of the launch of the derivative program on
`(x, dx, y)`. -/
theorem axpy_hasFwdFDeriv (l n : Nat) (a : R) (N : Int) (y init : R^[n]) (gdims : List Nat) :
    letI := NumLeanAD.rclikeOfOps R
    NumLeanAD.HasFwdFDeriv R
      (fun x : R^[n] => (axpy l).evalTensorAt (a, N, ()) (↑x, ↑y, ()) gdims 0 init)
      (fun x dx => ((axpy l).evalTensorAt (a, N, ()) (↑x, ↑y, ()) gdims 0 init,
        ((axpy l).fwd (bufs := [true])).evalTensorAt (a, N, ()) (↑x, ↑dx, ↑y, ()) gdims 1 0)) := by
  let := NumLeanAD.rclikeOfOps R
  have key : ∀ x : R^[n], ∃ F' : R^[n] →L[R] R^[n],
      HasFDerivAt (fun x : R^[n] => (axpy l).evalTensorAt (a, N, ()) (↑x, ↑y, ()) gdims 0 init) F' x ∧
      ∀ dx, F' dx = ((axpy l).fwd (bufs := [true])).evalTensorAt (a, N, ()) (↑x, ↑dx, ↑y, ()) gdims 1 0 :=
    by
    intro x
    have hp : ∀ dp : R^[n], (VMap.ofMask (maskOf []) (axpy l).sig.params).Rel x dp
        (fun _ : R^[n] => ((a, N, ()) : Env R _)) ((a, N, ()) : Env R _) :=
      fun _ => ((VMap.Rel.id_const (Γ := []) ()).keep_const (τ := .int) N).keep_const (τ := .real) a
    have hb : ∀ dp : R^[n], (VMap.ofMask (maskOf [true]) (axpy l).sig.bufs).BufsRel x dp
        (fun q : R^[n] => (((AnyBuf.ofTensor q).view, (AnyBuf.ofTensor y).view, ()) : Bufs R _))
        (((AnyBuf.ofTensor x).view, (AnyBuf.ofTensor dp).view, (AnyBuf.ofTensor y).view, ()) : Bufs R _) :=
      fun dp => (VMap.BufsRel.nil.keep_const (AnyBuf.ofTensor y).view).tensor (x := fun q : R^[n] => q) fun i =>
        ⟨NumLeanAD.Tensor.getElemCLM i, NumLeanAD.Tensor.hasFDerivAt_getElem i x,
          NumLeanAD.Tensor.getElemCLM_apply i dp⟩
    obtain ⟨F', h1, h2⟩ := Kernel.Lemmas.hasFDerivAt_outputs (axpy l) [] [true] [] _ (by simp) (by kernel_rfl)
      hp hb gdims (axpy_smooth l _ _ gdims [] [true]) .here (.there .here) rfl (fun _ => init) (fun _ => 0)
      (fun _ i => by
        rw [show (0 : R^[n])[i] = 0 from Tensor.Lemmas.getElem_zero i]
        exact HasTan.const _)
    refine ⟨F', ?_, fun dx => ?_⟩
    · have e : (fun x : R^[n] => (axpy l).evalTensorAt (a, N, ()) (↑x, ↑y, ()) gdims 0 init) = _ :=
        funext fun q => Kernel.Lemmas.evalTensorAt_eq (axpy l) ((a, N, ()) : Env R (axpy l).sig.params)
          ((AnyBuf.ofTensor q, AnyBuf.ofTensor y, ()) : Ins R (axpy l).sig.bufs) gdims 0 init
      rw [e]
      exact h1
    · rw [h2 dx]
      exact (Kernel.Lemmas.evalTensorAt_eq ((axpy l).fwd (bufs := [true]))
        ((a, N, ()) : Env R ((axpy l).fwd (bufs := [true])).sig.params)
        ((AnyBuf.ofTensor x, AnyBuf.ofTensor dx, AnyBuf.ofTensor y, ()) :
          Ins R ((axpy l).fwd (bufs := [true])).sig.bufs) gdims 1 (0 : R^[n])).symm
  exact NumLeanAD.hasFwdFDeriv_from_hasFDerivAt (df := fun x => Classical.choose (key x))
    (fun x => (Classical.choose_spec (key x)).1) fun x dx => by rw [(Classical.choose_spec (key x)).2 dx]

/-! ### The derivative programs at `Float64`

The derivative program is an ordinary work-group program, so it runs in every model. Here on the host, against
the exact derivative. -/

/-- The inputs `x = (0.5, -1, 2, 3)`. -/
def xs : BufView Float64 .real := { size := 4, get := fun j => #[0.5, -1.0, 2.0, 3.0].getD j 0 }

/-- The inputs `y = (1, 2, 3, 4)`. -/
def ys : BufView Float64 .real := { size := 4, get := fun j => #[1.0, 2.0, 3.0, 4.0].getD j 0 }

/-- The tangents `c` of every element. -/
def tangents (c : Float64) : BufView Float64 .real := { size := 4, get := fun _ => c }

/-- The tangent output of `rsqrt` differentiated in `x`, in the direction `dx = (1, 1, 1, 1)`. -/
def rsqrtTangent : List (Int × Float64) :=
  ((rsqrt 4).fwd (bufs := [true])).outStores ((0.25 : Float64), (4 : Int), ()) (xs, tangents 1, ()) [1] 1

/-- info: [(0, 0.707107), (1, 0.178885), (2, 0.028534), (3, 0.008886)] -/
#guard_msgs in
#eval rsqrtTangent

-- the exact derivative `eps / (x x + eps)^(3/2)`
/-- info: #[0.707107, 0.178885, 0.028534, 0.008886] -/
#guard_msgs in
#eval (#[0.5, -1.0, 2.0, 3.0] : Array Float).map fun x => 0.25 / ((x * x + 0.25) * Float.sqrt (x * x + 0.25))

-- `groupDot` differentiated in both vectors, in the direction `dx = 1`, `dy = 0.5`: the value `x · y = 16.5` and
-- the tangent `dx · y + x · dy = 10 + 2.25`
/-- info: ([(0, 16.500000)], [(0, 12.250000)]) -/
#guard_msgs in
#eval
  let k := (groupDot 4).fwd (bufs := [true, true])
  let ins : Bufs Float64 k.sig.bufs := (xs, tangents 1, ys, tangents 0.5, ())
  (k.outStores (R := Float64) ((4 : Int), ()) ins [1] 0, k.outStores (R := Float64) ((4 : Int), ()) ins [1] 1)

/-- A `2 x 2` matrix, row-major. -/
def mat2 (a b c d : Float64) : BufView Float64 .real := { size := 4, get := fun j => #[a, b, c, d].getD j 0 }

-- the tiled matrix product differentiated in `A` and `B`, with the rule of `fma`: `C = A B = (19, 22; 43, 50)`,
-- and in the direction `dA = 1`, `dB = 0` the tangent `dC = dA B = (12, 14; 12, 14)`
/-- info: ([(0, 19.000000), (1, 22.000000), (2, 43.000000), (3, 50.000000)],
 [(0, 12.000000), (1, 14.000000), (2, 12.000000), (3, 14.000000)]) -/
#guard_msgs in
#eval
  let k := (gemmTiled 2).fwd (bufs := [true, true]) (rules := fwd_rules%)
  let ins : Bufs Float64 k.sig.bufs := (mat2 1 2 3 4, mat2 1 1 1 1, mat2 5 6 7 8, mat2 0 0 0 0, ())
  let ps : Env Float64 k.sig.params := ((2 : Int), (2 : Int), (2 : Int), ())
  (k.outStores (R := Float64) ps ins [1, 1] 0, k.outStores (R := Float64) ps ins [1, 1] 1)

/-! ### The register-blocked matrix product

`gemmRegB wy wx gm gn kv v al`: NumLean's register-blocked product of a batch (the launch of `Ops.gemmNewByBlocks` on a
device, `alpha` in the kernel): small matrices as private variables, vector loads, staged loops and the fused
multiply-add. Its parameters are `I`, `J`, `K`, `GY` (rows of groups per batch element) and `alpha`. With
symbolic sizes its staged loops have a symbolic number of statements; the two walking tactics go through them by
the lemmas of `Fwd/Staged.lean`, and the active variables are given (`fun _ => true`: all of them), since the
analysis cannot run on a program with symbolic sizes. At fixed sizes everything is evaluated. -/

omit [ToReal R] [LawfulROps R] in
/-- **The register-blocked product is smooth at every input, for every shape of the group, of the entries of a
work item, every vector width and both forms of the loads**, and the choice "every variable is active" is closed:
the theorems of forward mode apply to it. -/
theorem gemmRegB_smooth (wy wx gm gn kv v : Nat) (al : Bool)
    (params : Env R (gemmRegB wy wx gm gn kv v al).sig.params) (bufs : Bufs R (gemmRegB wy wx gm gn kv v al).sig.bufs)
    (gdims : List Nat) (pa ba : List Bool) :
    (gemmRegB wy wx gm gn kv v al).Smooth params bufs gdims pa ba fwd_rules% (fun _ => true) :=
  Kernel.Lemmas.smooth_of_smoothFree _ fwd_rules% (by kernel_smooth_free) _ _ _ pa ba _

example (wy wx gm gn kv v : Nat) (al : Bool) :
    (gemmRegB wy wx gm gn kv v al).Closed [] [true, true] fwd_rules% (fun _ => true) = true := by
  kernel_closed

/-- The register-blocked product with a `2 x 2` group and vectors of 2, loads element by element where needed
(`al := false`); one product is a batch of one (`GY` the number of rows of groups of the launch). -/
def gemmRegB22 : Kernel := gemmRegB 2 2 1 1 2 (al := false)

example : gemmRegB22.SmoothFree fwd_rules% := by unfold gemmRegB22; kernel_smooth_free
example : gemmRegB22.Closed [] [true, true] fwd_rules% = true := by kernel_rfl

-- a batch of one (`GY = 1` row of groups on a grid of `1 x 1` groups) and `alpha = 1`; differentiated in `A` and
-- `B`: `dA = 1`, `dB = 0` gives `dC = dA B`; differentiated in `B` only with `dB` the identity gives `dC = A`
/-- info: ([(0, 12.000000), (1, 14.000000), (2, 12.000000), (3, 14.000000)],
 [(0, 1.000000), (1, 2.000000), (2, 3.000000), (3, 4.000000)]) -/
#guard_msgs in
#eval
  let ps : Env Float64 gemmRegB22.sig.params := ((2 : Int), (2 : Int), (2 : Int), (1 : Int), (1 : Float64), ())
  let k := gemmRegB22.fwd (bufs := [true, true]) (rules := fwd_rules%)
  let ins : Bufs Float64 k.sig.bufs := (mat2 1 2 3 4, mat2 1 1 1 1, mat2 5 6 7 8, mat2 0 0 0 0, ())
  let kB := gemmRegB22.fwd (bufs := [false, true]) (rules := fwd_rules%)
  let insB : Bufs Float64 kB.sig.bufs := (mat2 1 2 3 4, mat2 5 6 7 8, mat2 1 0 0 1, ())
  (k.outStores (R := Float64) ps ins [1, 1] 1, kB.outStores (R := Float64) ps insB [1, 1] 1)

end NumLeanADKernel
