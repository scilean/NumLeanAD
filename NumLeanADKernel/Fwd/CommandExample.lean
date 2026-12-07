/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADKernel.Fwd.Command
import NumLeanADKernel.Fwd.RuleExample
import NumLean.Kernel.Lib.Reduce.Run
import NumLean.Kernel.Lib.Reduce.LanesLemmas
import NumLean.Kernel.IR.Axes
import NumLean.Kernel.Lib.GemmLemmas

/-!
# `kernel_fwd` end to end

`axpyL a x y` is one launch of the work-group program `axpy`, on the tensors of any backend, with the scalar in
NumLean's bundled form (`[RealModelOps R Rs]`). `kernel_fwd axpyL in x y` makes it a primitive of NumLeanAD:

* the generated rule is pinned, and the engine applies it inside a bigger function;
* `autodiff energy in x` differentiates a function that calls the launch: `energy.fwdDeriv` is a program with
  **one launch** of the derivative program;
* it runs at `Float64` (the interpreter of the launch) and gives the derivative.

`kernel_fwd axpyL' in a x` is the same launch differentiated in the scalar `a` and in `x`: other flags, another
derivative program.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel

namespace NumLeanADKernel.CommandExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] {n : Nat}

/-- `a x + y` by a launch of `axpy` in groups of 64. -/
def axpyL (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

kernel_fwd axpyL in x y

/--
info: def NumLeanADKernel.CommandExample.axpyL.fwdKernel : Kernel :=
axpyL.kernel.fwd [false, false] [true, true] axpyL.fwdKernel_rules axpyL.fwdKernel_acts
-/
#guard_msgs in
#print axpyL.fwdKernel

/--
info: NumLeanADKernel.CommandExample.axpyL.arg_xy.HasFwdFDeriv_rule {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n : ℕ} (a : R) [inst : ToReal R]
  [inst✝ : LawfulROps R] [inst✝¹ : LawfulTensorRingOps Rs R] {V : Type} [NormedAddCommGroup V] [NormedSpace R V]
  (xf yf : V → R^[n]) {xf' yf' : V → V → R^[n] × R^[n]} (xh : HasFwdFDeriv R xf xf') (yh : HasFwdFDeriv R yf yf') :
  HasFwdFDeriv R (fun v => axpyL a (xf v) (yf v)) fun v dv =>
    let x := xf' v dv;
    let xv := x.1;
    let dx := x.2;
    let x := yf' v dv;
    let yv := x.1;
    let dy := x.2;
    axpyL.fwdDeriv a xv yv dx dy
-/
#guard_msgs in
#check axpyL.arg_xy.HasFwdFDeriv_rule

section Engine

variable [ToReal R] [LawfulRealModelOps R]

-- the engine on a function that calls the launch: `+` before it and `dot` after it
/--
info: fun x x' =>
  let y₁ := x + x;
  let y₂ := x' + x';
  let y := axpyL.fwdDeriv a y₁ y y₂ 0;
  let y_1 := y.1;
  let dy := y.2;
  let y₁ := y_1.dot x;
  let y₂ := y_1.dot x' + dy.dot x;
  (y₁, y₂)
-/
#guard_msgs in
example (a : R) (y : R^[n]) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => (axpyL a (x + x) y).dot x) f' := ⟨_, by data_synth_trace⟩

end Engine

/-- A function of tensors that calls the launch: `⟪a (x + x) + y, x⟫`. -/
def energy (a : R) (x y : R^[n]) : R := (axpyL a (x + x) y).dot x

autodiff energy in x (rules := fwd)

-- at `x = (1, 2, 3)`, `a = 2`, `y = 100`: the value `Σ (4 xᵢ + 100) xᵢ = 656`, and the derivative in `x₀`,
-- `8 x₀ + 100 = 108`
/-- info: (656.000000, 108.000000) -/
#guard_msgs in
#eval energy.fwdDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])
  (⊞ _ => (100 : Float) : Float64^[3]) (⊞ i => (if i.val = 0 then 1 else 0 : Float) : Float64^[3])

/-- The same launch, to be differentiated in the scalar and in `x`. -/
def axpyL' (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

kernel_fwd axpyL' in a x

-- the tangent of `a x + y` in the direction `(da, dx) = (1, 0)` is `x`
/-- info: ([102.000000,104.000000,106.000000], [1.000000,2.000000,3.000000]) -/
#guard_msgs in
#eval axpyL'.fwdDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])
  (⊞ _ => (100 : Float) : Float64^[3]) 1 0

/-! ### An update in place

The initial output of the launch may be a named argument: its tangent is the initial tangent output. Here it is
also a buffer of the launch (`y := a x + y`). -/

/-- `y := a x + y`: the launch stores into `y`. -/
def axpyIn (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] y (axpy_independent 64 _ _ _ n)

kernel_fwd axpyIn in x y

-- the tangent `a dx + dy = 2 · 1 + 0.5`
/-- info: ([102.000000,104.000000,106.000000], [2.500000,2.500000,2.500000]) -/
#guard_msgs in
#eval axpyIn.fwdDeriv (2 : Float64) (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[3])
  (⊞ _ => (100 : Float) : Float64^[3]) (⊞ _ => (1 : Float) : Float64^[3]) (⊞ _ => (0.5 : Float) : Float64^[3])

/-! ### A launch that has its derivative under a condition on the inputs

`rsqrt` computes `x / sqrt(x x + eps)`: differentiated in `x`, the square root and the division have a derivative
when `eps` is positive (`rsqrt_smooth`). The checks of the program cannot know that, so the command refuses it;
with the condition as `(assuming := …)` and the proof as `(smooth := …)`, the rule carries the condition, and the
engine asks the caller for it. -/

map_independent rsqrt

/-- `x / sqrt(x x + eps)`, entry by entry, by one launch. -/
def rsqrtL (eps : R) (x : R^[n]) : R^[n] :=
  (rsqrt 64).run (eps, (n : Int), ()) (↑x, ()) [(n + 63) / 64] 0 (rsqrt_independent 64 _ _ _ n)

/--
error: kernel_fwd: the program of rsqrtL does not pass `Kernel.smoothCheck` for the named arguments and is not `Kernel.SmoothFree`: an operation at an active operand may have no derivative (a division, a square root, a comparison). When it has one under a condition on the inputs, state the condition with `(assuming := (h : …))` and give the proof of `Kernel.Smooth` with `(smooth := …)`
-/
#guard_msgs in
kernel_fwd rsqrtL in x

kernel_fwd rsqrtL in x (assuming := (heps : 0 < eps)) (smooth := rsqrt_smooth 64 eps _ _ _ heps _ _)

section Engine

variable [ToReal R] [LawfulRealModelOps R]

-- with the condition in the context of the caller, the engine applies the rule
/--
info: fun x x' =>
  let y := rsqrtL.fwdDeriv eps x x';
  let y_1 := y.1;
  let dy := y.2;
  let y₁ := y_1.dot x;
  let y₂ := y_1.dot x' + dy.dot x;
  (y₁, y₂)
-/
#guard_msgs in
example (eps : R) (heps : 0 < eps) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => (rsqrtL eps x).dot x) f' := ⟨_, by data_synth_trace⟩

-- without it, the engine says which condition is missing
/--
error: data_synth: no rule of NumLeanAD.HasFwdFDeriv applies to
  (rsqrtL eps x).dot x
  NumLeanAD.Tensor.dot.arg_a0a1.HasFwdFDeriv_rule: premise hf on rsqrtL eps x: NumLeanADKernel.CommandExample.rsqrtL.arg_x.HasFwdFDeriv_rule: the side condition 0 < eps was not discharged (prove it with `(disch := tac)`, or set `data_synth.sorrySides` to close it with `sorry`)
-/
#guard_msgs in
example (eps : R) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => (rsqrtL eps x).dot x) f' := ⟨_, by data_synth_trace⟩

end Engine

-- at `x = (0.5, -1, 2, 3)`, `eps = 0.25`, in the direction `dx = 1`: the tangent is the exact derivative
-- `eps / (x x + eps)^(3/2)`
/-- info: ([0.707107,-0.894427,0.970143,0.986394], [0.707107,0.178885,0.028534,0.008886]) -/
#guard_msgs in
#eval rsqrtL.fwdDeriv (0.25 : Float64) (⊞ i => (#[0.5, -1.0, 2.0, 3.0].getD i.val 0 : Float) : Float64^[4])
  (⊞ _ => (1 : Float))

/-- info: #[0.707107, 0.178885, 0.028534, 0.008886] -/
#guard_msgs in
#eval (#[0.5, -1.0, 2.0, 3.0] : Array Float).map fun x => 0.25 / ((x * x + 0.25) * Float.sqrt (x * x + 0.25))

/-! ### The reductions of the kernel library

`NumLean.KernelLang.sumPartials` is a launch of NumLean's kernel library, and `dotPartials` below launches its
lanes of the dot product, `dotLanesN8` (`Lib/ReduceN.lean`, the kernel of NumLean's `Ops.dotPartialsByLanes`), on
two contiguous vectors, written like NumLean's reference launch `Ops.dotPartialsRef`: lanes with an accumulator (an
active private variable), `fma` (a primitive, differentiated by its registered rule), a shared array, barriers and
a halving tree. The command differentiates them as they are; they are stated with the separate classes
(`[ROps R] [ArrayType Rs R] …`), so the rules take the tensor operations of the caller. -/

/-- The partial dot products of `x` and `y` over `G` groups of `256` lanes, into `zero`: the launch of
`dotLanesN8` on one axis of `n` entries, both vectors at the offset `0` with the stride `1`. The integers of the
launch are written out (the stride `1` and the extent `n` of the axis, then the offset and the stride of `x` and of
`y`): they are `Axes.axesInts [n] [0, 1, 0, 1]`, the form of the independence proof, by definition. -/
def dotPartials {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) :
    R^[G] :=
  (dotLanesN8 1).run ((n : Int), ((G * 2 ^ 8 : Nat) : Int), (1 : Int), (n : Int), (0 : Int), (1 : Int), (0 : Int),
      (1 : Int), ())
    (AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) [G] zero
    (Reduce.Lemmas.dotN_independent 8 1 n (G * 2 ^ 8 : Nat) (Axes.axesInts [n] [0, 1, 0, 1]) _ _ G G)

kernel_fwd NumLean.KernelLang.sumPartials in x
kernel_fwd dotPartials in x y

-- the active private variables of the lanes of the dot product: the accumulator
/-- info: [false, false, true, false] -/
#guard_msgs in
#eval (List.range 4).map dotPartials.fwdKernel_acts

/-- The dot product by two launches: the partial dot products of `G` groups, then their sum. -/
def dotK (G : Nat) (x y : R^[n]) : R^[1] := sumPartials 1 (dotPartials G x y 0) 0

autodiff dotK in x y (rules := fwd)

-- the derivative is two launches too, each of a derivative program
/--
info: @[irreducible] def NumLeanADKernel.CommandExample.dotK.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [KernelOps R] → {n : ℕ} → ℕ → R^[n] → R^[n] → R^[n] × R^[n] → R^[1] × R^[1] :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [KernelOps R] {n} G x y p' =>
  have y₂ := p'.1;
  have y₂_1 := p'.2;
  have y₁ := x;
  have y₁_1 := y;
  have y := dotPartials.fwdDeriv G y₁ y₁_1 0 y₂ y₂_1;
  have xv := y.1;
  have dx := y.2;
  have y := sumPartials.fwdDeriv 1 xv 0 dx;
  y
-/
#guard_msgs in
#print dotK.fwdDeriv

-- `x = (1, …, 5)`, `y = 2`: `x · y = 30`, and in the direction `dx = 1`, `dy = 0.5`: `dx · y + x · dy = 17.5`
/-- info: ([30.000000], [17.500000]) -/
#guard_msgs in
#eval dotK.fwdDeriv 2 (⊞ i => (i.val.toFloat + 1 : Float) : Float64^[5]) (⊞ _ => (2 : Float) : Float64^[5])
  ((⊞ _ => (1 : Float) : Float64^[5]), (⊞ _ => (0.5 : Float) : Float64^[5]))

/-! ### The tiled matrix product

`gemmTiled` of the kernel library on matrices `R^[I, K]`, `R^[K, J]` (the buffers of tensors of any index type): two
shared arrays for the tiles, a barrier in a loop, `fma` into an accumulator. The output is the flat `R^[I * J]`
of the launch. -/

/-- `A B`, row-major, by one launch of the tiled product with tiles of 4. -/
def gemmM {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) : R^[I * J] :=
  (gemmTiled 4).run ((I : Int), (J : Int), (K : Int), ()) (↑A, ↑B, ()) [(I + 3) / 4, (J + 3) / 4] 0
    (Gemm.Lemmas.tiled_independent 4 I J K _ _ _ _ (I * J))

kernel_fwd gemmM in A B

-- `A = (1, 2; 3, 4)`, `B = (5, 6; 7, 8)`: `A B = (19, 22; 43, 50)`, and in the direction `dA = 1`, `dB = 0` the
-- tangent `dA B = (12, 14; 12, 14)`
/-- info: ([19.000000,22.000000,43.000000,50.000000], [12.000000,14.000000,12.000000,14.000000]) -/
#guard_msgs in
#eval gemmM.fwdDeriv (⊞ (i : Fin 2) (j : Fin 2) => (2 * i.val + j.val + 1).toFloat : Float64^[2, 2])
  (⊞ (i : Fin 2) (j : Fin 2) => (2 * i.val + j.val + 5).toFloat : Float64^[2, 2])
  (⊞ (_ : Fin 2) (_ : Fin 2) => (1 : Float) : Float64^[2, 2]) 0

/-- The squared Frobenius norm of the product. -/
def normAB {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) : R := (gemmM A B).dot (gemmM A B)

autodiff normAB in A (rules := fwd)

-- `‖A B‖² = 19² + 22² + 43² + 50² = 5194`, and in the direction `dA = 1`:
-- `2 ⟨A B, dA B⟩ = 2 (19·12 + 22·14 + 43·12 + 50·14) = 3504`
/-- info: (5194.000000, 3504.000000) -/
#guard_msgs in
#eval normAB.fwdDeriv (⊞ (i : Fin 2) (j : Fin 2) => (2 * i.val + j.val + 1).toFloat : Float64^[2, 2])
  (⊞ (i : Fin 2) (j : Fin 2) => (2 * i.val + j.val + 5).toFloat : Float64^[2, 2])
  (⊞ (_ : Fin 2) (_ : Fin 2) => (1 : Float) : Float64^[2, 2])

-- what the command refuses: a function that is not a launch, and an argument the launch does not take as such
/--
error: kernel_fwd: the body of energy is not an application of `Kernel.run`:
  (axpyL a (x + x) y).dot x
-/
#guard_msgs in
kernel_fwd energy in x

/-- A launch on `x + x`: the buffer is not the argument itself. -/
def axpyTwice (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑(x + x), ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

/--
error: kernel_fwd: a buffer of the launch depends on a named argument and is not `↑x`:
  AnyBuf.ofTensor (x + x)
-/
#guard_msgs in
kernel_fwd axpyTwice in x

end NumLeanADKernel.CommandExample
