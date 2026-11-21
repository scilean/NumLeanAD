import NumLeanADKernel.Fwd.Command
import NumLeanADKernel.Fwd.RuleExample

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

open KernelLang NumLean NumLean.Tensor NumLeanAD NumLeanADNumLeanTests NumLeanADKernel

namespace NumLeanADKernel.CommandExample

variable {R Rs : Type} [RealModelOps R Rs] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [WKernelOps R] {n : Nat}

/-- `a x + y` by a launch of `axpy` in groups of 64. -/
def axpyL (a : R) (x y : R^[n]) : R^[n] :=
  (axpy 64).run (a, (n : Int), ()) (↑x, ↑y, ()) [(n + 63) / 64] 0 (axpy_independent 64 _ _ _ n)

kernel_fwd axpyL in x y

/--
info: def NumLeanADKernel.CommandExample.axpyL.fwdKernel : WKernel :=
axpyL.kernel.fwd [false, false] [true, true] axpyL.fwdKernel_rules axpyL.fwdKernel_acts
-/
#guard_msgs in
#print axpyL.fwdKernel

/--
info: NumLeanADKernel.CommandExample.axpyL.arg_xy.HasFwdFDeriv_rule {R Rs : Type} [RealModelOps R Rs]
  {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R fun {r} => Rt] [WKernelOps R] {n : ℕ} (a : R) [inst : ToReal R]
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

/-! ### The reductions of NumLeanKernel

`KernelLang.sumPartials` and `KernelLang.dotPartials` are launches of NumLeanKernel's library: lanes with an
accumulator (an active private variable), `fma` (a primitive, differentiated by its registered rule), a shared
array, barriers and a halving tree. The command differentiates them as they are; their definitions are stated
with the separate classes (`[ROps R] [ArrayType Rs R] …`), so the rules take the tensor operations of the
caller. -/

kernel_fwd KernelLang.sumPartials in x
kernel_fwd KernelLang.dotPartials in x y

-- the active private variables of the lanes of the dot product: the accumulator
/-- info: [false, false, true, false] -/
#guard_msgs in
#eval (List.range 4).map KernelLang.dotPartials.fwdKernel_acts

/-- The dot product by two launches: the partial dot products of `G` groups, then their sum. -/
def dotK (G : Nat) (x y : R^[n]) : R^[1] := sumPartials 1 (dotPartials G x y 0) 0

autodiff dotK in x y (rules := fwd)

-- the derivative is two launches too, each of a derivative program
/--
info: @[irreducible] def NumLeanADKernel.CommandExample.dotK.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {Rt : {r : Rank} → Shape r → Type} →
      [inst_1 : SmallTensorOps R fun {r} => Rt] →
        [WKernelOps R] → {n : ℕ} → ℕ → R^[n] → R^[n] → R^[n] × R^[n] → R^[1] × R^[1] :=
fun {R Rs} [RealModelOps R Rs] {Rt} [SmallTensorOps R fun {r} => Rt] [WKernelOps R] {n} G x y p' =>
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

`gemmTiled` of NumLeanKernel on matrices `R^[I, K]`, `R^[K, J]` (the buffers of tensors of any index type): two
shared arrays for the tiles, a barrier in a loop, `fma` into an accumulator. The output is the flat `R^[I * J]`
of the launch. -/

/-- `A B`, row-major, by one launch of the tiled product with tiles of 4. -/
def gemmM {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) : R^[I * J] :=
  (gemmTiled 4).run ((I : Int), (J : Int), (K : Int), ()) (↑A, ↑B, ()) [(I + 3) / 4, (J + 3) / 4] 0
    (Gemm.Lemmas.independent 4 I J K _ _ _ _ (I * J))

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
error: kernel_fwd: the body of energy is not an application of `WKernel.run`:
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
