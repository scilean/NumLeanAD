/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLeanAD

@[expose] public section

/-!
# Shared surface of the GradBench primals

The primals are generic over the real scalar, `{R Rs : Type} [RealModelOps R Rs]`, and run at
`Float64`. `Float64` has no `LawfulAddMonoidOps`, hence no Mathlib `AddCommMonoid`, so Mathlib's
`∑ i, f i` (`Finset.sum`) cannot appear in a program that runs at `Float64`. Every sum of the
primals goes through the single loop `NumLeanADGradBench.sum` below, a `for_all_fast` over
`0...n` (NumLean's loop, `ForAllIn'.forAllIn'`: the bound is erased and the counter is unboxed)
in the same left-to-right order as NumLean's own `Tensor.sumExp`/`Tensor.maxEntry`; the engine
differentiates it through the `forAllInAcc` rules (`NumLeanAD/Rules/NumLean/ForAllIn.lean`) once
`for_all_simp` has unfolded the `do` block. The other loops of the primals are `for_all_fast` as
well, the index as `Fin n` through `finOfMem`.

A program is its primal with `@[autodiff x]` on the functions to differentiate
(`NumLeanAD/Meta/Autodiff.lean`), and a gradient is written with the derivative notation
(`NumLeanAD/Meta/Notation/Deriv.lean`, `set_default_scalar R` in each file):
`def gradient x := ∇! (x' := x), primal x'`, which the engine computes through `primal`'s rule, a
call of `primal.revDeriv` (or `primal.revDerivUpdate` seeded with `0`). Primitives whose rules
carry hypotheses (`(assuming := …)`: `ba`, `ht`, `particle`) are called through their programs,
`(foo.revDeriv x).2 1`, since `∇!` does not supply hypotheses.
-/

namespace NumLeanADGradBench

open NumLeanAD (finOfMem)
open NumLean

/-- `Σ_{i < n} f i` as the left-to-right loop from `0`. -/
@[inline] def sum {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) : R := Id.run do
  let mut s : R := 0
  for_all_fast h : i in 0...n do
    s := s + f (finOfMem i h)
  return s

/-- `‖v‖²` (`sqnorm` of the C++ evals), an AD primitive so that its argument is computed once and
its pullback is one `axpy`-like update. -/
@[autodiff v (rules := rev fwd tape)]
def sqnorm {R Rs : Type} [RealModelOps R Rs] {I : Type} {nI : Nat} [IndexType I nI] (v : R^[I]) : R :=
  v.dot v

/-- `sum n f` as the engine's loop (`forAllInAcc`, `NumLeanAD/Rules/NumLean/ForAllIn.lean`). -/
@[for_all_simp] theorem sum_eq_forAllInAcc {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) :
    sum n f = NumLeanAD.forAllInAcc (0...n) 0 (fun acc i h => acc + f (finOfMem i h)) := rfl

end NumLeanADGradBench
