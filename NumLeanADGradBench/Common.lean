module

public import NumLean
public import NumLeanADNumLean

@[expose] public section

/-!
# Shared surface of the GradBench primals

The primals are generic over the real scalar, `{R Rs : Type} [RealModelOps R Rs]`, and run at
`Float64`. `Float64` has no `LawfulAddMonoidOps`, hence no Mathlib `AddCommMonoid`, so Mathlib's
`∑ i, f i` (`Finset.sum`) cannot appear in a program that runs at `Float64`. Every sum of the
primals goes through the single loop `NumLeanADGradBench.sum` below, a `for_all_fast` over
`0...n` (NumLean's loop, `ForAllIn'.forAllIn'`: the bound is erased and the counter is unboxed)
in the same left-to-right order as NumLean's own `Tensor.sumExp`/`Tensor.maxEntry`; the engine
differentiates it through the `forAllInAcc` rules (`NumLeanAD/NumLean/Rules/ForAllIn.lean`) once
`for_all_simp` has unfolded the `do` block. The other loops of the primals are `for_all_fast` as
well, the index as `Fin n` through `finOfMem`.

The gradients are synthesized here as well (`NumLeanADNumLean`: the rules, `assuming` and the
simprocs): `def gradient … := assuming [ToReal R] [LawfulRealModelOps R]
(_ : RCLike R := rclikeOfOps R) in (revFDeriv R f x).2 1 rewrite_by simp only [f, sum,
for_all_simp]; simp -zeta only
[revFDeriv_simproc, ops_simp]`, a program over `[RealModelOps R Rs]` only (`-zeta`: the engine's
`let`s are the program's sharing; `simp`'s zeta would duplicate every taped closure), with the spec
theorem by `data_synth` at the lawful tier (`NumLeanADNumLeanTests/DotTest.lean` is the
pattern).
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
def sqnorm {R Rs : Type} [RealModelOps R Rs] {n : Nat} (v : R^[n]) : R := v.dot v

autodiff sqnorm in v

-- Every primitive's programs are made irreducible once its rules are proved (here and in the
-- evals): the proofs of the rules of a primitive calling it then compare the calls by their
-- arguments instead of unfolding them, which doubled their time per level of nesting (E13,
-- `ai/notes/numlean_gaps.md`).
attribute [irreducible] sqnorm.revDeriv sqnorm.fwdDeriv

/-- `sum n f` as the engine's loop (`forAllInAcc`, `NumLeanAD/NumLean/Rules/ForAllIn.lean`), with
no `let`: `for_all_simp` leaves the `do` block's `let mut s := 0` as a `have`, which the engine
takes at the top of a body only, not under a binder or in a `let` value. The gradients rewrite
with it (`simp -zeta only [f, sum_eq_forAllInAcc]`), keeping the primal's own `let`s. -/
theorem sum_eq_forAllInAcc {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) :
    sum n f = NumLeanAD.forAllInAcc (0...n) 0 (fun acc i h => acc + f (finOfMem i h)) := rfl

end NumLeanADGradBench
