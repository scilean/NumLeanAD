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
(_ : RCLike R := rclikeOfOps R) in (revFDeriv R f x).2 1 rewrite_by simp only [f, sum, for_all_simp]; simp -zeta only
[revFDeriv_simproc, ops_simp]`, a program over `[RealModelOps R Rs]` only (`-zeta`: the engine's
`let`s are the program's sharing; `simp`'s zeta would duplicate every taped closure), with the spec
theorem by `data_synth` at the lawful tier (`NumLeanADNumLeanTests/DotTest.lean` is the
pattern).
-/

namespace NumLeanADGradBench

open NumLeanAD (finOfMem)

/-- `Σ_{i < n} f i` as the left-to-right loop from `0`. -/
@[inline] def sum {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) : R := Id.run do
  let mut s : R := 0
  for_all_fast h : i in 0...n do
    s := s + f (finOfMem i h)
  return s

end NumLeanADGradBench
