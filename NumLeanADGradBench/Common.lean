module

public import NumLean
public import NumLeanADNumLean

@[expose] public section

/-!
# Shared surface of the GradBench primals

The primals are generic over the real scalar, `{R Rs : Type} [RealModelOps R Rs]`, and run at
`Float64`. `Float64` has no `LawfulAddMonoidOps`, hence no Mathlib `AddCommMonoid`, so Mathlib's
`∑ i, f i` (`Finset.sum`) cannot appear in a program that runs at `Float64`. Every sum of the
primals goes through the single fold `NumLeanADGradBench.sum` below, the same left-to-right loop as
NumLean's own `Tensor.sumExp`/`Tensor.maxEntry`: one place for the engine's rule (under the Lawful
tier `sum n f = ∑ i, f i`, so the rule can be stated on `Finset.sum` and transported).

The gradients are synthesized here as well (`NumLeanADNumLean`: the rules, `assuming` and the
simprocs): `def gradient … := assuming [ToReal R] [LawfulRealModelOps R]
(_ : RCLike R := rclikeOfRCOps R) in (revFDeriv R f x).2 1 rewrite_by simp -zeta only [f, revFDeriv_simproc,
ops_simp]`, a program over `[RealModelOps R Rs]` only (`-zeta`: the engine's `let`s are the
program's sharing; `simp`'s zeta would duplicate every taped closure), with the spec theorem by
`data_synth` at the lawful tier (`NumLeanADNumLeanTests/DotTest.lean` is the pattern).
-/

namespace NumLeanADGradBench

/-- `Σ_{i < n} f i` as the left-to-right fold from `0`. -/
@[inline] def sum {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) : R :=
  Fin.foldl n (fun s i => s + f i) 0

end NumLeanADGradBench
