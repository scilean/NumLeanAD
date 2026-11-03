module

public import NumLean

@[expose] public section

/-!
# Shared surface of the GradBench primals

The primals are generic over the real scalar, `{R Rs : Type} [RealModelOps R Rs]`, and run at
`Float64`. `Float64` has no `LawfulAddMonoidOps`, hence no Mathlib `AddCommMonoid`, so Mathlib's
`∑ i, f i` (`Finset.sum`) cannot appear in a program that runs at `Float64`. Every sum of the
primals goes through the single fold `NumLeanADGradBench.sum` below, the same left-to-right loop as
NumLean's own `Tensor.sumExp`/`Tensor.maxEntry`: one place for the engine's rule (under the Lawful
tier `sum n f = ∑ i, f i`, so the rule can be stated on `Finset.sum` and transported).
-/

namespace NumLeanADGradBench

/-- `Σ_{i < n} f i` as the left-to-right fold from `0`. -/
@[inline] def sum {R : Type} [Add R] [Zero R] (n : Nat) (f : Fin n → R) : R :=
  Fin.foldl n (fun s i => s + f i) 0

end NumLeanADGradBench
