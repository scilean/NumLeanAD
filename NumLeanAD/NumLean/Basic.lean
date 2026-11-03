module

public import NumLeanAD.Mathlib.AdjointSpace.Basic
public import NumLean

/-!
# NumLean's `Tensor` in NumLeanAD's analytic hierarchy

A NumLean program is generic in a real scalar `R` with `[RealModelOps R Rs]` (the operations,
which `Float64` has). The AD relations are stated over `[RCLike K]` and Mathlib's normed spaces,
which `Tensor` has only at the lawful tier `[ToReal R] [LawfulRealModelOps R]`, through NumLean's
bridge `rclikeOfRCOps R : RCLike R` (a `def`, not an instance: `RCLike` has a `semiOutParam`).
With `letI := rclikeOfRCOps R` in scope, `R^[n]` is a `NormedSpace R`, an `InnerProductSpace R`
(`inner x y = x.dot y` by `rfl`) and, through NumLeanAD's generic instance, a
`AdjointSpace R` (`_root_.AdjointSpace`, NumLeanAD's). The `example`s below pin that, at a generic
`R` and at `ℝ`, where `rclikeOfRCOps ℝ` is Mathlib's `RCLike ℝ` at instance transparency.

NumLean has its own `NumLean.AdjointSpace` and `NumLean.HasAdjoint` (`ai/notes/numlean_gaps.md`);
the modules under `NumLeanAD/NumLean/` name NumLeanAD's (`_root_.AdjointSpace`) explicitly and
never `open NumLean` wholesale.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps)

end NumLeanAD
