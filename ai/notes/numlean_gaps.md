# NumLean gaps met while writing the AD rules

One entry per gap: what, where hit, proposed signature. Nothing here is worked around by editing
NumLean.

## Two `AdjointSpace`, two `HasAdjoint`

- **What.** `NumLean.AdjointSpace` (`NumLean/Mathlib/AdjointSpace/Basic.lean:79`, a `Prop` mixin
  over a fixed `Inner`) and `_root_.AdjointSpace` of NumLeanAD
  (`NumLeanAD/Mathlib/AdjointSpace/Basic.lean:72`, data: `core : InnerProductSpace.Core`); `NumLean.HasAdjoint` (`NumLean/Mathlib/AdjointSpace/
  Adjoint.lean:44`, a `Prop` structure) and `_root_.HasAdjoint` of NumLeanAD. Same names, same
  purpose, different classes.
- **Where hit.** `NumLeanAD/NumLean/Basic.lean`: with `open NumLean`, `AdjointSpace R (R^[n])` is
  ambiguous. The modules under `NumLeanAD/NumLean/` open `NumLean` only for named declarations
  and write `_root_.AdjointSpace`.
- **Proposed.** One `AdjointSpace` for both repos. NumLeanAD's engine is free of NumLean, so the
  class should live in NumLean (or a shared Mathlib-only package) and NumLeanAD import it:
  `class AdjointSpace (𝕜 E) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] extends Norm₂ E`
  with `core`, `norm₂_sq_eq_re_inner`, `inner_top_equiv_norm` as in NumLeanAD, and
  `structure HasAdjoint (f : E → F) (f' : F → E) : Prop` with `adjoint_inner_left`.
