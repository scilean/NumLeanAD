module

public import NumLean.Mathlib.AdjointSpace.Basic

/-!
# `AdjointSpace`: NumLean's, and the lemmas NumLeanAD adds

The class is NumLean's `NumLean.AdjointSpace 𝕜 E` (a `Prop` over a given `Inner 𝕜 E`, with the
`Prod` and pi instances on the sums of the components' inner products). Here: the finite sums in
either argument, which NumLean does not state. A module that uses the class opens
`NumLean (AdjointSpace HasAdjoint …)` by name.
-/

@[expose] public section

namespace NumLean.AdjointSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E] [AdjointSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The inner product with a finite sum on the right. -/
protected lemma inner_sum {ι : Type*} [Fintype ι] (x : E) (g : ι → E) :
    ⟪x, ∑ i, g i⟫ = ∑ i, ⟪x, g i⟫ :=
  map_sum (AddMonoidHom.mk' (fun y => ⟪x, y⟫) (AdjointSpace.inner_add_right x)) g Finset.univ

/-- The inner product with a finite sum on the left. -/
protected lemma sum_inner {ι : Type*} [Fintype ι] (g : ι → E) (x : E) :
    ⟪∑ i, g i, x⟫ = ∑ i, ⟪g i, x⟫ :=
  map_sum (AddMonoidHom.mk' (fun y => ⟪y, x⟫) (fun a b => AdjointSpace.inner_add_left a b x)) g
    Finset.univ

end NumLean.AdjointSpace
