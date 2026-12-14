/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# Derivatives in many variables at once

The instances of a statement over a product of many factors are found at the default `synthInstance.maxSize` (E44 in
`docs/design/engine-limits.md`).
-/

open NumLean NumLeanAD

section Notation

variable {R Rs : Type} [RealModelOps R Rs] {n : ℕ}

set_default_scalar R

/-- Eight tensors, through the notation. -/
def grad8 (a b c d e f g h : R^[n]) : R^[n] :=
  (∇! (p := (a, b, c, d, e, f, g, h)), (p.1.dot p.2.1 + p.2.2.1.dot p.2.2.2.1)).1

example (a b c d e f g h : R^[n]) : grad8 a b c d e f g h = b := rfl

end Notation

section Instances

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

/-- Nine tensors; ten exceed the limit in `NormedAddCommGroup`. -/
example : letI := rclikeOfOps R
    AdjointSpace R (R^[n] × R^[n] × R^[n] × R^[n] × R^[n] × R^[n] × R^[n] × R^[n] × R^[n]) := by
  let := rclikeOfOps R; infer_instance

/-- Sixteen scalars. -/
example : letI := rclikeOfOps R
    AdjointSpace R (R × R × R × R × R × R × R × R × R × R × R × R × R × R × R × R) := by
  let := rclikeOfOps R; infer_instance

/-- Sixteen small vectors. -/
example : letI := rclikeOfOps R
    AdjointSpace R (SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) ×
      SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) ×
      SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) ×
      SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3) × SmallTensor R h(3)) := by
  let := rclikeOfOps R; infer_instance

end Instances
