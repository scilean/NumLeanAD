module

import NumLeanAD
meta import NumLeanAD

/-!
# Sparse batches of tangents (`NumLeanAD/Data/Sparse/Batch.lean`)

The merge of two representations at `Float`; vectorized forward mode on a sparse batch through the
engine, unchanged (the generic rules: the sum is the merge, a scaling a `map`).
-/

namespace NumLeanADTests.SparseBatch

open NumLeanAD

/-- info: [(0, 1.000000), (1, 5.000000), (2, 4.000000)] -/
#guard_msgs in
#eval SparseRep.merge (n := 3) [(0, (1.0 : Float)), (2, 3.0)] [(1, 5.0), (2, 1.0)]

/--
info: fun x x' =>
  have y₁ := x.1;
  have y₂ := x'.1;
  have y₁_1 := x.2;
  have y₂_1 := x'.2;
  have y₁_2 := y₁ * y₁_1;
  have y₂_2 := y₁ • y₂_1 + y₁_1 • y₂;
  have y₁ := y₁_2 + y₁;
  have y₂ := y₂_2 + y₂;
  (y₁, y₂) : ℝ × ℝ → SparseBatch 3 ℝ × SparseBatch 3 ℝ → ℝ × SparseBatch 3 ℝ
-/
#guard_msgs in
#check vecFwdFDeriv ℝ (SparseDir 3) (fun x : ℝ × ℝ => x.1 * x.2 + x.1)
  rewrite_by simp -zeta only [vecFwdFDeriv_simproc]

end NumLeanADTests.SparseBatch
