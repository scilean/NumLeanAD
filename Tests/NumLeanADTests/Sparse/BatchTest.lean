/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanAD

/-!
# Sparse batches of tangents (`NumLeanAD/Data/Sparse/Batch.lean`)

The merge of two representations at `Float`; vectorized forward mode on a sparse batch through the
engine, unchanged (the generic rules: the sum is the merge, a scaling a `map`), the batch the
representation itself (`BatchOps`: no laws).
-/

namespace NumLeanADTests.SparseBatch

open NumLeanAD

/-- info: [(0, 1.000000), (1, 5.000000), (2, 4.000000)] -/
#guard_msgs in
#eval SparseRep.merge (n := 3) [(0, (1.0 : Float)), (2, 3.0)] [(1, 5.0), (2, 1.0)]

set_option pp.proofs false in
/--
info: ⋯ : HasVecFwdFDeriv ℝ (SparseDir 3) (fun x => x.1 * x.2 + x.1) fun x x' =>
  let y₁ := x.1;
  let y₂ := x'.1;
  let y₁_1 := x.2;
  let y₂_1 := x'.2;
  let y₁_2 := y₁ * y₁_1;
  let y₂_2 := y₁ • y₂_1 + y₁_1 • y₂;
  let y₁ := y₁_2 + y₁;
  let y₂ := y₂_2 + y₂;
  (y₁, y₂)
-/
#guard_msgs in
#check (by data_synth : HasVecFwdFDeriv ℝ (SparseDir 3) (fun x : ℝ × ℝ => x.1 * x.2 + x.1) _)

end NumLeanADTests.SparseBatch
