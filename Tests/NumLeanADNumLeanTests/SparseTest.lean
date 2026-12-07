/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD.Data.Sparse.Vector
meta import NumLeanAD.Data.Sparse.Vector
meta import NumLean

/-! # The sparse vector prototype at `Float64`: every operation against its dense form -/

open NumLean NumLeanAD

def sa : SparseVector Float64 6 := .ofList [(1, 2.0), (4, -1.0)]
def sb : SparseVector Float64 6 := .ofList [(0, 1.0), (4, 3.0), (5, 0.5)]

/-- info: [1.000000,2.000000,0.000000,0.000000,2.000000,0.500000] -/
#guard_msgs in
#eval (sa.add sb).toDense

/-- info: [0.000000,6.000000,0.000000,0.000000,-3.000000,0.000000] -/
#guard_msgs in
#eval (sa.smul 3.0).toDense

/-- info: -2.000000 -/
#guard_msgs in
#eval sa.dotDense (Tensor.ofFn fun i : Fin 6 => (i.val.toFloat : Float64))

/-- info: [1.000000,3.000000,1.000000,1.000000,0.000000,1.000000] -/
#guard_msgs in
#eval sa.addInto (Tensor.ofFn fun _ : Fin 6 => (1.0 : Float64))
