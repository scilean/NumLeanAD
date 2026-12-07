/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `Tensor.replicate` end to end at `Float64`

The engine's pullbacks of `c ↦ replicate c` at the scalar `c : R` itself (the `simple` rule
through `assuming`) and of `x ↦ ⟪replicate ⟪x, y⟫, z⟫`, synthesized under the lawful assumptions
and freed of them, run at `Float64` against the exact gradients (`∑ i, dy[i]` and
`(∑ i, z[i]) • y`) and against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `c ↦ replicate c` at `c`, applied to `dy`. -/
def pullbackReplicateScalar {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (c : R) (dy : R^[n]) : R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun c : R => (Tensor.replicate c : R^[n])) c).2 dy
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: the sum of the entries as `⟪dy, replicate 1⟫`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (c : R) (dy : R^[n]) :
    pullbackReplicateScalar c dy = dy.dot (Tensor.replicate 1) := rfl

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪replicate ⟪x, y⟫, z⟫` at `x`, applied to `dr`. -/
def pullbackReplicate {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y z x : R^[n]) (dr : R) :
    R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => (Tensor.replicate (x.dot y) : R^[n]).dot z) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `⟪dr • z, replicate 1⟫ • y`, the sum of the entries as a `dot`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y z x : R^[n]) (dr : R) :
    pullbackReplicate y z x dr = ((dr • z).dot (Tensor.replicate 1)) • y := rfl

/-! ## At `Float64` -/

def y3 : Float64^[3] := ⊞[1.0, -2.0, 0.5]
def z3 : Float64^[3] := ⊞[0.25, 1.0, -1.0]
def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]

-- `∑ i, z3[i] = 0.25`.
/-- info: 0.250000 -/
#guard_msgs in
#eval pullbackReplicateScalar (0.5 : Float64) z3

/-- info: true -/
#guard_msgs in
#eval Float.abs (pullbackReplicateScalar (0.5 : Float64) z3
  - fdDeriv (fun c => (Tensor.replicate c : Float64^[3]).dot z3) 0.5 1e-6) ≤ 1e-9

-- `(∑ i, z3[i]) • y3 = 0.25 • y3`.
/-- info: [0.250000,-0.500000,0.125000] -/
#guard_msgs in
#eval pullbackReplicate y3 z3 x3 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackReplicate y3 z3 x3 1)
  (fdGrad (fun x => (Tensor.replicate (x.dot y3) : Float64^[3]).dot z3) x3 1e-6) ≤ 1e-6
