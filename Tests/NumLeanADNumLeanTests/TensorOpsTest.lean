/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# Tensor arithmetic, `axpy` and `reshape` end to end at `Float64`

The engine's pullbacks of `x ↦ ⟪⟪x, y⟫ • x + z, w⟫`, `x ↦ ⟪axpy c x y, z⟫` (in `x` and in `y`),
`x ↦ ⟪axpy ⟪x, y⟫ x z, w⟫` (the three arguments of `axpy` at once) and
`x ↦ ⟪(x.reshape h(2, 3)) *ᵥ v, w⟫`, synthesized under the lawful assumptions and freed of them,
run at `Float64` against the exact gradients and against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64 Axpy)
open scoped NumLean
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪⟪x, y⟫ • x + z, w⟫` at `x`, applied to `dr`. -/
def pullbackSmulAdd {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y z w x : R^[n]) (dr : R) :
    R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => ((x.dot y) • x + z).dot w) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `⟪x, y⟫ • (dr • w) + ⟪x, dr • w⟫ • y`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y z w x : R^[n]) (dr : R) :
    pullbackSmulAdd y z w x dr = (x.dot y) • (dr • w) + (x.dot (dr • w)) • y := rfl

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪axpy c x y, z⟫` at `x`, applied to `dr`. -/
def pullbackAxpyX {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (c : R) (y z x : R^[n]) (dr : R) :
    R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => (Axpy.axpy c x y).dot z) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `c • (dr • z)`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (c : R) (y z x : R^[n]) (dr : R) :
    pullbackAxpyX c y z x dr = c • (dr • z) := rfl

set_option linter.unusedVariables false in
/-- The pullback of `y ↦ ⟪axpy c x y, z⟫` at `y`, applied to `dr`. -/
def pullbackAxpyY {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (c : R) (x z y : R^[n]) (dr : R) :
    R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun y => (Axpy.axpy c x y).dot z) y).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `dr • z`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (c : R) (x z y : R^[n]) (dr : R) :
    pullbackAxpyY c x z y dr = dr • z := rfl

set_option linter.unusedVariables false in
set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪axpy ⟪x, y⟫ x z, w⟫` at `x`, applied to `dr`. -/
def pullbackAxpy3 {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y z w x : R^[n]) (dr : R) :
    R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => (Axpy.axpy (x.dot y) x z).dot w) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: `⟪x, y⟫ • (dr • w) + ⟪x, dr • w⟫ • y`, as for `⟪x, y⟫ • x + z`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y z w x : R^[n]) (dr : R) :
    pullbackAxpy3 y z w x dr = (x.dot y) • (dr • w) + (x.dot (dr • w)) • y := rfl

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪(x.reshape h(n, m)) *ᵥ v, w⟫` at `x`, applied to `dr`. -/
def pullbackReshapeMatVec {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (v : R^[m]) (w : R^[n])
    (x : R^[n * m]) (dr : R) : R^[n * m] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => ((x.reshape h(n, m)) *ᵥ v).dot w) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program: the outer product `(dr • w) ⊗ v`, flattened. -/
example {R Rs : Type} [RealModelOps R Rs] {n m : ℕ} (v : R^[m]) (w : R^[n]) (x : R^[n * m])
    (dr : R) :
    pullbackReshapeMatVec v w x dr =
      (Tensor.ofFn fun ij : Fin n × Fin m => (dr • w)[ij.1] * v[ij.2]).reindex
        (J := Fin (n * m)) rfl := rfl

/-! ## At `Float64` -/

def y3 : Float64^[3] := ⊞[1.0, -2.0, 0.5]
def z3 : Float64^[3] := ⊞[0.25, 1.0, -1.0]
def w3 : Float64^[3] := ⊞[2.0, 0.5, -0.5]
def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]
def x6 : Float64^[2 * 3] := ⊞[0.5, -1.0, 2.0, 1.5, -0.5, 1.0]
def v3 : Float64^[3] := ⊞[1.0, -0.5, 2.0]
def w2 : Float64^[2] := ⊞[0.5, 2.0]

/-- info: [6.500000,2.750000,-2.000000] -/
#guard_msgs in
#eval pullbackSmulAdd y3 z3 w3 x3 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSmulAdd y3 z3 w3 x3 1)
  (fdGrad (fun x => ((x.dot y3) • x + z3).dot w3) x3 1e-6) ≤ 1e-6

/-- info: [0.750000,3.000000,-3.000000] -/
#guard_msgs in
#eval pullbackAxpyX 3 y3 z3 x3 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackAxpyX 3 y3 z3 x3 1)
  (fdGrad (fun x => (Axpy.axpy (3 : Float64) x y3).dot z3) x3 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackAxpyY 3 x3 z3 y3 1)
  (fdGrad (fun y => (Axpy.axpy (3 : Float64) x3 y).dot z3) y3 1e-6) ≤ 1e-6

-- the same gradient as `pullbackSmulAdd`: `axpy ⟪x, y⟫ x z = ⟪x, y⟫ • x + z`
/-- info: [6.500000,2.750000,-2.000000] -/
#guard_msgs in
#eval pullbackAxpy3 y3 z3 w3 x3 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackAxpy3 y3 z3 w3 x3 1)
  (fdGrad (fun x => (Axpy.axpy (x.dot y3) x z3).dot w3) x3 1e-6) ≤ 1e-6

/-- info: [0.500000,-0.250000,1.000000,2.000000,-1.000000,4.000000] -/
#guard_msgs in
#eval pullbackReshapeMatVec v3 w2 x6 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackReshapeMatVec v3 w2 x6 1)
  (fdGrad (fun x => ((x.reshape h(2, 3)) *ᵥ v3).dot w2) x6 1e-6) ≤ 1e-6
