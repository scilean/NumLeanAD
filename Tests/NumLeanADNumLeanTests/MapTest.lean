/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `Tensor.map` and `Tensor.zipWith` end to end at `Float64`

The engine's pullbacks of `x ↦ x.map fun v => v² + 2 sin v` and of
`(x, y) ↦ x.zipWith (fun u v => a u exp v) y`, synthesized under the lawful assumptions through the
specifications of the maps (`mapSpec`, `NumLeanAD/Rules/NumLean/Map.lean`) and freed of them
(`assuming … in … rewrite_by autodiff`), run at
`Float64` against the exact gradients and against central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64 ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ x.map fun v => v² + 2 sin v` at `x`, applied to `dy`. -/
def pullbackMap {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x dy : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[n] => x.map fun v => v ^ 2 + 2 * ROps.sin v) x).2 dy
  rewrite_by autodiff

set_option linter.unusedVariables false in
/-- The pullback of `(x, y) ↦ x.zipWith (fun u v => a u exp v) y` at `(x, y)`, applied to `dz`. -/
def pullbackZip {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (a : R) (x y dz : R^[n]) : R^[n] × R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun xy : R^[n] × R^[n] => xy.1.zipWith (fun u v => a * u * ROps.exp v) xy.2) (x, y)).2 dz
  rewrite_by autodiff

/-! ## At `Float64` -/

def x3 : Float64^[3] := ⊞[0.0, 1.0, 2.0]
def y3 : Float64^[3] := ⊞[0.5, -1.0, 0.25]
def w3 : Float64^[3] := ⊞[1.0, 10.0, 100.0]

-- `(2 xᵢ + 2 cos xᵢ) wᵢ`: `(2, 20 + 20 cos 1, 400 + 200 cos 2)`.
/-- info: [2.000000,30.806046,316.770633] -/
#guard_msgs in
#eval pullbackMap x3 w3

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackMap x3 w3)
  (fdGrad (fun x => (x.map fun v => v ^ 2 + 2 * ROps.sin v).dot w3) x3 1e-6) ≤ 1e-5

-- `(a exp yᵢ wᵢ, a xᵢ exp yᵢ wᵢ)` at `a = 2`.
/-- info: ([3.297443,7.357589,256.805083], [0.000000,7.357589,513.610167]) -/
#guard_msgs in
#eval pullbackZip (2 : Float64) x3 y3 w3

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackZip (2 : Float64) x3 y3 w3).1
  (fdGrad (fun x => (x.zipWith (fun u v => 2 * u * ROps.exp v) y3).dot w3) x3 1e-6) ≤ 1e-5

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackZip (2 : Float64) x3 y3 w3).2
  (fdGrad (fun y => (x3.zipWith (fun u v => 2 * u * ROps.exp v) y).dot w3) y3 1e-6) ≤ 1e-5
