module

import NumLeanADNumLean
meta import NumLean

/-!
# `dot` end to end at `Float64`

`pullbackDot` is the engine's pullback of `x ↦ ⟪x, y⟫`, synthesized under the lawful assumptions
(`assuming … in … rewrite_by simp only [revFDeriv_simproc]`) and freed of them: a program over
`[RealModelOps R Rs]` only (`dr • y` with `Tensor.instSMul` and the operations' `Star R`; before
normalization the `Star R` argument was the one derived from `rclikeOfRCOps R`), which runs at
`Float64`. `gradDot_spec` is the same synthesis as a theorem at the lawful tier: the engine's
output is definitionally the program. The `#eval`s compare `gradDot` at `Float64` with the exact
gradient `y` and with central finite differences.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps Float64)
open NumLeanAD

set_option linter.unusedVariables false in
/-- The pullback of `x ↦ ⟪x, y⟫` at `x`, applied to `dr`: synthesized, then an Ops-tier program
(`x` is unused: the function is linear). -/
def pullbackDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun x => x.dot y) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

/-- The extracted program, Ops-tier. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) (dr : R) :
    pullbackDot y x dr = dr • y := rfl

/-- The gradient of `x ↦ ⟪x, y⟫` at `x`. -/
def gradDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) : R^[n] := pullbackDot y x 1

/-- The program `pullbackDot` is the pullback: the same synthesis, as a theorem at the lawful
tier (the engine's output is definitionally `fun x => (x.dot y, fun dr => pullbackDot y x dr)`). -/
theorem gradDot_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}
    (y : R^[n]) :
    letI := rclikeOfRCOps R
    HasRevFDeriv R (fun x : R^[n] => x.dot y)
      (fun x => (x.dot y, fun dr => pullbackDot y x dr)) := by
  data_synth

/-! ## At `Float64` -/

def y3 : Float64^[3] := ⊞[1.0, 2.0, 3.0]
def x3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]

/-- Central finite differences of `x ↦ ⟪x, y⟫` at `x` with the step `h`. -/
def fdGradDot (y x : Float64^[3]) (h : Float64) : Float64^[3] :=
  Tensor.ofFn fun i =>
    let e : Float64^[3] := Tensor.ofFn fun j => if j = i then h else 0
    ((x + e).dot y - (x - e).dot y) / (2 * h)

/-- `max |aᵢ - bᵢ|`. -/
def maxAbsDiff (a b : Float64^[3]) : Float64 := Id.run do
  let mut m : Float64 := 0
  for i in List.finRange 3 do
    let d := Float.abs (a[i] - b[i])
    if d > m then m := d
  return m

/-- info: [1.000000,2.000000,3.000000] -/
#guard_msgs in
#eval gradDot y3 x3

/-- info: [1.000000,2.000000,3.000000] -/
#guard_msgs in
#eval fdGradDot y3 x3 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradDot y3 x3) y3 ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradDot y3 x3) (fdGradDot y3 x3 1e-6) ≤ 1e-6
