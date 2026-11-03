module

import NumLeanADNumLean
meta import NumLean

/-!
# `dot` end to end at `Float64`

`gradDot_spec`: the engine synthesizes the pullback of `x ↦ ⟪x, y⟫` at the lawful tier and finds it
definitionally equal to the Ops-tier program `pullbackDot y x dr = dr • y` (the lawful `SMul` of
the rule's witness unfolds to `Tensor.instSMul`). The `#eval`s run `gradDot` at `Float64` against
the exact gradient `y` and central finite differences.

`pullbackDotSynth` is the intended form, the program extracted by `assuming … rewrite_by
simp only [revFDeriv_simproc]`: it fails today, pinned below. The same term in a tactic block
(`DotRuleTest`, `revFDeriv_simproc` on a `letI` statement) succeeds; inside the `assuming`
elaborator the engine's key carries the `RCLike R` instance as a local variable named after the
`letI` binder and the rule's body does not match (`ai/notes/numlean_gaps.md`, "assuming").
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal rclikeOfRCOps Float64)
open NumLeanAD

/-- The pullback of `x ↦ ⟪x, y⟫` at `x`, applied to `dr`: the engine's output transcribed at the
Ops tier (`gradDot_spec` checks it against the synthesis). -/
def pullbackDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) (dr : R) : R^[n] :=
  let _ := x
  dr • y

/-- The gradient of `x ↦ ⟪x, y⟫` at `x`. -/
def gradDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) : R^[n] := pullbackDot y x 1

/-- The program `pullbackDot` is the pullback: the engine's synthesis at the lawful tier is
definitionally `fun x => (x.dot y, fun dr => pullbackDot y x dr)`. -/
theorem gradDot_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}
    (y : R^[n]) :
    letI := rclikeOfRCOps R
    HasRevFDeriv R (fun x : R^[n] => x.dot y)
      (fun x => (x.dot y, fun dr => pullbackDot y x dr)) := by
  data_synth

-- The intended extraction, failing today (see the module docstring).
/--
error: failed to transform
  revFDeriv R fun x => x.dot y
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x.dot y
  NumLeanAD.Tensor.dot.arg_a0a1.HasRevFDerivUpdate_rule: the body does not match
---
error: failed to transform
  revFDeriv R fun x => x.dot y
data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  x.dot y
  NumLeanAD.Tensor.dot.arg_a0a1.HasRevFDerivUpdate_rule: the body does not match
---
error: assuming: the result depends on the assumptions
  (revFDeriv R (fun x => x.dot y) x).2 dr
the instance subterm
  rclikeOfRCOps R
of type
  RCLike R
could not be normalized: no instance outside the assumptions
-/
#guard_msgs in
def pullbackDotSynth {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (y x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfRCOps R) in
    (revFDeriv R (fun x => x.dot y) x).2 dr
  rewrite_by simp only [revFDeriv_simproc]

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
