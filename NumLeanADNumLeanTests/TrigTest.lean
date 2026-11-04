module

import NumLeanADNumLean
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `sin`, `cos`, `tanh` end to end at `Float64`

The engine's pullbacks of `sin`, `cos`, `tanh`, synthesized under the lawful assumptions and freed
of them, run at `Float64` against the exact derivatives and against central finite differences
(`tanh` at `0.3`, well inside its range: `tanh' 0.3 ≈ 0.915`).

The functions are read off a one-entry tensor (`fun x : R^[1] => ROps.sin x[(0 : Fin 1)]`; the
literal `0` alone is a `ℕ` index, G7): a `simple` rule at the domain `R` does not match under
`assuming`, where the `RCLike R` of the key is the assumed local instance and not the rule's
`rclikeOfOps R` (`ai/notes/numlean_gaps.md`, E6); the scalar forms and the compositions
(`sin (x * x)`, `tanh (x * x)`) are pinned through the simproc in `TrigRuleTest.lean`.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.unusedVariables false in
/-- The pullback of `sin x[(0 : Fin 1)]` at `x`, applied to `dr`. -/
def pullbackSin {R Rs : Type} [RealModelOps R Rs] (x : R^[1]) (dr : R) : R^[1] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[1] => ROps.sin x[(0 : Fin 1)]) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * cos x[(0 : Fin 1)]` at the entry. -/
example {R Rs : Type} [RealModelOps R Rs] (x : R^[1]) (dr : R) :
    pullbackSin x dr = Tensor.set 0 0 (dr * ROps.cos x[(0 : Fin 1)]) := rfl

set_option linter.unusedVariables false in
/-- The pullback of `cos x[(0 : Fin 1)]` at `x`, applied to `dr`. -/
def pullbackCos {R Rs : Type} [RealModelOps R Rs] (x : R^[1]) (dr : R) : R^[1] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[1] => ROps.cos x[(0 : Fin 1)]) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * -sin x[(0 : Fin 1)]`. -/
example {R Rs : Type} [RealModelOps R Rs] (x : R^[1]) (dr : R) :
    pullbackCos x dr = Tensor.set 0 0 (dr * -ROps.sin x[(0 : Fin 1)]) := rfl

set_option linter.unusedVariables false in
/-- The pullback of `tanh x[(0 : Fin 1)]` at `x`, applied to `dr`. -/
def pullbackTanh {R Rs : Type} [RealModelOps R Rs] (x : R^[1]) (dr : R) : R^[1] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x : R^[1] => ROps.tanh x[(0 : Fin 1)]) x).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program: `dr * (1 - t * t)` with `t := tanh x[(0 : Fin 1)]`. -/
example {R Rs : Type} [RealModelOps R Rs] (x : R^[1]) (dr : R) :
    pullbackTanh x dr =
      Tensor.set 0 0 (dr * (1 - ROps.tanh x[(0 : Fin 1)] * ROps.tanh x[(0 : Fin 1)])) := rfl

/-! ## At `Float64` -/

def x1 : Float64^[1] := ⊞[0.3]

/-- info: [0.955336] -/
#guard_msgs in
#eval pullbackSin x1 1

/-- info: [-0.295520] -/
#guard_msgs in
#eval pullbackCos x1 1

/-- info: [0.915137] -/
#guard_msgs in
#eval pullbackTanh x1 1

/-- info: true -/
#guard_msgs in
#eval Float.abs ((pullbackSin x1 1)[0] - ROps.cos (0.3 : Float64)) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval Float.abs ((pullbackTanh x1 1)[0] - 1 / (ROps.cosh (0.3 : Float64) ^ 2)) ≤ 1e-15

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackSin x1 1) (fdGrad (fun x => ROps.sin x[(0 : Fin 1)]) x1 1e-6) ≤ 1e-9

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackCos x1 1) (fdGrad (fun x => ROps.cos x[(0 : Fin 1)]) x1 1e-6) ≤ 1e-9

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackTanh x1 1) (fdGrad (fun x => ROps.tanh x[(0 : Fin 1)]) x1 1e-6) ≤ 1e-9

