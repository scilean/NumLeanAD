module

import NumLeanADNumLean
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `for_all_fast` end to end at `Float64`

The engine's pullback of `x ↦ Σ_i x_i * x_i` written as a `for_all_fast` loop, synthesized under
the lawful assumptions and freed of them (`for_all_simp` first: the `do` block as `forAllInAcc`),
runs at `Float64` against the exact gradient `2 • x` and against central finite differences. The
program is the closure-form tape: the loop runs forward with one closure per iteration, the
pullback runs them from the seed.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

/-- `Σ_i x_i * x_i` as a `for_all_fast` loop. -/
def loopSumSq {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) : R := Id.run do
  let mut s := 0
  for_all_fast i in 0...n do
    s := s + x[i] * x[i]
  return s

set_option linter.unusedVariables false in
/-- The pullback of `loopSumSq` at `x`, applied to `dr`. -/
def pullbackLoopSumSq {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => loopSumSq (Rs := Rs) x) x).2 dr
  rewrite_by
    simp only [loopSumSq, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- The extracted program: the loop runs forward, each iteration's closure pulls back its two
reads into one entry of `dx`; the pullback runs the closures from the seed `(dr, 0)`. -/
example {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) (dr : R) :
    pullbackLoopSumSq x dr =
      (let r := forAllInAcc (0...n) ((0 : R), fun (da : R) (dx : R^[n]) => (da, dx)) fun adf i h =>
        let a := adf.1
        let df := adf.2
        let x₁ := x[(⟨i, h.2⟩ : Fin n)]
        let y₁ := x₁ * x₁
        let y₁ := a + y₁
        (y₁, fun da dx =>
          let dx₂ := da
          let dy₁ := x₁ * da
          let dy₂ := x₁ * da
          let dx₁ := dx.set (⟨i, h.2⟩ : Fin n) (dx[(⟨i, h.2⟩ : Fin n)] + dy₁)
          let dx₁ := dx₁.set (⟨i, h.2⟩ : Fin n) (dx₁[(⟨i, h.2⟩ : Fin n)] + dy₂)
          let r := df dx₂ dx₁
          let da := r.1
          let dx := r.2
          (da, dx))
      let a := r.1
      let df := r.2
      (a, fun dy =>
        let r := df dy 0
        let dx := r.2
        dx)).2 dr := rfl

/-! ## At `Float64` -/

def x4 : Float64^[4] := ⊞[0.5, -1.5, 2.0, 0.25]

/-- info: 6.562500 -/
#guard_msgs in
#eval loopSumSq x4

/-- info: [1.000000,-3.000000,4.000000,0.500000] -/
#guard_msgs in
#eval pullbackLoopSumSq x4 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackLoopSumSq x4 1) ((2 : Float64) • x4) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackLoopSumSq x4 1) (fdGrad (fun x => loopSumSq x) x4 1e-6) ≤ 1e-6
