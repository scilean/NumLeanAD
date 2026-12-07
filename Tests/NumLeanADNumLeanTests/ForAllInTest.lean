/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `for_all_fast` end to end at `Float64`

The engine's pullback of `x ↦ Σ_i x_i * x_i` written as a `for_all_fast` loop, synthesized under
the lawful assumptions and freed of them (`for_all_simp` first: the `do` block as `forAllInAcc`),
runs at `Float64` against the exact gradient `2 • x` and against central finite differences. The
program is the closure-form tape: the loop runs forward with one closure per iteration, the
pullback runs them from the seed. Then a loop with two mutable variables (`Σ_i x_i + Π_i x_i`, an
`MProd` state, `Rules/MProd.lean`), its program printed and checked the same way.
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

/-! ## Two mutable variables -/

/-- `Σ_i x_i + Π_i x_i` with two mutable variables (an `MProd` state). -/
def loopSumProd {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) : R := Id.run do
  let mut s : R := 0
  let mut p : R := 1
  for_all_fast i in 0...n do
    s := s + x[i]
    p := p * x[i]
  return s + p

set_option linter.unusedVariables false in
/-- The pullback of `loopSumProd` at `x`, applied to `dr`. -/
def pullbackLoopSumProd {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => loopSumProd (Rs := Rs) x) x).2 dr
  rewrite_by
    simp only [loopSumProd, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-! The extracted program: the state `⟨s, p⟩` a virtual value (E36: the engine sees through `MProd`), each iteration writing two entries of `dx` in place. The loop's result is used as `a.1 + a.2`,
so the engine let-binds it (E16) and the pullback seeds the loop once with `(dr, dr)`.
-/

/--
info: private def pullbackLoopSumProd : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} x dr =>
  (have x :=
        forAllInAcc (0...n) (⟨0, 1⟩, fun da dx => (da, dx)) fun adf i h =>
          have a := adf.1;
          have df := adf.2;
          have x₁ := a.fst;
          have x₁_1 := x[⟨i, ⋯⟩];
          have y₁ := x₁ + x₁_1;
          have x₁ := a.snd;
          have y₁_1 := x₁ * x₁_1;
          (⟨y₁, y₁_1⟩, fun da dx =>
            have dy := da.fst;
            have dz := da.snd;
            have dx₂₁ := dy;
            have dx₁ := dx.set ⟨i, ⋯⟩ (dx[⟨i, ⋯⟩] + dy);
            have dy₁ := x₁ * dz;
            have dy₂ := x₁_1 * dz;
            have dx₁ := dx₁.set ⟨i, ⋯⟩ (dx₁[⟨i, ⋯⟩] + dy₁);
            have dx₂₂ := dy₂;
            have x := df ⟨dx₂₁, dx₂₂⟩ dx₁;
            have da := x.1;
            have dx := x.2;
            (da, dx));
      have a := x.1;
      have df := x.2;
      have y₁ := a.fst;
      have y₁_1 := a.snd;
      have y₁ := y₁ + y₁_1;
      (y₁, fun dy =>
        have x := df ⟨dy, dy⟩ 0;
        have dx := x.2;
        dx)).2
    dr
-/
#guard_msgs in
#print pullbackLoopSumProd

/-- info: 0.875000 -/
#guard_msgs in
#eval loopSumProd x4

-- `∂/∂x_i (Σ x + Π x) = 1 + Π_{j ≠ i} x_j`, `Π x = −0.375`.
/-- info: [0.250000,1.250000,0.812500,-0.500000] -/
#guard_msgs in
#eval pullbackLoopSumProd x4 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackLoopSumProd x4 1) (fdGrad (fun x => loopSumProd x) x4 1e-6) ≤ 1e-6

/-! A tensor passed through the state of a fold (E35): the step's primal reads one entry, and its
pullback must not build a cotangent of the size of the tensor. The rule seeds the state's cotangent
with `0 : R^[n] × R`; its projections are zeros (`Emit.zeroProj?`), `ops_simp` removes `0 + dy`, and
the pullback writes one entry of `dy` per step: no `0.1`, no full-size add in the fold. -/

/-- `Σ_i x_i`, the tensor in the fold's state. -/
def foldPassThrough {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) : R :=
  (Fin.foldl n (fun (s : R^[n] × R) i => (s.1, s.2 + s.1[i])) (x, (0 : R))).2

set_option linter.unusedVariables false in
/-- The pullback of `foldPassThrough` at `x`, applied to `dr`. -/
def pullbackFoldPassThrough {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => foldPassThrough (Rs := Rs) x) x).2 dr
  rewrite_by
    simp -zeta only [foldPassThrough]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def pullbackFoldPassThrough : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} x dr =>
  (have x :=
        Fin.foldl n
          (fun adf i =>
            have a := adf.1;
            have df := adf.2;
            have x₁ := a.1;
            have x₁_1 := a.2;
            have x₁_2 := x₁[i];
            have y₁ := x₁_1 + x₁_2;
            ((x₁, y₁), fun da dx =>
              have dy := da.1;
              have dz := da.2;
              have dx₂₁ := dy;
              have dx₂₂ := dz;
              have dx₂₁ := dx₂₁.set i (dx₂₁[i] + dz);
              have x := df (dx₂₁, dx₂₂) dx;
              have da := x.1;
              have dx := x.2;
              (da, dx)))
          ((x, 0), fun da dx => (da, dx));
      have a := x.1;
      have df := x.2;
      have x₁ := a.2;
      (x₁, fun dy =>
        have x := df (0, dy) 0;
        have da := x.1;
        have dx := x.2;
        have dy := da.1;
        have dx := dx + dy;
        dx)).2
    dr
-/
#guard_msgs in
#print pullbackFoldPassThrough

/-- info: [1.000000,1.000000,1.000000,1.000000] -/
#guard_msgs in
#eval pullbackFoldPassThrough x4 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackFoldPassThrough x4 1) (fdGrad (fun x => foldPassThrough x) x4 1e-6) ≤ 1e-6

/-! A tensor among two mutable variables (E36): one entry written per step, as for a `Prod` state. -/

/-- `Σ_i x_i`, the tensor passed through the loop's `MProd` state. -/
def loopPassThrough {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) : R := Id.run do
  let mut y := x
  let mut s : R := 0
  for_all_fast i in 0...n do
    s := s + y[i]
    y := y
  return s

set_option linter.unusedVariables false in
/-- The pullback of `loopPassThrough` at `x`, applied to `dr`. -/
def pullbackLoopPassThrough {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (x : R^[n]) (dr : R) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => loopPassThrough (Rs := Rs) x) x).2 dr
  rewrite_by
    simp only [loopPassThrough, for_all_simp]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/-- info: [1.000000,1.000000,1.000000,1.000000] -/
#guard_msgs in
#eval pullbackLoopPassThrough x4 1

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (pullbackLoopPassThrough x4 1) (fdGrad (fun x => loopPassThrough x) x4 1e-6) ≤ 1e-6
