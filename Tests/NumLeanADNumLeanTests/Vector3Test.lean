/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace
meta import NumLean

/-!
# `Vector3` through `derive_ad_structure`

`structure Vector3 (R : Type) where (x y z : R)` gets from `derive_ad_structure Vector3
(scalar := R)` the Ops-tier instances (componentwise), `Vector3.prodEquiv : ProdEquiv R
(Vector3 R) (R × R × R)` (all `rfl`), the Mathlib tier from it (`NormedAddCommGroup`,
`NormedSpace`, `InnerProductSpace`; `AdjointSpace` follows) with `toAdd = instAdd` and friends
at instance transparency, and the `@[data_synth]` rules of the constructor and the projections,
transported along `prodEquiv` from the `Prod` rules; the generated names are pinned with
`#check`. Then the engine differentiates `fun v => v.x * v.y + v.z` at a generic lawful scalar
(`data_synth_trace` pin, the simproc form), `assuming` turns the pullback into a program over
`[RealModelOps R Rs]`, and the program runs at `Float64` against the exact gradient
`(v.y, v.x, 1)` and central finite differences. The hand-written version of the same
declarations is in the file's history.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

-- The `ops_simp` lemmas synthesize their class arguments, so the proofs put `rclikeOfOps R` in
-- scope with `letI`, inlined as the statements have it.
set_option linter.style.haveILetI false
set_option autoImplicit false

-- Mathlib has a `Vector3`; this one lives in the tests' namespace.
namespace NumLeanADNumLeanTests

open NumLean (AdjointSpace)

structure Vector3 (R : Type) where
  x : R
  y : R
  z : R
deriving Repr

derive_ad_structure Vector3 (scalar := R)

namespace Vector3

/-! ### Tier 1: the operations -/

/-- info: @instAdd : {R : Type} → [Add R] → Add (Vector3 R) -/
#guard_msgs in #check @instAdd

/-- info: @instSMul : {R : Type} → [Mul R] → SMul R (Vector3 R) -/
#guard_msgs in #check @instSMul

/-- info: @add_def : ∀ {R : Type} [inst : Add R] (a b : Vector3 R), a + b = { x := a.x + b.x, y := a.y + b.y, z := a.z + b.z } -/
#guard_msgs in #check @add_def

/-- info: @x_zero : ∀ {R : Type} [inst : Zero R], x 0 = 0 -/
#guard_msgs in #check @x_zero

example {R : Type} [Add R] (a b : Vector3 R) : a + b = ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩ := rfl
example {R : Type} [Mul R] (c : R) (a : Vector3 R) : c • a = ⟨c * a.x, c * a.y, c * a.z⟩ := rfl

/-! ### Tier 2: the Mathlib instances, through the product -/

variable (K : Type) [RCLike K]

/-- info: @prodEquiv : {R : Type} → [inst : RCLike R] → ProdEquiv R (Vector3 R) (R × R × R) -/
#guard_msgs in #check @prodEquiv

/-- info: @instNormedAddCommGroup : {R : Type} → [RCLike R] → NormedAddCommGroup (Vector3 R) -/
#guard_msgs in #check @instNormedAddCommGroup

noncomputable example : NormedSpace K (Vector3 K) := inferInstance
noncomputable example : InnerProductSpace K (Vector3 K) := inferInstance
noncomputable example : AdjointSpace K (Vector3 K) := inferInstance

/-- The two tiers coincide: the operations of the Mathlib instances are the tier-1 ones. -/
example : (inferInstance : NormedAddCommGroup (Vector3 K)).toAdd = instAdd := by
  with_reducible_and_instances rfl
example : (inferInstance : NormedAddCommGroup (Vector3 K)).toZero = instZero := by
  with_reducible_and_instances rfl
example : (inferInstance : NormedAddCommGroup (Vector3 K)).toNeg = instNeg := by
  with_reducible_and_instances rfl
example : (inferInstance : NormedAddCommGroup (Vector3 K)).toSub = instSub := by
  with_reducible_and_instances rfl
example : (inferInstance : NormedSpace K (Vector3 K)).toSMul = instSMul := by
  with_reducible_and_instances rfl

/-- The inner product is the sum of the fields', the norm the `L₂` one. -/
example (a b : Vector3 K) :
    inner K a b = inner K a.x b.x + (inner K a.y b.y + inner K a.z b.z) := rfl
example (a : Vector3 K) :
    ‖a‖ = √(RCLike.re (inner K a.x a.x + (inner K a.y a.y + inner K a.z a.z))) := rfl

/-! ### Tier 3: the rules -/

/--
info: @x.arg_self.HasRevFDeriv_simple_rule : ∀ {R : Type} [inst : RCLike R],
  HasRevFDeriv R (fun v => v.x) fun v => (v.x, fun dr => { x := dr, y := 0, z := 0 })
-/
#guard_msgs in #check @x.arg_self.HasRevFDeriv_simple_rule

/--
info: @y.arg_self.HasRevFDerivUpdate_simple_rule : ∀ {R : Type} [inst : RCLike R],
  HasRevFDerivUpdate R (fun v => v.y) fun v => (v.y, fun dr dv => { x := dv.x, y := dv.y + dr, z := dv.z })
-/
#guard_msgs in #check @y.arg_self.HasRevFDerivUpdate_simple_rule

/--
info: @z.arg_self.HasFwdFDeriv_simple_rule : ∀ {R : Type} [inst : RCLike R],
  HasFwdFDeriv R (fun v => v.z) fun v dv => (v.z, dv.z)
-/
#guard_msgs in #check @z.arg_self.HasFwdFDeriv_simple_rule

/--
info: @mk.arg_a0a1a2.HasRevFDerivUpdate_comp_rule : ∀ {R : Type} [inst : RCLike R] {W : Type} [inst_1 : NormedAddCommGroup W]
  [inst_2 : NormedSpace R W] [inst_3 : Inner R W] [inst_4 : AdjointSpace R W] (f0 f1 f2 : W → R)
  {f0' f1' f2' : W → R × (R → W → W)},
  HasRevFDerivUpdate R f0 f0' →
    HasRevFDerivUpdate R f1 f1' →
      HasRevFDerivUpdate R f2 f2' →
        HasRevFDerivUpdate R (fun w => { x := f0 w, y := f1 w, z := f2 w }) fun w =>
          have x := f0' w;
          have y0 := x.1;
          have dy0 := x.2;
          have x := f1' w;
          have y1 := x.1;
          have dy1 := x.2;
          have x := f2' w;
          have y2 := x.1;
          have dy2 := x.2;
          ({ x := y0, y := y1, z := y2 }, fun dv dw =>
            have dw := dy0 dv.x dw;
            have dw := dy1 dv.y dw;
            have dw := dy2 dv.z dw;
            dw)
-/
#guard_msgs in #check @mk.arg_a0a1a2.HasRevFDerivUpdate_comp_rule

end Vector3

/-! ## The engine at a generic lawful scalar -/

section Engine

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun v : Vector3 R => v.x * v.y + v.z) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun v : Vector3 R => v.x * v.y + v.z) f' := ⟨_, by data_synth⟩

/-- The reverse output through the simproc and `ops_simp` (the lets and the projections of the
structure literals are reduced, the fields of `0` read): the gradient `(v.y, v.x, 1)` times
`dr`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun v : Vector3 R => v.x * v.y + v.z)) =
    (letI := rclikeOfOps R; fun v => (v.x * v.y + v.z, fun dr => ⟨v.y * dr, v.x * dr, dr⟩)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun v : Vector3 R => v.x * v.y + v.z)) =
    (letI := rclikeOfOps R; fun v dv => (v.x * v.y + v.z, v.x * dv.y + v.y * dv.x + dv.z)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw output (`data_synth_trace`): every field read pulls back through the update
-- rule (`{ dx with y := dx.y + dy₁ }`, printed as a full literal), the first one on the seed `0`.
/--
info: fun v =>
  let y₁ := v.x;
  let y₁_1 := v.y;
  let y₁_2 := y₁ * y₁_1;
  let y₁_3 := v.z;
  let y₁_4 := y₁_2 + y₁_3;
  (y₁_4, fun dy =>
    let dy₁ := (starRingEnd R) y₁ • dy;
    let dy₂ := (starRingEnd R) y₁_1 • dy;
    { x := dy₂, y := dy₁, z := dy })
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun v : Vector3 R => v.x * v.y + v.z) f' := ⟨_, by data_synth_trace⟩

end Engine

/-! ## The program over `[RealModelOps R Rs]`, at `Float64` -/

/-- The pullback of `v ↦ v.x * v.y + v.z` at `v`, applied to `dr`: synthesized, then an Ops-tier
program. -/
def pullbackV3 {R Rs : Type} [RealModelOps R Rs] (v : Vector3 R) (dr : R) : Vector3 R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun v : Vector3 R => v.x * v.y + v.z) v).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The gradient. -/
def gradV3 {R Rs : Type} [RealModelOps R Rs] (v : Vector3 R) : Vector3 R := pullbackV3 v 1

/-- The extracted program, Ops-tier. -/
example {R Rs : Type} [RealModelOps R Rs] (v : Vector3 R) (dr : R) :
    pullbackV3 v dr = ⟨v.y * dr, v.x * dr, dr⟩ := rfl

/-- The program is the pullback: the same synthesis and normalization as a theorem at the lawful
tier (`by data_synth` alone would not do: the raw output's `0 + dy` is not definitionally `dy`
at a generic scalar; the simproc and `ops_simp` normalize it as `assuming` did). -/
theorem gradV3_spec {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] :
    letI := rclikeOfOps R
    revFDeriv R (fun v : Vector3 R => v.x * v.y + v.z) =
      fun v => (v.x * v.y + v.z, fun dr => pullbackV3 v dr) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]
  rfl

/-- Central finite differences of `f` at `v` with the step `h`. -/
def fdGradV3 (f : Vector3 Float64 → Float64) (v : Vector3 Float64) (h : Float64) :
    Vector3 Float64 :=
  ⟨(f { v with x := v.x + h } - f { v with x := v.x - h }) / (2 * h),
    (f { v with y := v.y + h } - f { v with y := v.y - h }) / (2 * h),
    (f { v with z := v.z + h } - f { v with z := v.z - h }) / (2 * h)⟩

/-- `max |aᵢ - bᵢ|` over the fields. -/
def maxAbsDiffV3 (a b : Vector3 Float64) : Float64 :=
  max (Float.abs (a.x - b.x)) (max (Float.abs (a.y - b.y)) (Float.abs (a.z - b.z)))

def v0 : Vector3 Float64 := ⟨0.5, -1.0, 2.0⟩

/-- info: { x := -1.000000, y := 0.500000, z := 1.000000 } -/
#guard_msgs in
#eval gradV3 v0

/-- info: true -/
#guard_msgs in
#eval maxAbsDiffV3 (gradV3 v0) ⟨v0.y, v0.x, 1⟩ ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiffV3 (gradV3 v0) (fdGradV3 (fun v => v.x * v.y + v.z) v0 1e-6) ≤ 1e-6

end NumLeanADNumLeanTests

/-! ### The engine sees through the structure (E36) -/

section Loop

variable {R Rs : Type} [RealModelOps R Rs]

/-- `n • (v.x * v.z)`, the structure passed through a fold's state, two of its fields read. -/
def foldVector3 (n : ℕ) (v : Vector3 R) : R :=
  (Fin.foldl n (fun (s : Vector3 R × R) _ => (s.1, s.2 + s.1.x * s.1.z)) (v, (0 : R))).2

set_option linter.unusedVariables false in
/-- The pullback of `foldVector3` at `v`, applied to `1`. -/
def pullbackFoldVector3 (n : ℕ) (v : Vector3 R) : Vector3 R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun v => foldVector3 n v) v).2 1
  rewrite_by
    simp -zeta only [foldVector3]
    simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def pullbackFoldVector3 : {R Rs : Type} →
  [RealModelOps R Rs] → ℕ → NumLeanADNumLeanTests.Vector3 R → NumLeanADNumLeanTests.Vector3 R :=
fun {R Rs} [RealModelOps R Rs] n v =>
  (have x :=
        Fin.foldl n
          (fun adf i =>
            have a := adf.1;
            have df := adf.2;
            have x₁ := a.1;
            have x₁_1 := a.2;
            have x₁_2 := x₁.x;
            have x₁_3 := x₁.z;
            have y₁ := x₁_2 * x₁_3;
            have y₁ := x₁_1 + y₁;
            ((x₁, y₁), fun da dx =>
              have dy := da.1;
              have dz := da.2;
              have dx₂₁ := dy;
              have dx₂₂ := dz;
              have dy₁ := x₁_2 * dz;
              have dy₂ := x₁_3 * dz;
              have dx₂₁₁ := dx₂₁.x;
              have dx₂₁₂ := dx₂₁.y;
              have dx₂₁₃ := dx₂₁.z + dy₁;
              have dx₂₁₁ := dx₂₁₁ + dy₂;
              have x := df ({ x := dx₂₁₁, y := dx₂₁₂, z := dx₂₁₃ }, dx₂₂) dx;
              have da := x.1;
              have dx := x.2;
              (da, dx)))
          ((v, 0), fun da dx => (da, dx));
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
    1
-/
#guard_msgs in
#print pullbackFoldVector3

end Loop

-- `∂/∂x = n z`, `∂/∂z = n x`; `v0 = ⟨0.5, -1, 2⟩`.
/-- info: { x := 6.000000, y := 0.000000, z := 1.500000 } -/
#guard_msgs in
#eval pullbackFoldVector3 (R := Float64) 3 v0
