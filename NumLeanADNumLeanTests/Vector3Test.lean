module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace
meta import NumLean

/-!
# `Vector3` by hand: the target of `derive_ad_structure`

`structure Vector3 (R : Type) where (x y z : R)` gets, written out, what the command generates:
the Ops-tier instances (componentwise), `Vector3.prodEquiv : ProdEquiv K (Vector3 K) (K × K × K)`
(all `rfl`), the Mathlib tier from it (`NormedAddCommGroup`, `NormedSpace`,
`InnerProductSpace`; `AdjointSpace` follows) with `toAdd = instAdd` and friends at instance
transparency, and the `@[data_synth]` rules of the constructor and the projections, proved by
transport along `prodEquiv` from the `Prod` rules. Then the engine differentiates
`fun v => v.x * v.y + v.z` at a generic lawful scalar (`data_synth_trace` pin, the simproc form),
`assuming` turns the pullback into a program over `[RealModelOps R Rs]`, and the program runs at
`Float64` against the exact gradient `(v.y, v.x, 1)` and central finite differences.
-/

open NumLean (RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

-- The `ops_simp` lemmas synthesize their class arguments, so the proofs put `rclikeOfOps R` in
-- scope with `letI`, inlined as the statements have it.
set_option linter.style.haveILetI false
set_option autoImplicit false

-- Mathlib has a `Vector3`; this one lives in the tests' namespace.
namespace NumLeanADNumLeanTests

structure Vector3 (R : Type) where
  x : R
  y : R
  z : R
deriving Repr

namespace Vector3

/-! ### Tier 1: the operations -/

variable {R : Type}

instance instAdd [Add R] : Add (Vector3 R) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance instSub [Sub R] : Sub (Vector3 R) := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
instance instNeg [Neg R] : Neg (Vector3 R) := ⟨fun a => ⟨-a.x, -a.y, -a.z⟩⟩
instance instZero [Zero R] : Zero (Vector3 R) := ⟨⟨0, 0, 0⟩⟩
instance instSMul [Mul R] : SMul R (Vector3 R) := ⟨fun c a => ⟨c * a.x, c * a.y, c * a.z⟩⟩
instance instInhabited [Inhabited R] : Inhabited (Vector3 R) := ⟨⟨default, default, default⟩⟩

theorem add_def [Add R] (a b : Vector3 R) : a + b = ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩ := rfl
theorem zero_def [Zero R] : (0 : Vector3 R) = ⟨0, 0, 0⟩ := rfl
theorem smul_def [Mul R] (c : R) (a : Vector3 R) : c • a = ⟨c * a.x, c * a.y, c * a.z⟩ := rfl

-- The engine seeds the pullback's accumulator with `0`, so the first update of a field reads
-- `(0 : Vector3 R).x`; `ops_simp` reads the field of `0` (then `zero_add`).
@[ops_simp] theorem x_zero [Zero R] : (0 : Vector3 R).x = 0 := rfl
@[ops_simp] theorem y_zero [Zero R] : (0 : Vector3 R).y = 0 := rfl
@[ops_simp] theorem z_zero [Zero R] : (0 : Vector3 R).z = 0 := rfl

/-! ### Tier 2: the Mathlib instances, through the product -/

variable (K : Type) [RCLike K]

/-- The equivalence with the product of the fields. -/
def prodEquiv : ProdEquiv K (Vector3 K) (K × K × K) where
  toFun v := (v.x, v.y, v.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl
  map_zero := rfl
  map_neg _ := rfl
  map_sub _ _ := rfl
  map_smul _ _ := rfl

noncomputable instance : NormedAddCommGroup (Vector3 K) := (prodEquiv K).normedAddCommGroup
noncomputable instance : NormedSpace K (Vector3 K) := (prodEquiv K).normedSpace
noncomputable instance : InnerProductSpace K (Vector3 K) := (prodEquiv K).innerProductSpace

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

/-! ### Tier 3: the rules, transported from the `Prod` rules -/

variable {K}

@[data_synth]
theorem x.arg_self.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv K (fun v : Vector3 K => v.x) (fun v dv => (v.x, dv.x)) :=
  hasFwdFDeriv_from_hasFwdFDeriv
    (HasFwdFDeriv.comp_rule Prod.fst.arg_self.HasFwdFDeriv_proj_rule
      (prodEquiv K).hasFwdFDeriv_toFun) rfl

@[data_synth]
theorem x.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun v : Vector3 K => v.x) (fun v => (v.x, fun dr => ⟨dr, 0, 0⟩)) :=
  hasRevFDeriv_from_hasRevFDeriv
    (HasRevFDeriv.comp_rule (prodEquiv K).toFun Prod.fst (prodEquiv K).hasRevFDeriv_toFun
      Prod.fst.arg_self.HasRevFDeriv_simple_rule) rfl

@[data_synth]
theorem x.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K (fun v : Vector3 K => v.x)
      (fun v => (v.x, fun dr dv => { dv with x := dv.x + dr })) :=
  hasRevFDerivUpdate_of_hasRevFDeriv (x.arg_self.HasRevFDeriv_simple_rule (K := K)) (fun _ => rfl)
    (fun _ _ _ => by simp only [add_def, add_zero])

@[data_synth]
theorem y.arg_self.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv K (fun v : Vector3 K => v.y) (fun v dv => (v.y, dv.y)) :=
  hasFwdFDeriv_from_hasFwdFDeriv
    (HasFwdFDeriv.comp_rule
      (HasFwdFDeriv.comp_rule Prod.fst.arg_self.HasFwdFDeriv_proj_rule
        Prod.snd.arg_self.HasFwdFDeriv_proj_rule)
      (prodEquiv K).hasFwdFDeriv_toFun) rfl

@[data_synth]
theorem y.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun v : Vector3 K => v.y) (fun v => (v.y, fun dr => ⟨0, dr, 0⟩)) :=
  hasRevFDeriv_from_hasRevFDeriv
    (HasRevFDeriv.comp_rule (prodEquiv K).toFun (fun p => p.2.1) (prodEquiv K).hasRevFDeriv_toFun
      (HasRevFDeriv.comp_rule Prod.snd Prod.fst Prod.snd.arg_self.HasRevFDeriv_simple_rule
        Prod.fst.arg_self.HasRevFDeriv_simple_rule)) rfl

@[data_synth]
theorem y.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K (fun v : Vector3 K => v.y)
      (fun v => (v.y, fun dr dv => { dv with y := dv.y + dr })) :=
  hasRevFDerivUpdate_of_hasRevFDeriv (y.arg_self.HasRevFDeriv_simple_rule (K := K)) (fun _ => rfl)
    (fun _ _ _ => by simp only [add_def, add_zero])

@[data_synth]
theorem z.arg_self.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv K (fun v : Vector3 K => v.z) (fun v dv => (v.z, dv.z)) :=
  hasFwdFDeriv_from_hasFwdFDeriv
    (HasFwdFDeriv.comp_rule
      (HasFwdFDeriv.comp_rule Prod.snd.arg_self.HasFwdFDeriv_proj_rule
        Prod.snd.arg_self.HasFwdFDeriv_proj_rule)
      (prodEquiv K).hasFwdFDeriv_toFun) rfl

@[data_synth]
theorem z.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun v : Vector3 K => v.z) (fun v => (v.z, fun dr => ⟨0, 0, dr⟩)) :=
  hasRevFDeriv_from_hasRevFDeriv
    (HasRevFDeriv.comp_rule (prodEquiv K).toFun (fun p => p.2.2) (prodEquiv K).hasRevFDeriv_toFun
      (HasRevFDeriv.comp_rule Prod.snd Prod.snd Prod.snd.arg_self.HasRevFDeriv_simple_rule
        Prod.snd.arg_self.HasRevFDeriv_simple_rule)) rfl

@[data_synth]
theorem z.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K (fun v : Vector3 K => v.z)
      (fun v => (v.z, fun dr dv => { dv with z := dv.z + dr })) :=
  hasRevFDerivUpdate_of_hasRevFDeriv (z.arg_self.HasRevFDeriv_simple_rule (K := K)) (fun _ => rfl)
    (fun _ _ _ => by simp only [add_def, add_zero])

variable {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]

omit [AdjointSpace K X] in
@[data_synth]
theorem mk.arg_a0a1a2.HasFwdFDeriv_comp_rule (f g h : X → K) {f' g' h'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') (hh : HasFwdFDeriv K h h') :
    HasFwdFDeriv K (fun w => Vector3.mk (f w) (g w) (h w))
      (fun w dw =>
        let' (a, da) := f' w dw
        let' (b, db) := g' w dw
        let' (c, dc) := h' w dw
        (⟨a, b, c⟩, ⟨da, db, dc⟩)) :=
  hasFwdFDeriv_from_hasFwdFDeriv
    (HasFwdFDeriv.comp_rule (f := (prodEquiv K).invFun) (prodEquiv K).hasFwdFDeriv_invFun
      (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hf (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hg hh)))
    rfl

@[data_synth]
theorem mk.arg_a0a1a2.HasRevFDeriv_comp_rule (f g h : X → K) {f' g' h'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') (hh : HasRevFDerivUpdate K h h') :
    HasRevFDeriv K (fun w => Vector3.mk (f w) (g w) (h w))
      (fun w =>
        let' (a, df') := f' w
        let' (b, dg') := g' w
        let' (c, dh') := h' w
        (⟨a, b, c⟩, fun dv =>
          let dw := df' dv.x
          let dw := dg' dv.y dw
          let dw := dh' dv.z dw
          dw)) :=
  hasRevFDeriv_from_hasRevFDeriv
    (HasRevFDeriv.comp_rule (fun w => (f w, g w, h w)) (prodEquiv K).invFun
      (Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule f (fun w => (g w, h w)) hf
        (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule g h hg hh))
      (prodEquiv K).hasRevFDeriv_invFun)
    rfl

@[data_synth]
theorem mk.arg_a0a1a2.HasRevFDerivUpdate_comp_rule (f g h : X → K) {f' g' h'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g')
    (hh : HasRevFDerivUpdate K h h') :
    HasRevFDerivUpdate K (fun w => Vector3.mk (f w) (g w) (h w))
      (fun w =>
        let' (a, df') := f' w
        let' (b, dg') := g' w
        let' (c, dh') := h' w
        (⟨a, b, c⟩, fun dv dw =>
          let dw := df' dv.x dw
          let dw := dg' dv.y dw
          let dw := dh' dv.z dw
          dw)) :=
  hasRevFDerivUpdate_from_hasRevFDerivUpdate
    (HasRevFDerivUpdate.comp_rule (fun w => (f w, g w, h w)) (prodEquiv K).invFun
      (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule f (fun w => (g w, h w)) hf
        (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule g h hg hh))
      (prodEquiv K).hasRevFDeriv_invFun)
    rfl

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
    let dx := { x := Vector3.x 0, y := Vector3.y 0 + dy₁, z := Vector3.z 0 };
    let dx := { x := dx.x + dy₂, y := dx.y, z := dx.z };
    let dx := { x := dx.x, y := dx.y, z := dx.z + dy };
    dx)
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
