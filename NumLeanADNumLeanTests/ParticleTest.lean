module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `Particle` over a module, through `derive_ad_structure` with a fresh scalar

`structure Particle (X : Type) where (pos vel : X)` names no scalar;
`derive_ad_structure Particle (scalar := R)` generates every declaration over `{R : Type}
[RCLike R]` and `{X : Type} [NormedAddCommGroup X] [NormedSpace R X] [Inner R X] [AdjointSpace R X]` (Ops
tier: `[Add X]`, …, `[SMul R X]`), as the engine's `Prod` rules are generic over `X × Y`. The
tensor field is an instantiation: at `X := R^[3]` and a generic lawful scalar `R` the engine
differentiates `fun p => p.pos.dot p.vel` (gradient `(vel, pos)`), `assuming` produces a program
over `[RealModelOps R Rs]`, run at `Float64` against the exact gradient and finite differences.
-/

open NumLean (AdjointSpace HasAdjoint adjoint hasAdjoint_id hasAdjoint_zero inner_prod_def
  inner_pi_def)

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false
set_option autoImplicit false

namespace NumLeanADNumLeanTests

structure Particle (X : Type) where
  pos : X
  vel : X
deriving Repr

derive_ad_structure Particle (scalar := R)

namespace Particle

/-- info: @instSMul : {X R : Type} → [SMul R X] → SMul R (Particle X) -/
#guard_msgs in #check @instSMul

/--
info: @instNormedAddCommGroup : {X R : Type} →
  [inst : RCLike R] →
    [inst_1 : NormedAddCommGroup X] → [inst_2 : NormedSpace R X] → [Inner R X] [AdjointSpace R X] → NormedAddCommGroup (Particle X)
-/
#guard_msgs in #check @instNormedAddCommGroup

/--
info: @pos.arg_self.HasRevFDerivUpdate_simple_rule : ∀ {X R : Type} [inst : RCLike R] [inst_1 : NormedAddCommGroup X]
  [inst_2 : NormedSpace R X] [Inner R X] [inst_3 : AdjointSpace R X],
  HasRevFDerivUpdate R (fun v => v.pos) fun v => (v.pos, fun dr dv => { pos := dv.pos + dr, vel := dv.vel })
-/
#guard_msgs in #check @pos.arg_self.HasRevFDerivUpdate_simple_rule

variable {K X : Type} [RCLike K] [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]

/-- The two tiers coincide. -/
example : (instNormedAddCommGroup (R := K) (X := X)).toAdd = instAdd := by
  with_reducible_and_instances rfl
example : (instNormedSpace (R := K) (X := X)).toSMul = instSMul := by
  with_reducible_and_instances rfl

end Particle

/-! ## The engine at a generic lawful scalar, `X := R^[3]` -/

section Engine

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun p : Particle (R^[3]) => p.pos.dot p.vel) f' := ⟨_, by data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun p : Particle (R^[3]) => p.pos.dot p.vel) f' := ⟨_, by data_synth⟩

/-- The reverse output through the simproc and `ops_simp`: the gradient `(vel, pos)` times `dr`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun p : Particle (R^[3]) => p.pos.dot p.vel)) =
    (letI := rclikeOfOps R; fun p => (p.pos.dot p.vel, fun dr => ⟨dr • p.vel, dr • p.pos⟩)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- A particle built from one vector, through the simproc (the `let` is reduced before the engine
runs, so the projections apply to the literal and the constructor rule is not needed). -/
example : (letI := rclikeOfOps R;
    revFDeriv R (fun v : R^[3] => let p : Particle (R^[3]) := ⟨v, v + v⟩; p.pos.dot p.vel)) =
    (letI := rclikeOfOps R; fun v => (v.dot (v + v), fun dr => dr • v + dr • v + dr • (v + v))) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

-- The engine alone on the `let` form: `let_rule` introduces the intermediate type
-- `Particle (R^[3])`, whose `NormedAddCommGroup` instance takes the scalar `R` as an argument that
-- the type does not determine; the goal's `letI := rclikeOfOps R` is inlined, not a local
-- instance, so the synthesis has no `RCLike ?R` to pick `R` from (`numlean_gaps.md`, E8). Under
-- `assuming` the let-bound assumption is a local instance and the same program is extracted below.
/--
error: data_synth: failed to synthesize
  NormedAddCommGroup (Particle (R^[3]))
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun v : R^[3] => let p : Particle (R^[3]) := ⟨v, v + v⟩; p.pos.dot p.vel)
      f' :=
  ⟨_, by data_synth⟩

-- The engine's raw output (`data_synth_trace`): the `dot` rule's pullback, then one field update
-- each, the first on the seed `0`.
/--
info: fun p =>
  let y₁ := p.pos;
  let y₁_1 := p.vel;
  let y₁_2 := y₁.dot y₁_1;
  (y₁_2, fun dy =>
    let dz := dy • y₁;
    let dy := dy • y₁_1;
    let dx := { pos := Particle.pos 0, vel := Particle.vel 0 + dz };
    let dx := { pos := dx.pos + dy, vel := dx.vel };
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun p : Particle (R^[3]) => p.pos.dot p.vel) f' := ⟨_, by data_synth_trace⟩

end Engine

/-! ## The program over `[RealModelOps R Rs]`, at `Float64` -/

/-- The pullback of `p ↦ ⟪p.pos, p.vel⟫` at `p`, applied to `dr`: synthesized, then an Ops-tier
program. -/
def pullbackParticle {R Rs : Type} [RealModelOps R Rs] (p : Particle (R^[3])) (dr : R) :
    Particle (R^[3]) :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun p : Particle (R^[3]) => p.pos.dot p.vel) p).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

/-- The extracted program, Ops-tier. -/
example {R Rs : Type} [RealModelOps R Rs] (p : Particle (R^[3])) (dr : R) :
    pullbackParticle p dr = ⟨dr • p.vel, dr • p.pos⟩ := rfl

/-- The gradient. -/
def gradParticle {R Rs : Type} [RealModelOps R Rs] (p : Particle (R^[3])) : Particle (R^[3]) :=
  pullbackParticle p 1

/-- The `let` form of the constructor example, extracted under `assuming` (the let-bound `RCLike R`
is a local instance there, so the engine finds the instances of `Particle (R^[3])`). -/
def pullbackParticleMk {R Rs : Type} [RealModelOps R Rs] (v : R^[3]) (dr : R) : R^[3] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun v : R^[3] => let p : Particle (R^[3]) := ⟨v, v + v⟩; p.pos.dot p.vel) v).2 dr
  rewrite_by simp only [revFDeriv_simproc, ops_simp]

example {R Rs : Type} [RealModelOps R Rs] (v : R^[3]) (dr : R) :
    pullbackParticleMk v dr = dr • v + dr • v + dr • (v + v) := rfl

def p0 : Particle (Float64^[3]) := ⟨⊞[1.0, 2.0, 3.0], ⊞[0.5, -1.0, 2.0]⟩

/-- info: [0.500000,-1.000000,2.000000] -/
#guard_msgs in
#eval (gradParticle p0).pos

/-- info: [1.000000,2.000000,3.000000] -/
#guard_msgs in
#eval (gradParticle p0).vel

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradParticle p0).pos
  (fdGrad (fun x => x.dot p0.vel) p0.pos 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradParticle p0).vel
  (fdGrad (fun x => p0.pos.dot x) p0.vel 1e-6) ≤ 1e-6

end NumLeanADNumLeanTests
