# Deriving the AD support of a structure
Written 2026-11-04 before the code, updated after it (section "State"). The ask: a mechanism that
gives `structure Vector3 (R : Type) where (x y z : R)` or `structure Particle (X : Type) where
(pos vel : X)` the typeclass instances and the `@[data_synth]` rules a `Tensor` has.

## Two tiers, one set of instances

A program is a `def` over the Ops tier (`[RealModelOps R Rs]`, what `Float64` has); the rules are
Mathlib-typed theorems at a lawful scalar (`letI := rclikeOfOps R`, or any `[RCLike K]`).
`assuming` moves between them by re-synthesizing every instance subterm of the engine's output
outside the assumptions and accepting it when the two are definitionally equal at `instances`
transparency. So a structure needs

1. **Ops tier**: componentwise `Add`, `Sub`, `Neg`, `Zero`, `SMul R`, `Inhabited`, structure
   literals over the component classes of the field types (`[Add R]`, `[Add X]`, …; `[Mul R]`
   for `SMul R` on a field of the scalar's type, `[SMul R X]` on a module field).
2. **Mathlib tier**: `NormedAddCommGroup`, `NormedSpace K`, `InnerProductSpace K` (and so
   `AdjointSpace K`) whose `toAdd`, `toZero`, `toNeg`, `toSub`, `toSMul` *are* the tier-1
   instances (`with_reducible_and_instances rfl` in the tests). Otherwise the output of a rule
   (`dv + dw`, `c • dv`) would carry a lawful-tier `Add` that `assuming` cannot normalize.

## The equivalence route (`NumLeanAD/Meta/Deriving/ProdEquiv.lean`)

One declaration per structure: `S.prodEquiv : ProdEquiv K S P`, the equivalence with the
right-nested product `P` of the field types, with `map_add`, `map_zero`, `map_neg`, `map_sub`,
`map_smul` — all `rfl` for componentwise instances against `Prod`'s. From it, generic
instance-reducible `def`s: `addCommGroup` (`Function.Injective.addCommGroup`, the `ℕ`/`ℤ`
actions transported), `module`, and the inner product `⟪a, b⟫ := ⟪e a, e b⟫` of `P`'s
`AdjointSpace` (NumLeanAD's `Prod` instance: the sum of the components'). The norm is the `L₂`
one, `‖a‖ = √(re ⟪e a, e a⟫)`, induced along the isometry `toLp ∘ e : S → WithLp 2 P`
(NumLeanAD's `toNormedAddCommGroupWitL2`), so `S` is a genuine `InnerProductSpace K`
(`innerProductSpace`, the norm identity from `WithLp 2 P`'s) and `AdjointSpace K S` is the
global instance of an inner product space. For `Vector3 R` this is exactly
`‖v‖² = |v.x|² + |v.y|² + |v.z|²` (owner's direction, 2026-11-04: not `Prod`'s sup norm). Why
not `NormedAddCommGroup.induced` along `e` itself: that is the sup norm. Why not
`InnerProductSpace.Core.toNormedAddCommGroup`: a plain `def`, its `toAddCommGroup` is not
reached at `instances` transparency, and its eta-expanded group broke the `toAdd = instAdd`
check.

Transport lemmas, proved once: `e` and `e.symm` are their own derivatives and each other's
adjoints (`hasFwdFDeriv_toFun`, `hasRevFDeriv_toFun`, `hasRevFDerivUpdate_toFun`, `_invFun`;
`HasAdjoint K e e.symm` is `⟪e.symm p, s⟫ = ⟪p, e s⟫`, by `right_inv`). `e` is continuous as
`fromL2 ∘ (toLp ∘ e)` (`P` has the sup norm, `S` the `L₂` one; `fromL2`, `toL2` already exist).
`hasRevFDerivUpdate_of_hasRevFDeriv` restates an update rule from the plain one with the update
function in the structure's shape.

## The rules

Per structure and relation (`HasFwdFDeriv`, `HasRevFDeriv`, `HasRevFDerivUpdate`):
`S.<field>.arg_self.<Rel>_simple_rule` (`fun v => v.x`, pullback `fun dr => ⟨dr, 0, 0⟩`,
update `fun dr dv => ⟨dv.x + dr, dv.y, dv.z⟩`, which is `{ dv with x := dv.x + dr }`) and
`S.mk.arg_a0…aₙ₋₁.<Rel>_comp_rule` (premises `hf0 : HasRevFDeriv`, `hfᵢ : HasRevFDerivUpdate`,
output as `Prod.mk.arg_a0a1.*_comp_rule`'s). Proofs: `comp_rule` of the `Prod` rules
(`fst`, `snd ∘ … ∘ snd`) with `hasRevFDeriv_toFun`, closed by `rfl` (the `Prod` update rules
leave untouched components untouched, so the only non-`rfl` step is `add_zero` in the update
rules, by `simp only [add_def, add_zero]`). The engine applies the projections as `simple` rules
exactly like `Prod.fst`; `ops_simp` gets `<field>_zero : (0 : S).field = 0` (the seed `0` of an
accumulator, as `getElem_zero` for `Tensor`).

## The engine sees through it (E36)

The command also registers the structure (`@[data_synth_struct]`, `Meta/Tactic/DataSynth/Struct.lean`)
and generates per field `S.<field>.lens : Lens R (·.field) (fun a v => ⟨…a…⟩)`, transported from the
product's lens by `ProdEquiv.lens`, and from it `HasRevFDerivUpdate.restrict.S.<field>` and
`Lens.step.S.<field>`. A constructor is then a virtual value in the emitter and a field a step of a
projection chain, so a read of an entry of a field writes that entry of the field's cotangent, in
place, and `{ x := dy₂, y := dy₁, z := dy }` is built once.

## The command (`NumLeanAD/Meta/Deriving/Structure.lean`)

`derive_ad_structure S (scalar := R)`, a `command` elaborator building the declarations as
syntax (quotations) and running `elabCommand`; `R` is an identifier:

- a parameter of `S` (`Vector3 (R : Type)`; optional when `S` has one parameter): the Ops tier
  over `[Add R]`, `[Mul R]`, …, the Mathlib tier over `[RCLike R]`;
- a fresh name (`Particle (X : Type)`, `(scalar := R)`): every declaration takes `{R : Type}` and
  `[RCLike R]`, every non-scalar parameter that is a field type `[NormedAddCommGroup X]
  [NormedSpace R X] [AdjointSpace R X]` (Ops tier: `[Add X]`, …, `[SMul R X]`), as the engine's
  `Prod` rules are generic over `X × Y`; `S.prodEquiv` is applied with an ascription fixing `R`;
- a concrete scalar (`structure Vec3 where (x y z : Float64)`, `(scalar := Float64)`): not in
  the prototype. Shape: the Ops tier is the type's own instances; the Mathlib tier would take
  `[ToReal Float64] [LawfulROps Float64]` and state everything under `letI := rclikeOfOps
  Float64`, as a program at a generic `R` is instantiated.

Field types that are concrete (`R^[3]`, `Float64`) use the instances search finds. Generated
names are absolute (`_root_.S.…`, the private prefix of a `module`'s structure stripped).

## State (end of the session)

Works end to end: `Vector3` (`Vector3Test.lean`): all tiers generated, `toAdd = instAdd` etc. by
`rfl`, inner product the sum of the fields', the engine differentiates `fun v => v.x * v.y + v.z`
(pinned raw output; simproc form `fun dr => ⟨v.y * dr, v.x * dr, dr⟩`), `assuming` extracts
`pullbackV3 v dr = ⟨v.y * dr, v.x * dr, dr⟩` (`rfl`), run at `Float64` against `(v.y, v.x, 1)`
and finite differences. `Particle (X)` with a fresh scalar (`ParticleTest.lean`): generated,
instantiated at `X := R^[3]`, `fun p => p.pos.dot p.vel` differentiated and run at `Float64`.

## Engine needs, limits

- E2 (`numlean_gaps.md`): a constructor rule has one function argument per field; the engine
  supports two, so `Vector3.mk`'s rules are generated and registered but unusable; `Particle.mk`
  (two fields) is within reach but the simproc reduces `let p := ⟨v, w⟩; …` before the engine
  runs, so no test exercises a constructor rule yet.
- E8 (`numlean_gaps.md`): with a fresh scalar `NormedAddCommGroup (Particle X)` depends on `R`;
  the engine finds it only with `RCLike R` as a local instance (`assuming` provides it, a goal
  with an inlined `letI` does not: pinned error). The proper fix is an `R`-free norm (the `L₂`
  norm of the fields' norms through `WithLp 2`, with `AdjointSpace` by summation).
- Fields must have the three Mathlib classes (no `Nat`/`Bool` fields), no dependent fields, at
  least two fields; `nsmul`/`zsmul` are transported, not Ops-tier; `{ dv with x := … }` is a
  constructor application for the engine (it only emits it).
