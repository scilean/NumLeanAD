# Deriving the AD support of a structure

Written 2026-11-04, before the code; updated at the end (section "State"). The ask: a mechanism
that gives `structure Vector3 (R : Type) where (x y z : R)` or `structure Particle (X : Type)
where (pos vel : X)` the typeclass instances and the `@[data_synth]` rules a `Tensor` has.

## Two tiers, one set of instances

A program is a `def` over the Ops tier (`[RealModelOps R Rs]`, what `Float64` has); the rules are
Mathlib-typed theorems at a lawful scalar (`letI := rclikeOfOps R`, or any `[RCLike K]`).
`assuming` moves between them by re-synthesizing every instance subterm of the engine's output
outside the assumptions and accepting it when the two are definitionally equal at `instances`
transparency. So a structure needs

1. **Ops tier**: componentwise `Add`, `Sub`, `Neg`, `Zero`, `SMul R`, `Inhabited`, over the
   component classes of the field types (`[Add R]`, `[Add X]`, …; `[Mul R]` for `SMul R` on a
   scalar field, `[SMul R X]` on a module field). Structure literals, so that `Float64` runs them
   with no detour through a product.
2. **Mathlib tier**: `NormedAddCommGroup (S …)`, `NormedSpace K (S …)`, `AdjointSpace K (S …)`
   whose `toAdd`, `toZero`, `toNeg`, `toSub`, `toSMul` *are* the tier-1 instances
   (`instNormedAddCommGroup.toAdd = instAdd` by `rfl` at instance transparency). Otherwise the
   output of a rule (`dv + dw`, `c • dv`) would carry a lawful-tier `Add` that `assuming` cannot
   normalize and the program would not exist at `Float64`.

## The equivalence route

Everything of tier 2 and every rule comes from one declaration per structure: the equivalence
with the right-nested product of the field types, `Vector3.equivProd : Vector3 R ≃ R × R × R`,
packaged with its laws as `ProdEquiv K S P` (`NumLeanAD/NumLean/Derive/ProdEquiv.lean`):

- `toFun`, `invFun`, the two inverse laws, `map_add`, `map_zero`, `map_neg`, `map_sub`,
  `map_smul` — all `rfl` for componentwise instances against `Prod`'s, so a generated instance
  of `ProdEquiv` is a structure literal of `rfl`s.
- From it, generic `def`s (instance-reducible, so the projections to tier 1 compute):
  `ProdEquiv.addCommGroup` (`Function.Injective.addCommGroup` with `ℕ`- and `ℤ`-smul transported,
  they are not part of any program), `ProdEquiv.module`, `ProdEquiv.normedAddCommGroup`
  (`NormedAddCommGroup.induced`: `‖s‖ = ‖e s‖`), `ProdEquiv.normedSpace`, and
  `ProdEquiv.adjointSpace` through the new generic `AdjointSpace.induced` (the inner product
  `⟪e a, e b⟫`, the `L₂` norm `‖e a‖₂`; the laws from `P`'s, `inner_top_equiv_norm` from
  `‖e s‖ = ‖s‖`). Since NumLeanAD's `Prod` inner product is the sum of the components', so is the
  structure's, and projections get the expected adjoints (one-hots).
- The generic transport lemmas: `ProdEquiv.hasRevFDeriv_toFun`, `_invFun` (and `Update`, `Fwd`):
  `e` and `e.symm` are their own derivatives with the other as adjoint
  (`HasAdjoint K e e.symm` is `⟪e.symm y, x⟫ = ⟪y, e x⟫`, `rfl` through `apply_symm_apply`).
  With `comp_rule`, `fun v => v.x = fun v => (e v).1` gets a derivative from the `Prod` rules,
  and `fun v => ⟨f v, g v, h v⟩ = fun v => e.symm (f v, g v, h v)` likewise.

## The rules

Per structure and relation (`HasFwdFDeriv`, `HasRevFDeriv`, `HasRevFDerivUpdate`):

- one constructor rule `Vector3.mk.arg_a0a1a2.<Rel>_comp_rule` with a premise per field function
  (`hx : HasRevFDerivUpdate K x x'`, …), pullback `fun dv => ...` the sum of the fields' pullbacks
  as in `Prod.mk.arg_a0a1.*_comp_rule`;
- one projection rule `Vector3.x.arg_self.<Rel>_simple_rule` with pullback `fun dr => ⟨dr, 0, 0⟩`
  and update `fun dr dv => { dv with x := dv.x + dr }`.

The outputs are stated in the clean form (structure literals, `{ dv with … }`), and proved by
`hasRevFDeriv_from_hasRevFDeriv (transport ∘ Prod rule) (by funext; ext; simp [add_zero])`: the
transported output is the clean one up to `+ 0` and `0 + ` on untouched fields.

## The command

`derive_ad_structure S (scalar := R)` in `NumLeanAD/NumLean/Derive/Structure.lean`. The scalar
is explicit (owner's direction): a parameter of `S` (`Vector3 (R : Type)`; optional when `S` has
a single parameter), a concrete type (`structure Vec3 where (x y z : Float64)`,
`(scalar := Float64)`), or a fresh name (`structure Particle (X : Type) where (pos vel : X)`,
`(scalar := R)`: the generated declarations take `{R} [RCLike R]` as extra binders). The field
types that are parameters other than the scalar get `[NormedAddCommGroup X] [NormedSpace R X]
[AdjointSpace R X]` and the Ops-tier `[Add X] [Sub X] [Neg X] [Zero X] [SMul R X]` binders;
concrete field types (`R`, `R^[3]`) use the instances typeclass search finds. The Mathlib tier
is stated with `[RCLike R]` (`R := K`); at a NumLean scalar it is instantiated by
`letI := rclikeOfOps R`, and `assuming` removes the lawful tier as it does for `Tensor`.

Generated per structure: the tier-1 instances, `S.equivProd : ProdEquiv …` (`rfl`s), the three
Mathlib instances (one generic `def` each), and `3 × (1 + #fields)` rules whose proofs are one
generic lemma application each.

## Tensor fields, engine needs, limits

- `Particle R (R^[3])` is an instantiation of the generic `Particle X`: `X := R^[3]` has the
  three Mathlib classes (at `letI := rclikeOfOps R`) and the Ops-tier ones.
- Engine: `{ dv with x := dv.x + dr }` elaborates to `Vector3.mk (dv.x + dr) dv.y dv.z`, a
  constructor application; the engine only emits it, never matches it. A constructor rule has as
  many function arguments as fields: the engine supports two (`numlean_gaps.md`, E2), so a
  three-field constructor rule needs the third slot (logged there).
- Limits: fields must be of a type with the three Mathlib classes (no `Nat`/`Bool` fields in the
  prototype); dependent fields are out; `nsmul`/`zsmul` are transported, not Ops-tier.

## State

(to be written at the end)
