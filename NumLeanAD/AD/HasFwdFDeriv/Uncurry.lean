/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasFwdFDeriv.Lambda

/-!
# The arity lemmas of `autodiff`, forward mode

`autodiff foo in x y` proves one *uncurried* theorem about `foo` by the engine,
`HasRevFDeriv K (fun p : X × Y => F p.1 p.2) F'` with `F' := fun p => foo.revDeriv … p.1 p.2 …`,
and states the `fn` rule the engine applies at call sites, `fun v => F (f v) (g v)` with one
premise per named argument. The lemmas here turn the first into the second: each is the engine's
`comp_rule` of `fun p => F p.1 p.2` after `fun v => (f v, g v)` (the `Prod.mk` rule), with the
output restated in the shape of the engine's own `fn` rules (`Tensor.dot.arg_a0a1.*`,
`Prod.mk.arg_a0a1.*_comp_rule`): the argument derivatives first, then the call of `F'`, then a
pullback that accumulates the argument pullbacks (every premise but the first is an `Update`, so
that no sum of vectors is formed). One lemma per arity (one to four) and relation: the arities
three and four take the right-nested pairs `(f v, (g v, h v))`, `(f v, (g v, (h v, k v)))` with two
and three `Prod.mk` steps, and the pullback peels the cotangent pair by pair (`let' (da, dbc) :=
dF dw; let' (db, dc) := dbc`).
-/

@[expose] public section

namespace NumLeanAD.Autodiff

variable
  {K : Type*} [RCLike K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace K U]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]

/-! ### One named argument -/

/-- The forward `fn` rule of `F` in one argument: `comp_rule`, the pair of `F'` returned as is. -/
theorem HasFwdFDeriv.fn_rule_of_uncurried₁ {F : X → W} {F' : X → X → W × W}
    (hF : HasFwdFDeriv K F F') {f : V → X} {f'} (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K (fun v => F (f v))
      (fun v dv =>
        let' (a, da) := f' v dv
        F' a da) :=
  HasFwdFDeriv.comp_rule hF hf

/-! ### Two named arguments -/

/-- The forward `fn` rule of `F` in two arguments: `comp_rule` after the `Prod.mk` rule. -/
theorem HasFwdFDeriv.fn_rule_of_uncurried₂ {F : X → Y → W} {F' : X × Y → X × Y → W × W}
    (hF : HasFwdFDeriv K (fun p : X × Y => F p.1 p.2) F') {f : V → X} {g : V → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K (fun v => F (f v) (g v))
      (fun v dv =>
        let' (a, da) := f' v dv
        let' (b, db) := g' v dv
        F' (a, b) (da, db)) :=
  HasFwdFDeriv.comp_rule hF (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hf hg)

/-! ### Three named arguments -/

/-- The forward `fn` rule of `F` in three arguments: `comp_rule` after two `Prod.mk` steps. -/
theorem HasFwdFDeriv.fn_rule_of_uncurried₃ {F : X → Y → Z → W}
    {F' : X × (Y × Z) → X × (Y × Z) → W × W}
    (hF : HasFwdFDeriv K (fun p : X × (Y × Z) => F p.1 p.2.1 p.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {f' g' h'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') (hh : HasFwdFDeriv K h h') :
    HasFwdFDeriv K (fun v => F (f v) (g v) (h v))
      (fun v dv =>
        let' (a, da) := f' v dv
        let' (b, db) := g' v dv
        let' (c, dc) := h' v dv
        F' (a, (b, c)) (da, (db, dc))) :=
  HasFwdFDeriv.comp_rule hF
    (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hf (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hg hh))

/-! ### Four named arguments -/

/-- The forward `fn` rule of `F` in four arguments: `comp_rule` after three `Prod.mk` steps. -/
theorem HasFwdFDeriv.fn_rule_of_uncurried₄ {F : X → Y → Z → U → W}
    {F' : X × (Y × (Z × U)) → X × (Y × (Z × U)) → W × W}
    (hF : HasFwdFDeriv K (fun p : X × (Y × (Z × U)) => F p.1 p.2.1 p.2.2.1 p.2.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {k : V → U} {f' g' h' k'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') (hh : HasFwdFDeriv K h h')
    (hk : HasFwdFDeriv K k k') :
    HasFwdFDeriv K (fun v => F (f v) (g v) (h v) (k v))
      (fun v dv =>
        let' (a, da) := f' v dv
        let' (b, db) := g' v dv
        let' (c, dc) := h' v dv
        let' (d, dd) := k' v dv
        F' (a, (b, (c, d))) (da, (db, (dc, dd)))) :=
  HasFwdFDeriv.comp_rule hF
    (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hf
      (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hg (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hh hk)))

end NumLeanAD.Autodiff
