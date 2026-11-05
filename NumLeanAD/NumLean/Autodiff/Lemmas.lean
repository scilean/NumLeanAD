module

public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv

/-!
# The arity lemmas of `autodiff`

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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V] [AdjointSpace K V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [AdjointSpace K Z]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace K U] [AdjointSpace K U]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [AdjointSpace K W]

/-- Recursion on a natural number, compiled (unlike `Nat.rec`): the program of a recursive primitive
of `autodiff`, the derivative of the level below passed to the step. -/
@[specialize] def natRecOn {T : Nat → Sort*} (b : T 0) (s : ∀ n, T n → T (n + 1)) : (n : Nat) → T n
  | 0 => b
  | n + 1 => s n (natRecOn b s n)

/-! ### One named argument -/

/-- The `fn` rule of `F` in one argument from its derivative: `comp_rule`. -/
theorem HasRevFDeriv.fn_rule_of_uncurried₁ {F : X → W} {F' : X → W × (W → X)}
    (hF : HasRevFDeriv K F F') {f : V → X} {f'} (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K (fun v => F (f v))
      (fun v =>
        let' (a, df) := f' v
        let' (w, dF) := F' a
        (w, fun dw =>
          let da := dF dw
          let dv := df da
          dv)) :=
  HasRevFDeriv.comp_rule f F hf hF

/-- The `Update` form of `fn_rule_of_uncurried₁`: the pullback accumulates into `dv`. -/
theorem HasRevFDerivUpdate.fn_rule_of_uncurried₁ {F : X → W} {F' : X → W × (W → X)}
    (hF : HasRevFDeriv K F F') {f : V → X} {f'} (hf : HasRevFDerivUpdate K f f') :
    HasRevFDerivUpdate K (fun v => F (f v))
      (fun v =>
        let' (a, df) := f' v
        let' (w, dF) := F' a
        (w, fun dw dv =>
          let da := dF dw
          let dv := df da dv
          dv)) :=
  HasRevFDerivUpdate.comp_rule f F hf hF

omit [AdjointSpace K V] [AdjointSpace K X] [AdjointSpace K W] in
/-- The forward `fn` rule of `F` in one argument: `comp_rule`, the pair of `F'` returned as is. -/
theorem HasFwdFDeriv.fn_rule_of_uncurried₁ {F : X → W} {F' : X → X → W × W}
    (hF : HasFwdFDeriv K F F') {f : V → X} {f'} (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K (fun v => F (f v))
      (fun v dv =>
        let' (a, da) := f' v dv
        F' a da) :=
  HasFwdFDeriv.comp_rule hF hf

/-! ### Two named arguments -/

/-- The `fn` rule of `F` in two arguments from the derivative of its uncurried form: `comp_rule`
after the `Prod.mk` rule. The second premise is an `Update`, as in `Prod.mk.arg_a0a1`. -/
theorem HasRevFDeriv.fn_rule_of_uncurried₂ {F : X → Y → W} {F' : X × Y → W × (W → X × Y)}
    (hF : HasRevFDeriv K (fun p : X × Y => F p.1 p.2) F') {f : V → X} {g : V → Y} {f' g'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun v => F (f v) (g v))
      (fun v =>
        let' (a, df) := f' v
        let' (b, dg) := g' v
        let' (w, dF) := F' (a, b)
        (w, fun dw =>
          let' (da, db) := dF dw
          let dv := df da
          let dv := dg db dv
          dv)) :=
  HasRevFDeriv.comp_rule (fun v => (f v, g v)) (fun p => F p.1 p.2)
    (Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule f g hf hg) hF

/-- The `Update` form of `fn_rule_of_uncurried₂`: both argument pullbacks accumulate into `dv`. -/
theorem HasRevFDerivUpdate.fn_rule_of_uncurried₂ {F : X → Y → W}
    {F' : X × Y → W × (W → X × Y)}
    (hF : HasRevFDeriv K (fun p : X × Y => F p.1 p.2) F') {f : V → X} {g : V → Y} {f' g'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun v => F (f v) (g v))
      (fun v =>
        let' (a, df) := f' v
        let' (b, dg) := g' v
        let' (w, dF) := F' (a, b)
        (w, fun dw dv =>
          let' (da, db) := dF dw
          let dv := df da dv
          let dv := dg db dv
          dv)) :=
  HasRevFDerivUpdate.comp_rule (fun v => (f v, g v)) (fun p => F p.1 p.2)
    (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule f g hf hg) hF

omit [AdjointSpace K V] [AdjointSpace K X] [AdjointSpace K Y] [AdjointSpace K W] in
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

/-- The `fn` rule of `F` in three arguments from the derivative of its uncurried form over
`X × (Y × Z)`: `comp_rule` after two `Prod.mk` steps. -/
theorem HasRevFDeriv.fn_rule_of_uncurried₃ {F : X → Y → Z → W}
    {F' : X × (Y × Z) → W × (W → X × (Y × Z))}
    (hF : HasRevFDeriv K (fun p : X × (Y × Z) => F p.1 p.2.1 p.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {f' g' h'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') (hh : HasRevFDerivUpdate K h h') :
    HasRevFDeriv K (fun v => F (f v) (g v) (h v))
      (fun v =>
        let' (a, df) := f' v
        let' (b, dg) := g' v
        let' (c, dh) := h' v
        let' (w, dF) := F' (a, (b, c))
        (w, fun dw =>
          let' (da, dbc) := dF dw
          let' (db, dc) := dbc
          let dv := df da
          let dv := dg db dv
          let dv := dh dc dv
          dv)) :=
  HasRevFDeriv.comp_rule (fun v => (f v, (g v, h v))) (fun p => F p.1 p.2.1 p.2.2)
    (Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule f (fun v => (g v, h v)) hf
      (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule g h hg hh)) hF

/-- The `Update` form of `fn_rule_of_uncurried₃`. -/
theorem HasRevFDerivUpdate.fn_rule_of_uncurried₃ {F : X → Y → Z → W}
    {F' : X × (Y × Z) → W × (W → X × (Y × Z))}
    (hF : HasRevFDeriv K (fun p : X × (Y × Z) => F p.1 p.2.1 p.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {f' g' h'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g')
    (hh : HasRevFDerivUpdate K h h') :
    HasRevFDerivUpdate K (fun v => F (f v) (g v) (h v))
      (fun v =>
        let' (a, df) := f' v
        let' (b, dg) := g' v
        let' (c, dh) := h' v
        let' (w, dF) := F' (a, (b, c))
        (w, fun dw dv =>
          let' (da, dbc) := dF dw
          let' (db, dc) := dbc
          let dv := df da dv
          let dv := dg db dv
          let dv := dh dc dv
          dv)) :=
  HasRevFDerivUpdate.comp_rule (fun v => (f v, (g v, h v))) (fun p => F p.1 p.2.1 p.2.2)
    (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule f (fun v => (g v, h v)) hf
      (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule g h hg hh)) hF

omit [AdjointSpace K V] [AdjointSpace K X] [AdjointSpace K Y] [AdjointSpace K Z]
  [AdjointSpace K W] in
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

/-- The `fn` rule of `F` in four arguments from the derivative of its uncurried form over
`X × (Y × (Z × U))`: `comp_rule` after three `Prod.mk` steps. -/
theorem HasRevFDeriv.fn_rule_of_uncurried₄ {F : X → Y → Z → U → W}
    {F' : X × (Y × (Z × U)) → W × (W → X × (Y × (Z × U)))}
    (hF : HasRevFDeriv K (fun p : X × (Y × (Z × U)) => F p.1 p.2.1 p.2.2.1 p.2.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {k : V → U} {f' g' h' k'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') (hh : HasRevFDerivUpdate K h h')
    (hk : HasRevFDerivUpdate K k k') :
    HasRevFDeriv K (fun v => F (f v) (g v) (h v) (k v))
      (fun v =>
        let' (a, df) := f' v
        let' (b, dg) := g' v
        let' (c, dh) := h' v
        let' (d, dk) := k' v
        let' (w, dF) := F' (a, (b, (c, d)))
        (w, fun dw =>
          let' (da, dbcd) := dF dw
          let' (db, dcd) := dbcd
          let' (dc, dd) := dcd
          let dv := df da
          let dv := dg db dv
          let dv := dh dc dv
          let dv := dk dd dv
          dv)) :=
  HasRevFDeriv.comp_rule (fun v => (f v, (g v, (h v, k v))))
    (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule f (fun v => (g v, (h v, k v))) hf
      (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule g (fun v => (h v, k v)) hg
        (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule h k hh hk))) hF

/-- The `Update` form of `fn_rule_of_uncurried₄`. -/
theorem HasRevFDerivUpdate.fn_rule_of_uncurried₄ {F : X → Y → Z → U → W}
    {F' : X × (Y × (Z × U)) → W × (W → X × (Y × (Z × U)))}
    (hF : HasRevFDeriv K (fun p : X × (Y × (Z × U)) => F p.1 p.2.1 p.2.2.1 p.2.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {k : V → U} {f' g' h' k'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g')
    (hh : HasRevFDerivUpdate K h h') (hk : HasRevFDerivUpdate K k k') :
    HasRevFDerivUpdate K (fun v => F (f v) (g v) (h v) (k v))
      (fun v =>
        let' (a, df) := f' v
        let' (b, dg) := g' v
        let' (c, dh) := h' v
        let' (d, dk) := k' v
        let' (w, dF) := F' (a, (b, (c, d)))
        (w, fun dw dv =>
          let' (da, dbcd) := dF dw
          let' (db, dcd) := dbcd
          let' (dc, dd) := dcd
          let dv := df da dv
          let dv := dg db dv
          let dv := dh dc dv
          let dv := dk dd dv
          dv)) :=
  HasRevFDerivUpdate.comp_rule (fun v => (f v, (g v, (h v, k v))))
    (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule f (fun v => (g v, (h v, k v))) hf
      (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule g (fun v => (h v, k v)) hg
        (Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule h k hh hk))) hF

omit [AdjointSpace K V] [AdjointSpace K X] [AdjointSpace K Y] [AdjointSpace K Z]
  [AdjointSpace K U] [AdjointSpace K W] in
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
