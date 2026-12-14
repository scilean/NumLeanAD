/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Elab
import NumLeanAD.Meta.Tactic.DataSynth.Elab

/-!
# Reverse mode of monadic functions

`RevFDerivMonad K m m'`: the monad `m` has a reverse mode, its derivatives live in `m'`, and
`HasRevFDerivM f f'` relates `f : X → m Y` to `f' : X → m' (Y × (Y → m' X))`: the forward pass runs
in `m'` and returns the value with a pullback that is again a computation of `m'`. The laws are the
rules of a `do` block, as for forward mode (`AD/Monad/Fwd.lean`): `pure`, precomposition with a pure
function, `bind` with a continuation reading the variable and the bound value; in `bind` the
pullbacks run in reverse order (the continuation's first) and the variable's two cotangents add.

Instances:
- `Id`: reverse mode itself.
- `StateT S m` over a monad with a reverse mode: `m' = StateT S m'`, where the forward pass's state
  is the state and the pullback's state is the state's cotangent, threaded backward. By definition,
  `HasRevFDerivM` of `f` is the inner relation of `fun (x, s) => (f x).run s` (`StateT.revRun`).
- `ReaderT ρ m`: `m' = ReaderT ρ m'` for the forward pass; the environment's cotangent is a result of
  the pullback, so the pullback lives in `StateT ρ m'`… which is not `m'`. The reader case therefore
  goes through `StateT` (an environment is a state nobody sets): `ReaderT.run_rev_rule`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

/-- `m` has a reverse mode with derivatives in `m'`. -/
class RevFDerivMonad (K : Type) [RCLike K] (m : Type → Type) [Monad m]
    (m' : outParam (Type → Type)) [outParam (Monad m')] where
  /-- `f' x` runs the forward pass of `f` at `x`, returning the value and the pullback. -/
  HasRevFDerivM : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y],
    (X → m Y) → (X → m' (Y × (Y → m' X))) → Prop
  pure_rule : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    {f : X → Y} {f' : X → Y × (Y → X)}, HasRevFDeriv K f f' →
    HasRevFDerivM (fun x => pure (f x)) (fun x => pure ((f' x).1, fun dy => pure ((f' x).2 dy)))
  comp_rule : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]
    {f : Y → m Z} {g : X → Y} {f' : Y → m' (Z × (Z → m' Y))} {g' : X → Y × (Y → X)},
    HasRevFDerivM f f' → HasRevFDeriv K g g' →
    HasRevFDerivM (fun x => f (g x))
      (fun x => f' (g' x).1 >>= fun r => pure (r.1, fun dz => r.2 dz >>= fun dy => pure ((g' x).2 dy)))
  bind_rule : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]
    {g : X → m Y} {f : X × Y → m Z} {g' : X → m' (Y × (Y → m' X))}
    {f' : X × Y → m' (Z × (Z → m' (X × Y)))},
    HasRevFDerivM g g' → HasRevFDerivM f f' →
    HasRevFDerivM (fun x => g x >>= fun y => f (x, y))
      (fun x => g' x >>= fun rg => f' (x, rg.1) >>= fun rf =>
        pure (rf.1, fun dz => rf.2 dz >>= fun dxy => rg.2 dxy.2 >>= fun dx => pure (dxy.1 + dx)))

export RevFDerivMonad (HasRevFDerivM)

/-! ### `Id`: reverse mode itself -/

instance (K : Type) [RCLike K] : RevFDerivMonad K Id Id where
  HasRevFDerivM f f' :=
    HasRevFDeriv K (fun x => (f x).run) (fun x => ((f' x).run.1, fun dy => ((f' x).run.2 dy).run))
  pure_rule hf := hf
  comp_rule hf hg := hasRevFDeriv_from_hasRevFDeriv (HasRevFDeriv.comp_rule _ _ hg hf) rfl
  bind_rule {X Y Z} _ _ _ _ _ _ _ _ _ _ _ _ g f g' f' hg hf := by
    have h := HasRevFDeriv.comp_rule _ _
      (Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _ HasRevFDeriv.id_rule
        (HasRevFDeriv.toHasRevFDerivUpdate hg)) hf
    refine hasRevFDeriv_from_hasRevFDeriv h ?_
    funext x
    simp only [Id.run, bind, pure]

/-! ### `StateT`: the state a variable too, its cotangent the pullback's state -/

section StateT

variable {K : Type} [RCLike K] {m m' : Type → Type} [Monad m] [Monad m']
  [RevFDerivMonad K m m'] [LawfulMonad m']
  {S : Type} [NormedAddCommGroup S] [NormedSpace K S] [Inner K S] [AdjointSpace K S]

/-- The forward pass of a state computation, run: the value with the new state, and the pullback of
the pair from the pullback whose state is the state's cotangent. -/
def StateT.revRun {X Y : Type} (f' : X → StateT S m' (Y × (Y → StateT S m' X))) (xs : X × S) :
    m' ((Y × S) × (Y × S → m' (X × S))) :=
  (fun r : (Y × (Y → StateT S m' X)) × S => ((r.1.1, r.2), fun dys => (r.1.2 dys.1).run dys.2)) <$>
    (f' xs.1).run xs.2

omit [RevFDerivMonad K m m'] [LawfulMonad m'] in
/-- A pure function of the variable, the state passed through. -/
theorem HasRevFDeriv.prod_id {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    {f : X → Y} {f' : X → Y × (Y → X)} (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K (fun xs : X × S => (f xs.1, xs.2))
      (fun xs => (((f' xs.1).1, xs.2), fun dys => ((f' xs.1).2 dys.1, dys.2))) := by
  have h := Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _
    (HasRevFDeriv.comp_rule _ _ Prod.fst.arg_self.HasRevFDeriv_simple_rule hf)
    (Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule (K := K) (X := X) (Y := S))
  refine hasRevFDeriv_from_hasRevFDeriv h ?_
  funext xs
  refine Prod.ext rfl ?_
  funext dys
  simp

omit [RevFDerivMonad K m m'] [LawfulMonad m'] [NormedSpace K S] [Inner K S] [AdjointSpace K S] in
theorem add_pair_zero {X : Type} [AddCommGroup X] (a : X) :
    HAdd.hAdd ((a, 0) : X × S) = fun p => (a + p.1, p.2) := by
  funext p; exact Prod.ext rfl (zero_add p.2)

instance : RevFDerivMonad K (StateT S m) (StateT S m') where
  HasRevFDerivM {X Y} _ _ _ _ _ _ _ _ f f' :=
    RevFDerivMonad.HasRevFDerivM (K := K) (m := m) (fun xs : X × S => (f xs.1).run xs.2)
      (StateT.revRun (Y := Y) f')
  pure_rule {X Y} _ _ _ _ _ _ _ _ f f' hf := by
    have h := RevFDerivMonad.pure_rule (m := m) (HasRevFDeriv.prod_id (S := S) hf)
    convert h using 2
    · rfl
    · simp [StateT.revRun]
  comp_rule {X Y Z} _ _ _ _ _ _ _ _ _ _ _ _ f g f' g' hf hg := by
    have h := RevFDerivMonad.comp_rule (m := m) hf (HasRevFDeriv.prod_id (S := S) hg)
    convert h using 2
    simp [StateT.revRun]
  bind_rule := by
    intro X Y Z _ _ _ _ _ _ _ _ _ _ _ _ g f g' f' hg hf
    have hmap : HasRevFDeriv K (fun p : (X × S) × (Y × S) => ((p.1.1, p.2.1), p.2.2))
        (fun p => (((p.1.1, p.2.1), p.2.2), fun d => ((d.1.1, 0), (d.1.2, d.2)))) := by
      refine hasRevFDeriv_from_hasRevFDeriv (by data_synth) ?_
      funext p
      refine Prod.ext rfl ?_
      funext d
      simp
    have h := RevFDerivMonad.bind_rule (m := m) hg (RevFDerivMonad.comp_rule (m := m) hf hmap)
    convert h using 2
    · rfl
    simp [StateT.revRun, add_pair_zero]

/-- `get`: the state; the pullback adds the value's cotangent to the state's cotangent. -/
theorem StateT.get_rev_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X] :
    HasRevFDerivM K (fun _ : X => (get : StateT S m S))
      (fun _ => (get : StateT S m' S) >>= fun s =>
        pure (s, fun ds => (modify fun dS => ds + dS : StateT S m' PUnit) >>= fun _ => pure 0)) := by
  have hp : HasRevFDeriv K (fun xs : X × S => (xs.2, xs.2))
      (fun xs => ((xs.2, xs.2), fun d => (0, d.1 + d.2))) := by
    refine hasRevFDeriv_from_hasRevFDeriv (by data_synth) ?_
    funext xs
    refine Prod.ext rfl ?_
    funext d
    simp
  have h := RevFDerivMonad.pure_rule (K := K) (m := m) hp
  show RevFDerivMonad.HasRevFDerivM (K := K) (m := m)
    (fun xs : X × S => (get : StateT S m S).run xs.2) (StateT.revRun _)
  convert h using 2
  · rfl
  · simp [StateT.revRun]

/-- `set (f x)`: the pullback reads the state's cotangent, the cotangent of `f x`, and resets it to
`0` (the old state is overwritten: its cotangent before the `set` is zero), the mirror of forward
mode's reset of the tangent. -/
theorem StateT.set_rev_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    {f : X → S} {f' : X → S × (S → X)} (hf : HasRevFDeriv K f f') :
    HasRevFDerivM K (fun x => (set (f x) : StateT S m PUnit))
      (fun x => (set (f' x).1 : StateT S m' PUnit) >>= fun _ =>
        pure (PUnit.unit, fun _ => (get : StateT S m' S) >>= fun dS =>
          (set (0 : S) : StateT S m' PUnit) >>= fun _ => pure ((f' x).2 dS))) := by
  have hp : HasRevFDeriv K (fun xs : X × S => (PUnit.unit, f xs.1))
      (fun xs => ((PUnit.unit, (f' xs.1).1), fun d => ((f' xs.1).2 d.2, 0))) := by
    have h := Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _ (HasRevFDeriv.const_rule PUnit.unit)
      (HasRevFDeriv.toHasRevFDerivUpdate
        (HasRevFDeriv.comp_rule _ _
          (Prod.fst.arg_self.HasRevFDeriv_simple_rule (K := K) (X := X) (Y := S)) hf))
    refine hasRevFDeriv_from_hasRevFDeriv h ?_
    funext xs
    refine Prod.ext rfl ?_
    funext d
    simp
  have h := RevFDerivMonad.pure_rule (K := K) (m := m) hp
  show RevFDerivMonad.HasRevFDerivM (K := K) (m := m)
    (fun xs : X × S => (set (f xs.1) : StateT S m PUnit).run xs.2) (StateT.revRun _)
  convert h using 2
  · rfl
  · simp [StateT.revRun]

/-- `run`: a state computation started at `s x` is a computation of the inner monad; the pullback
returns the initial state's cotangent, pulled back through `s`. -/
theorem StateT.run_rev_rule {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    {f : X → StateT S m Y} {f' : X → StateT S m' (Y × (Y → StateT S m' X))}
    (hf : HasRevFDerivM K f f') {s : X → S} {s' : X → S × (S → X)} (hs : HasRevFDeriv K s s') :
    HasRevFDerivM K (fun x => (f x).run (s x))
      (fun x => StateT.revRun f' (x, (s' x).1) >>= fun r =>
        pure (r.1, fun dys => r.2 dys >>= fun dxs => pure (dxs.1 + (s' x).2 dxs.2))) := by
  have hxs := Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _ HasRevFDeriv.id_rule
    (HasRevFDeriv.toHasRevFDerivUpdate hs)
  exact RevFDerivMonad.comp_rule (m := m) hf hxs

end StateT

/-! ### `ReaderT`: an environment is a state nobody sets

The environment's cotangent accumulates over the pullbacks, so the derivative monad is `StateT ρ m'`:
the forward pass's state is the environment, the pullback's state its cotangent. The relation of a
reader computation is the `StateT` relation of its lift `ReaderT.toStateT`, a monad morphism, so the
laws are `StateT`'s. -/

section ReaderT

variable {K : Type} [RCLike K] {m m' : Type → Type} [Monad m] [LawfulMonad m] [Monad m']
  [RevFDerivMonad K m m'] [LawfulMonad m']
  {ρ : Type} [NormedAddCommGroup ρ] [NormedSpace K ρ] [Inner K ρ] [AdjointSpace K ρ]

/-- A reader computation as a state computation that keeps the state. -/
def ReaderT.toStateT {Y : Type} (f : ReaderT ρ m Y) : StateT ρ m Y :=
  fun r => (fun y => (y, r)) <$> f.run r

omit [RevFDerivMonad K m m'] [LawfulMonad m'] [NormedAddCommGroup ρ] [NormedSpace K ρ]
  [Inner K ρ] [AdjointSpace K ρ] in
theorem ReaderT.toStateT_pure {Y : Type} (y : Y) :
    ReaderT.toStateT (pure y : ReaderT ρ m Y) = pure y := by
  funext r
  show (fun z => (z, r)) <$> (pure y : m Y) = pure (y, r)
  rw [map_pure]

omit [RevFDerivMonad K m m'] [LawfulMonad m'] [NormedAddCommGroup ρ] [NormedSpace K ρ]
  [Inner K ρ] [AdjointSpace K ρ] in
theorem ReaderT.toStateT_bind {Y Z : Type} (g : ReaderT ρ m Y) (f : Y → ReaderT ρ m Z) :
    ReaderT.toStateT (g >>= f) = ReaderT.toStateT g >>= fun y => ReaderT.toStateT (f y) := by
  funext r
  show (fun z => (z, r)) <$> (g >>= f).run r =
    (ReaderT.toStateT g r >>= fun p => ReaderT.toStateT (f p.1) p.2)
  simp [ReaderT.toStateT, ReaderT.run_bind, map_bind]

instance : RevFDerivMonad K (ReaderT ρ m) (StateT ρ m') where
  HasRevFDerivM {X Y} _ _ _ _ _ _ _ _ f f' :=
    RevFDerivMonad.HasRevFDerivM (K := K) (m := StateT ρ m) (fun x => ReaderT.toStateT (f x)) f'
  pure_rule {X Y} _ _ _ _ _ _ _ _ f f' hf := by
    show RevFDerivMonad.HasRevFDerivM (K := K) (m := StateT ρ m)
      (fun x => ReaderT.toStateT (pure (f x) : ReaderT ρ m Y)) _
    simp only [ReaderT.toStateT_pure]
    exact RevFDerivMonad.pure_rule hf
  comp_rule hf hg := RevFDerivMonad.comp_rule (m := StateT ρ m) hf hg
  bind_rule {X Y Z} _ _ _ _ _ _ _ _ _ _ _ _ g f g' f' hg hf := by
    show RevFDerivMonad.HasRevFDerivM (K := K) (m := StateT ρ m)
      (fun x => ReaderT.toStateT (g x >>= fun y => f (x, y))) _
    simp only [ReaderT.toStateT_bind]
    exact RevFDerivMonad.bind_rule (m := StateT ρ m) hg hf

/-- `read`: the environment; the pullback adds the value's cotangent to the environment's. -/
theorem ReaderT.read_rev_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X] :
    HasRevFDerivM K (fun _ : X => (read : ReaderT ρ m ρ))
      (fun _ => (get : StateT ρ m' ρ) >>= fun r =>
        pure (r, fun dr => (modify fun dR => dr + dR : StateT ρ m' PUnit) >>= fun _ => pure 0)) := by
  have h := StateT.get_rev_rule (K := K) (m := m) (m' := m') (S := ρ) (X := X)
  show RevFDerivMonad.HasRevFDerivM (K := K) (m := StateT ρ m)
    (fun _ => ReaderT.toStateT (read : ReaderT ρ m ρ)) _
  convert h using 2
  funext r
  show (fun z => (z, r)) <$> (pure r : m ρ) = pure (r, r)
  rw [map_pure]

/-- `run`: a reader computation at the environment `r x`; the pullback returns the environment's
accumulated cotangent, pulled back through `r`, starting the accumulation at `0`. -/
theorem ReaderT.run_rev_rule {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
    {f : X → ReaderT ρ m Y} {f' : X → StateT ρ m' (Y × (Y → StateT ρ m' X))}
    (hf : HasRevFDerivM K f f') {r : X → ρ} {r' : X → ρ × (ρ → X)} (hr : HasRevFDeriv K r r') :
    HasRevFDerivM K (fun x => (f x).run (r x))
      (fun x => StateT.revRun f' (x, (r' x).1) >>= fun res =>
        pure (res.1.1, fun dy => res.2 (dy, 0) >>= fun dxr => pure (dxr.1 + (r' x).2 dxr.2))) := by
  have hp : HasRevFDeriv K (fun xp : X × (Y × ρ) => xp.2.1)
      (fun xp => (xp.2.1, fun dy => (0, (dy, 0)))) := by
    refine hasRevFDeriv_from_hasRevFDeriv (by data_synth) ?_
    funext xp
    refine Prod.ext rfl ?_
    funext dy
    simp
  have h := RevFDerivMonad.bind_rule (m := m)
    (StateT.run_rev_rule (m := m) (f := fun x => ReaderT.toStateT (f x)) hf hr)
    (RevFDerivMonad.pure_rule (m := m) hp)
  convert h using 2
  · simp [ReaderT.toStateT, StateT.run]
  · simp

end ReaderT

end NumLeanAD
