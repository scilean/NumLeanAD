/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasFwdFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Elab
import NumLeanAD.Meta.Tactic.DataSynth.Elab

/-!
# Forward mode of monadic functions

`FwdFDerivMonad K m m'`: the monad `m` has a forward mode, its derivatives live in `m'`, and
`HasFwdFDerivM f f'` relates `f : X → m Y` to `f' : X → X → m' (Y × Y)`. The laws are the rules the
engine applies to a `do` block: `pure`, precomposition with a pure differentiable function, and
`bind` with a continuation that reads both the variable and the bound value (the monadic `let`).
Old SciLean's `FwdFDerivMonad` (`SciLean/Analysis/Calculus/Monad/FwdFDerivMonad.lean`), as a
relation.

Instances:
- `Id`: forward mode itself (`m' = Id`).
- `StateT S m` over a monad with a forward mode: the state is a variable too; the derivative carries
  the state's tangent, `m' = StateT (S × S) m'`. So `StateT` nests.
- `ReaderT ρ m`: the environment is a variable, `m' = ReaderT (ρ × ρ) m'`.

The `run` functions connect a monadic derivative to a pure one: `HasFwdFDerivM` of `StateT`
is, by definition, the inner monad's relation of `fun (x, s) => (f x).run s`.
`docs/design/monadic.md` (IO with differentiable references).
-/

@[expose] public section

namespace NumLeanAD

/-- `m` has a forward mode with derivatives in `m'`. -/
class FwdFDerivMonad (K : Type) [RCLike K] (m : Type → Type) [Monad m]
    (m' : outParam (Type → Type)) [outParam (Monad m')] where
  /-- `f' x dx` runs the derivative of `f` at `x` in the direction `dx`, returning the value and
  the tangent (and, for a state monad, carrying the state's tangent). -/
  HasFwdFDerivM : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y]
    [NormedSpace K Y], (X → m Y) → (X → X → m' (Y × Y)) → Prop
  pure_rule : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y]
    [NormedSpace K Y] {f : X → Y} {f' : X → X → Y × Y}, HasFwdFDeriv K f f' →
    HasFwdFDerivM (fun x => pure (f x)) (fun x dx => pure (f' x dx))
  comp_rule : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y]
    [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]
    {f : Y → m Z} {g : X → Y} {f' : Y → Y → m' (Z × Z)} {g' : X → X → Y × Y},
    HasFwdFDerivM f f' → HasFwdFDeriv K g g' →
    HasFwdFDerivM (fun x => f (g x)) (fun x dx => f' (g' x dx).1 (g' x dx).2)
  bind_rule : ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y]
    [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]
    {g : X → m Y} {f : X × Y → m Z} {g' : X → X → m' (Y × Y)} {f' : X × Y → X × Y → m' (Z × Z)},
    HasFwdFDerivM g g' → HasFwdFDerivM f f' →
    HasFwdFDerivM (fun x => g x >>= fun y => f (x, y))
      (fun x dx => g' x dx >>= fun ydy => f' (x, ydy.1) (dx, ydy.2))

export FwdFDerivMonad (HasFwdFDerivM)

/-! ### `Id`: forward mode itself -/

instance (K : Type) [RCLike K] : FwdFDerivMonad K Id Id where
  HasFwdFDerivM f f' := HasFwdFDeriv K (fun x => (f x).run) (fun x dx => (f' x dx).run)
  pure_rule hf := hf
  comp_rule hf hg := by
    refine hasFwdFDeriv_from_hasFwdFDeriv (HasFwdFDeriv.comp_rule hf hg) ?_
    rfl
  bind_rule {X Y Z} _ _ _ _ _ _ g f g' f' hg hf := by
    have h := HasFwdFDeriv.comp_rule (g := fun x => (x, (g x).run))
      (g' := fun x dx => ((x, (g' x dx).run.1), (dx, (g' x dx).run.2))) hf
      (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule HasFwdFDeriv.id_rule hg)
    exact hasFwdFDeriv_from_hasFwdFDeriv h rfl

/-! ### `StateT`: the state a variable too -/

section StateT

variable {K : Type} [RCLike K] {m m' : Type → Type} [Monad m] [Monad m']
  [FwdFDerivMonad K m m'] [LawfulMonad m'] {S : Type} [NormedAddCommGroup S] [NormedSpace K S]

/-- The derivative of a state computation, run: the value with the new state, the tangents of both,
from the derivative over `(value, tangent)` states. -/
def StateT.fwdRun {X Y : Type} (f' : X → X → StateT (S × S) m' (Y × Y)) (xs dxs : X × S) :
    m' ((Y × S) × (Y × S)) :=
  (fun r : (Y × Y) × (S × S) => ((r.1.1, r.2.1), (r.1.2, r.2.2))) <$> f' xs.1 dxs.1 (xs.2, dxs.2)

instance : FwdFDerivMonad K (StateT S m) (StateT (S × S) m') where
  HasFwdFDerivM {X Y} _ _ _ _ f f' :=
    FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m) (fun xs : X × S => (f xs.1).run xs.2)
      (StateT.fwdRun (Y := Y) f')
  pure_rule {X Y} _ _ _ _ f f' hf := by
    have h := FwdFDerivMonad.pure_rule (m := m)
      (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule
        (HasFwdFDeriv.comp_rule hf Prod.fst.arg_self.HasFwdFDeriv_proj_rule)
        (Prod.snd.arg_self.HasFwdFDeriv_proj_rule (K := K) (X := X) (Y := S)))
    convert h using 2
    · rfl
    · funext dxs
      simp only [StateT.fwdRun]
      show _ <$> pure _ = _
      rw [map_pure]
  comp_rule {X Y Z} _ _ _ _ _ _ f g f' g' hf hg := by
    have h := FwdFDerivMonad.comp_rule (m := m) hf
      (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule
        (HasFwdFDeriv.comp_rule hg Prod.fst.arg_self.HasFwdFDeriv_proj_rule)
        (Prod.snd.arg_self.HasFwdFDeriv_proj_rule (K := K) (X := X) (Y := S)))
    convert h using 2
    funext dxs
    rfl
  bind_rule := by
    intro X Y Z _ _ _ _ _ _ g f g' f' hg hf
    -- the continuation over `((x, s), (y, s'))`: `f` after the linear reshuffle to `((x, y), s')`
    have hmap : HasFwdFDeriv K (fun p : (X × S) × (Y × S) => ((p.1.1, p.2.1), p.2.2))
        (fun p dp => (((p.1.1, p.2.1), p.2.2), ((dp.1.1, dp.2.1), dp.2.2))) := by
      data_synth
    have h := FwdFDerivMonad.bind_rule (m := m) hg (FwdFDerivMonad.comp_rule (m := m) hf hmap)
    convert h using 2
    · rfl
    funext dxs
    simp only [StateT.fwdRun]
    show _ <$> (g' _ _ (_, _) >>= _) = _
    simp only [map_bind, bind_map_left]

/-- `get`: the state and its tangent. -/
theorem StateT.get_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] :
    HasFwdFDerivM K (fun _ : X => (get : StateT S m S))
      (fun _ _ => (get : StateT (S × S) m' (S × S))) := by
  have h := FwdFDerivMonad.pure_rule (K := K) (m := m)
    (f := fun xs : X × S => (xs.2, xs.2)) (f' := fun xs dxs => ((xs.2, xs.2), (dxs.2, dxs.2)))
    (by data_synth)
  show FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m)
    (fun xs : X × S => (get : StateT S m S).run xs.2)
    (StateT.fwdRun fun _ _ => (get : StateT (S × S) m' (S × S)))
  convert h using 2
  · rfl
  funext dxs
  show _ <$> pure _ = _
  rw [map_pure]

/-- `set (f x)`: the new state's tangent is the tangent of `f x` (`0` for a constant: the tangent
is reset). -/
theorem StateT.set_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X]
    {f : X → S} {f' : X → X → S × S} (hf : HasFwdFDeriv K f f') :
    HasFwdFDerivM K (fun x => (set (f x) : StateT S m PUnit))
      (fun x dx => (set (f' x dx) : StateT (S × S) m' PUnit) >>= fun _ => pure (PUnit.unit, PUnit.unit)) := by
  have h := FwdFDerivMonad.pure_rule (K := K) (m := m)
    (f := fun xs : X × S => (PUnit.unit, f xs.1))
    (f' := fun xs dxs => ((PUnit.unit, (f' xs.1 dxs.1).1), (PUnit.unit, (f' xs.1 dxs.1).2)))
    (by
      have hf1 := HasFwdFDeriv.comp_rule hf (Prod.fst.arg_self.HasFwdFDeriv_proj_rule (K := K) (X := X) (Y := S))
      refine hasFwdFDeriv_from_hasFwdFDeriv
        (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule (HasFwdFDeriv.const_rule PUnit.unit) hf1) ?_
      funext xs dxs
      rfl)
  show FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m)
    (fun xs : X × S => (set (f xs.1) : StateT S m PUnit).run xs.2)
    (StateT.fwdRun fun x dx =>
      (set (f' x dx) : StateT (S × S) m' PUnit) >>= fun _ => pure (PUnit.unit, PUnit.unit))
  convert h using 2
  · rfl
  funext dxs
  show _ <$> (pure _ >>= fun _ => pure _) = _
  simp only [pure_bind, map_pure]

/-- `run`: a state computation started at `s x` is a computation of the inner monad, whose
derivative starts the state's tangent at the tangent of `s x`. -/
theorem StateT.run_rule {X Y : Type} [NormedAddCommGroup X] [NormedSpace K X]
    [NormedAddCommGroup Y] [NormedSpace K Y]
    {f : X → StateT S m Y} {f' : X → X → StateT (S × S) m' (Y × Y)} (hf : HasFwdFDerivM K f f')
    {s : X → S} {s' : X → X → S × S} (hs : HasFwdFDeriv K s s') :
    HasFwdFDerivM K (fun x => (f x).run (s x))
      (fun x dx => StateT.fwdRun f' (x, (s' x dx).1) (dx, (s' x dx).2)) := by
  have hxs : HasFwdFDeriv K (fun x => (x, s x)) (fun x dx => ((x, (s' x dx).1), (dx, (s' x dx).2))) :=
    hasFwdFDeriv_from_hasFwdFDeriv (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule HasFwdFDeriv.id_rule hs) rfl
  exact FwdFDerivMonad.comp_rule (m := m) hf hxs

end StateT

/-! ### `ReaderT`: the environment a variable too -/

section ReaderT

variable {K : Type} [RCLike K] {m m' : Type → Type} [Monad m] [Monad m']
  [FwdFDerivMonad K m m'] [LawfulMonad m'] {ρ : Type} [NormedAddCommGroup ρ] [NormedSpace K ρ]

instance : FwdFDerivMonad K (ReaderT ρ m) (ReaderT (ρ × ρ) m') where
  HasFwdFDerivM {X Y} _ _ _ _ f f' :=
    FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m) (fun xr : X × ρ => (f xr.1).run xr.2)
      (fun xr dxr => (f' xr.1 dxr.1).run (xr.2, dxr.2) : X × ρ → X × ρ → m' (Y × Y))
  pure_rule {X Y} _ _ _ _ f f' hf := by
    have h := FwdFDerivMonad.pure_rule (m := m)
      (HasFwdFDeriv.comp_rule hf (Prod.fst.arg_self.HasFwdFDeriv_proj_rule (K := K) (X := X) (Y := ρ)))
    convert h using 2
    all_goals rfl
  comp_rule {X Y Z} _ _ _ _ _ _ f g f' g' hf hg := by
    have h := FwdFDerivMonad.comp_rule (m := m) hf
      (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule
        (HasFwdFDeriv.comp_rule hg Prod.fst.arg_self.HasFwdFDeriv_proj_rule)
        (Prod.snd.arg_self.HasFwdFDeriv_proj_rule (K := K) (X := X) (Y := ρ)))
    convert h using 2
  bind_rule := by
    intro X Y Z _ _ _ _ _ _ g f g' f' hg hf
    have hmap : HasFwdFDeriv K (fun p : (X × ρ) × Y => ((p.1.1, p.2), p.1.2))
        (fun p dp => (((p.1.1, p.2), p.1.2), ((dp.1.1, dp.2), dp.1.2))) := by
      data_synth
    have h := FwdFDerivMonad.bind_rule (m := m) hg (FwdFDerivMonad.comp_rule (m := m) hf hmap)
    convert h using 2
    all_goals rfl

omit [LawfulMonad m'] in
/-- `read`: the environment and its tangent. -/
theorem ReaderT.read_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] :
    HasFwdFDerivM K (fun _ : X => (read : ReaderT ρ m ρ))
      (fun _ _ => (read : ReaderT (ρ × ρ) m' (ρ × ρ))) := by
  have h := FwdFDerivMonad.pure_rule (K := K) (m := m)
    (f := fun xr : X × ρ => xr.2) (f' := fun xr dxr => (xr.2, dxr.2)) (by data_synth)
  show FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m)
    (fun xr : X × ρ => (read : ReaderT ρ m ρ).run xr.2)
    (fun xr dxr => (read : ReaderT (ρ × ρ) m' (ρ × ρ)).run (xr.2, dxr.2))
  convert h using 2
  · rfl
  · funext dxr
    rfl

end ReaderT

end NumLeanAD
