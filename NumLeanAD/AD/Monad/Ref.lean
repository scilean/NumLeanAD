/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.Monad.Fwd
public import NumLeanAD.AD.Monad.Rev
meta import NumLeanAD.Meta.Tactic.DataSynth.Elab
import NumLeanAD.Meta.Tactic.DataSynth.Elab

/-!
# Differentiable references

A program over references (`IO.Ref`) is differentiable when it is written against an interface,
`MonadRefOf ρ α m` (read and write the reference `r : ρ` holding an `α`), and differentiated in a
model, the store as a function `ρ → α` in a state monad: the derivative is the `StateT` one
(`AD/Monad/Fwd.lean`), whose state carries the store's tangent, a second store. The derivative
program is again a program over references, of pairs `(value, tangent)`: in `IO` every registered
reference has a tangent reference beside it (`DiffRefs`), `get` reads both, `set r v` writes `v`
and its tangent (a constant `v` resets the tangent to `0`).

The guarantee is the model's: a program polymorphic in the monad, run in `IO` with the references
of `DiffRefs`, computes what the model computes as long as `IO.Ref` behaves as a store (get after
set, independence of distinct references), the usual assumption on `IO`, not provable inside
Lean. `docs/design/monadic.md`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint inner_pi_def)

/-- Read and write references `r : ρ` holding values of `α`. -/
class MonadRefOf (ρ : Type) (α : outParam Type) (m : Type → Type) where
  getRef : ρ → m α
  setRef : ρ → α → m PUnit

export MonadRefOf (getRef setRef)

/-- The model: the store of `n` references as a function, in a state monad; a write is
`Function.update`. -/
instance {n : ℕ} {α : Type} {m : Type → Type} [Monad m] :
    MonadRefOf (Fin n) α (StateT (Fin n → α) m) where
  getRef r := fun h => pure (h r, h)
  setRef r v := fun h => pure (PUnit.unit, Function.update h r v)

@[simp] theorem run_getRef_model {n : ℕ} {α : Type} {m : Type → Type} [Monad m] (r : Fin n)
    (h : Fin n → α) : (getRef r : StateT (Fin n → α) m α).run h = pure (h r, h) := rfl

@[simp] theorem run_setRef_model {n : ℕ} {α : Type} {m : Type → Type} [Monad m] (r : Fin n) (v : α)
    (h : Fin n → α) :
    (setRef r v : StateT (Fin n → α) m PUnit).run h = pure (PUnit.unit, Function.update h r v) := rfl

/-- The derivative's model: the value store and the tangent store, a reference reads both. -/
instance {n : ℕ} {α : Type} {m : Type → Type} [Monad m] :
    MonadRefOf (Fin n) (α × α) (StateT ((Fin n → α) × (Fin n → α)) m) where
  getRef r := fun h => pure ((h.1 r, h.2 r), h)
  setRef r v := fun h => pure (PUnit.unit, (Function.update h.1 r v.1, Function.update h.2 r v.2))

section Update

variable {K : Type} [RCLike K] {n : ℕ} {α : Type} [NormedAddCommGroup α] [NormedSpace K α]
  {X : Type} [NormedAddCommGroup X] [NormedSpace K X]

/-- A write into a store, `(h, v) ↦ Function.update h r v`, is a continuous linear map of the pair:
the store plus the change at `r`. -/
def updateCLM (K : Type) [RCLike K] {n : ℕ} {α : Type} [NormedAddCommGroup α] [NormedSpace K α]
    (r : Fin n) : ((Fin n → α) × α) →L[K] (Fin n → α) :=
  ContinuousLinearMap.fst K (Fin n → α) α +
    (ContinuousLinearMap.single K (fun _ : Fin n => α) r).comp
      (ContinuousLinearMap.snd K (Fin n → α) α -
        (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst K (Fin n → α) α))

theorem updateCLM_apply (r : Fin n) (hv : (Fin n → α) × α) :
    updateCLM K (α := α) r hv = Function.update hv.1 r hv.2 := by
  funext r'
  by_cases e : r' = r
  · subst e; simp [updateCLM]
  · simp [updateCLM, e]

/-- `Function.update (h x) r (v x)`: the tangent is the update of the store's tangent by the
value's. Not a `@[data_synth]` rule: the value type `α` occurs in the rule's pattern only under the
binder of `Fin n → α`, where `Sym`'s matcher does not assign variables (the rule is rejected with a
type mask). -/
theorem Function.update.arg_fa.HasFwdFDeriv_rule (r : Fin n) {h : X → Fin n → α} {v : X → α}
    {h' : X → X → (Fin n → α) × (Fin n → α)} {v' : X → X → α × α}
    (hh : HasFwdFDeriv K h h') (hv : HasFwdFDeriv K v v') :
    HasFwdFDeriv K (fun x => Function.update (h x) r (v x))
      (fun x dx => (Function.update (h' x dx).1 r (v' x dx).1,
        Function.update (h' x dx).2 r (v' x dx).2)) := by
  have hu : HasFwdFDeriv K (fun hv : (Fin n → α) × α => Function.update hv.1 r hv.2)
      (fun hv dhv => (Function.update hv.1 r hv.2, Function.update dhv.1 r dhv.2)) :=
    hasFwdFDeriv_from_hasFDerivAt (df := fun _ => updateCLM K (α := α) r)
      (fun hv => by
        have e : (fun hv : (Fin n → α) × α => Function.update hv.1 r hv.2) = ⇑(updateCLM K (α := α) r) :=
          funext fun hv => (updateCLM_apply r hv).symm
        rw [e]; exact (updateCLM K (α := α) r).hasFDerivAt)
      (fun hv dhv => by rw [updateCLM_apply])
  exact HasFwdFDeriv.comp_rule hu (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule hh hv)

end Update

section Rules

variable {K : Type} [RCLike K] {m m' : Type → Type} [Monad m] [Monad m']
  [FwdFDerivMonad K m m'] [LawfulMonad m']
  {n : ℕ} {α : Type} [NormedAddCommGroup α] [NormedSpace K α]

/-- `getRef r` in the model: the value and the tangent of the reference. -/
theorem getRef_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] (r : Fin n) :
    HasFwdFDerivM K (fun _ : X => (getRef r : StateT (Fin n → α) m α))
      (fun _ _ => (getRef r : StateT ((Fin n → α) × (Fin n → α)) m' (α × α))) := by
  have h := FwdFDerivMonad.pure_rule (K := K) (m := m)
    (f := fun xh : X × (Fin n → α) => (xh.2 r, xh.2))
    (f' := fun xh dxh => ((xh.2 r, xh.2), (dxh.2 r, dxh.2)))
    (hasFwdFDeriv_from_hasFDerivAt
      (df := fun _ => ((ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd K X (Fin n → α))).prod
        (ContinuousLinearMap.snd K X (Fin n → α)))
      (fun _ => ContinuousLinearMap.hasFDerivAt _) (fun _ _ => rfl))
  show FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m)
    (fun xh : X × (Fin n → α) => (getRef r : StateT (Fin n → α) m α).run xh.2)
    (StateT.fwdRun fun _ _ => (getRef r : StateT ((Fin n → α) × (Fin n → α)) m' (α × α)))
  convert h using 2
  · rfl
  · funext dxh
    show _ <$> pure _ = _
    rw [map_pure]

/-- `setRef r (f x)` in the model: the reference's tangent is the tangent of `f x` (`0` for a
constant: the reset). -/
theorem setRef_rule {X : Type} [NormedAddCommGroup X] [NormedSpace K X] (r : Fin n)
    {f : X → α} {f' : X → X → α × α} (hf : HasFwdFDeriv K f f') :
    HasFwdFDerivM K (fun x => (setRef r (f x) : StateT (Fin n → α) m PUnit))
      (fun x dx => (setRef r (f' x dx) : StateT ((Fin n → α) × (Fin n → α)) m' PUnit) >>= fun _ =>
        pure (PUnit.unit, PUnit.unit)) := by
  have hu : HasFwdFDeriv K
      (fun xh : X × (Fin n → α) => (PUnit.unit, Function.update xh.2 r (f xh.1)))
      (fun xh dxh => ((PUnit.unit, Function.update xh.2 r (f' xh.1 dxh.1).1),
        (PUnit.unit, Function.update dxh.2 r (f' xh.1 dxh.1).2))) := by
    have h := Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule (HasFwdFDeriv.const_rule (K := K) (X := X × (Fin n → α)) PUnit.unit)
      (Function.update.arg_fa.HasFwdFDeriv_rule r Prod.snd.arg_self.HasFwdFDeriv_proj_rule
        (HasFwdFDeriv.comp_rule hf Prod.fst.arg_self.HasFwdFDeriv_proj_rule))
    exact hasFwdFDeriv_from_hasFwdFDeriv h rfl
  have h := FwdFDerivMonad.pure_rule (K := K) (m := m) hu
  show FwdFDerivMonad.HasFwdFDerivM (K := K) (m := m)
    (fun xh : X × (Fin n → α) => (setRef r (f xh.1) : StateT (Fin n → α) m PUnit).run xh.2)
    (StateT.fwdRun fun x dx => (setRef r (f' x dx) : StateT ((Fin n → α) × (Fin n → α)) m' PUnit) >>=
      fun _ => pure (PUnit.unit, PUnit.unit))
  convert h using 2
  · rfl
  · funext dxh
    show _ <$> (pure _ >>= fun _ => pure _) = _
    simp only [pure_bind, map_pure]

end Rules

/-! ### Reverse mode: cotangent references

The derivative's model is again a store, of cotangents: the pullback's state (`StateT`'s reverse
mode, `AD/Monad/Rev.lean`). `getRef r`'s pullback adds the value's cotangent to the cotangent of `r`;
`setRef r v`'s pullback reads the cotangent of `r` (the cotangent of `v`) and resets it to `0`, the
mirror of forward mode's tangent reset. The pullbacks are again programs over references,
`getRef`/`setRef` on the cotangent store. -/

section RevRules

variable {K : Type} [RCLike K] {n : ℕ} {α : Type} [NormedAddCommGroup α] [NormedSpace K α]
  [Inner K α] [AdjointSpace K α]

omit [NormedAddCommGroup α] [NormedSpace K α] [AdjointSpace K α] in
/-- The inner product with an updated store. -/
theorem inner_update_add (f g : Fin n → α) (r : Fin n) (v : α) :
    inner K (Function.update f r v) g + inner K (f r) (g r) = inner K f g + inner K v (g r) := by
  rw [inner_pi_def, inner_pi_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have e : ∀ i ∈ Finset.univ.erase r,
      inner K (Function.update f r v i) (g i) = inner K (f i) (g i) := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_congr rfl e, Function.update_self]
  abel

/-- The adjoint of a write: the cotangent of the store with `r` zeroed, and the cotangent at `r`. -/
theorem updateCLM_hasAdjoint (r : Fin n) :
    HasAdjoint K (fun hv => updateCLM K (α := α) r hv)
      (fun dH => (Function.update dH r 0, dH r)) := by
  constructor
  intro hv dH
  show inner K (Function.update dH r 0) hv.1 + inner K (dH r) hv.2 = _
  rw [updateCLM_apply]
  have h1 := inner_update_add (K := K) dH hv.1 r 0
  have h2 := inner_update_add (K := K) hv.1 dH r hv.2
  rw [AdjointSpace.inner_zero_left, add_zero] at h1
  have h2' := congrArg (starRingEnd K) h2
  simp only [map_add, AdjointSpace.inner_conj_symm] at h2'
  linear_combination h1 - h2'

/-- A write, in reverse mode. -/
theorem update_hasRevFDeriv (r : Fin n) :
    HasRevFDeriv K (fun hv : (Fin n → α) × α => Function.update hv.1 r hv.2)
      (fun hv => (Function.update hv.1 r hv.2, fun dH => (Function.update dH r 0, dH r))) := by
  refine ⟨fun _ => rfl, fun _ => updateCLM K (α := α) r, fun hv => ?_,
    fun _ => updateCLM_hasAdjoint r⟩
  have e : (fun hv : (Fin n → α) × α => Function.update hv.1 r hv.2) = ⇑(updateCLM K (α := α) r) :=
    funext fun hv => (updateCLM_apply r hv).symm
  rw [e]; exact (updateCLM K (α := α) r).hasFDerivAt

variable {m m' : Type → Type} [Monad m] [Monad m'] [RevFDerivMonad K m m'] [LawfulMonad m']
  {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]

/-- `getRef r`: the pullback adds the value's cotangent to the cotangent of `r`. -/
theorem getRef_rev_rule (r : Fin n) :
    HasRevFDerivM K (fun _ : X => (getRef r : StateT (Fin n → α) m α))
      (fun _ => (getRef r : StateT (Fin n → α) m' α) >>= fun v =>
        pure (v, fun dv =>
          (getRef r : StateT (Fin n → α) m' α) >>= fun d =>
            (setRef r (dv + d) : StateT (Fin n → α) m' PUnit) >>= fun _ => pure 0)) := by
  have hp : HasRevFDeriv K (fun xh : X × (Fin n → α) => (xh.2 r, xh.2))
      (fun xh => ((xh.2 r, xh.2), fun d => (0, Function.update d.2 r (d.1 + d.2 r)))) := by
    refine ⟨fun _ => rfl, fun _ => ((ContinuousLinearMap.proj r).comp
        (ContinuousLinearMap.snd K X (Fin n → α))).prod (ContinuousLinearMap.snd K X (Fin n → α)),
      fun _ => ?_, fun _ => ⟨fun dxh d => ?_⟩⟩
    · exact ContinuousLinearMap.hasFDerivAt (((ContinuousLinearMap.proj r).comp
        (ContinuousLinearMap.snd K X (Fin n → α))).prod (ContinuousLinearMap.snd K X (Fin n → α)))
    show inner K (0 : X) dxh.1 + inner K (Function.update d.2 r (d.1 + d.2 r)) dxh.2 =
      inner K d.1 (dxh.2 r) + inner K d.2 dxh.2
    have h := inner_update_add (K := K) d.2 dxh.2 r (d.1 + d.2 r)
    rw [AdjointSpace.inner_add_left] at h
    rw [AdjointSpace.inner_zero_left]
    linear_combination h
  have h := RevFDerivMonad.pure_rule (K := K) (m := m) hp
  show RevFDerivMonad.HasRevFDerivM (K := K) (m := m)
    (fun xh : X × (Fin n → α) => (getRef r : StateT (Fin n → α) m α).run xh.2) (StateT.revRun _)
  convert h using 2
  · rfl
  · simp [StateT.revRun]

/-- `setRef r (f x)`: the pullback reads the cotangent of `r`, the cotangent of `f x`, and resets
it to `0` (the old value is overwritten). -/
theorem setRef_rev_rule (r : Fin n) {f : X → α} {f' : X → α × (α → X)} (hf : HasRevFDeriv K f f') :
    HasRevFDerivM K (fun x => (setRef r (f x) : StateT (Fin n → α) m PUnit))
      (fun x => (setRef r (f' x).1 : StateT (Fin n → α) m' PUnit) >>= fun _ =>
        pure (PUnit.unit, fun _ => (getRef r : StateT (Fin n → α) m' α) >>= fun dv =>
          (setRef r 0 : StateT (Fin n → α) m' PUnit) >>= fun _ => pure ((f' x).2 dv))) := by
  have hp : HasRevFDeriv K (fun xh : X × (Fin n → α) => (PUnit.unit, Function.update xh.2 r (f xh.1)))
      (fun xh => ((PUnit.unit, Function.update xh.2 r (f' xh.1).1),
        fun d => ((f' xh.1).2 (d.2 r), Function.update d.2 r 0))) := by
    have hv := Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _
      (Prod.snd.arg_self.HasRevFDeriv_simple_rule (K := K) (X := X) (Y := Fin n → α))
      (HasRevFDeriv.toHasRevFDerivUpdate (HasRevFDeriv.comp_rule _ _
        (Prod.fst.arg_self.HasRevFDeriv_simple_rule (K := K) (X := X) (Y := Fin n → α)) hf))
    have hu := HasRevFDeriv.comp_rule _ _ hv (update_hasRevFDeriv (K := K) r)
    have h := Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule _ _
      (HasRevFDeriv.const_rule (K := K) (X := X × (Fin n → α)) PUnit.unit)
      (HasRevFDeriv.toHasRevFDerivUpdate hu)
    refine hasRevFDeriv_from_hasRevFDeriv h ?_
    funext xh
    refine Prod.ext rfl ?_
    funext d
    simp
  have h := RevFDerivMonad.pure_rule (K := K) (m := m) hp
  show RevFDerivMonad.HasRevFDerivM (K := K) (m := m)
    (fun xh : X × (Fin n → α) => (setRef r (f xh.1) : StateT (Fin n → α) m PUnit).run xh.2)
    (StateT.revRun _)
  convert h using 2
  · rfl
  · simp [StateT.revRun]

end RevRules

/-! ### In `IO`: references with tangent references -/

/-- The registered references, `n` of them: the values. -/
structure Refs (α : Type) (n : ℕ) where
  vals : Vector (IO.Ref α) n

/-- The registered references with their tangents. -/
structure DiffRefs (α : Type) (n : ℕ) where
  vals : Vector (IO.Ref α) n
  tans : Vector (IO.Ref α) n

instance {α : Type} {n : ℕ} : MonadRefOf (Fin n) α (ReaderT (Refs α n) IO) where
  getRef r := fun refs => refs.vals[r].get
  setRef r v := fun refs => refs.vals[r].set v

instance {α : Type} {n : ℕ} : MonadRefOf (Fin n) (α × α) (ReaderT (DiffRefs α n) IO) where
  getRef r := fun refs => do return (← refs.vals[r].get, ← refs.tans[r].get)
  setRef r v := fun refs => do refs.vals[r].set v.1; refs.tans[r].set v.2

end NumLeanAD
