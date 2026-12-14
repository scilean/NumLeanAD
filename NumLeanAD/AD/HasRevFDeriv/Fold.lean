/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv.Arith
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The fold rules of reverse mode

`Finset.sum` and `Fin.foldl`, for both relations.
-/

@[expose] public section

open NumLeanAD ComplexConjugate
open NumLean (AdjointSpace HasAdjoint hasAdjoint_id)

open ComplexConjugate

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]

set_option linter.unusedVariables false in
@[data_synth]
theorem Finset.sum.arg_f.HasRevFDeriv_rule {n : ℕ}
    (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDeriv K (fun x => ∑ i, f x i)
      (fun x =>
        (∑ i, f x i, fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dx := df' dy dx
            dx) (0 : X))) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have e : (fun x => ∑ i, f x i) = ∑ i, (f · i) := by
    funext x
    simp only [Finset.sum_apply]
  refine ⟨fun x => rfl, fun x => ∑ i, df i x, fun x => ?_, fun x => ?_⟩
  · rw [e]
    exact HasFDerivAt.sum fun i _ => hdf i x
  · have h := HasAdjoint.sum (f := fun i dx => df i x dx) (f' := fun i dy => df' i x dy)
      fun i => hda i x
    have e2 : (fun dx => (∑ i, df i x) dx) = fun dx => ∑ i, df i x dx := by
      funext dx
      simp only [_root_.sum_apply]
    refine HasAdjoint.congr_adj _ _ _ (e2 ▸ h) ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum', zero_add]

set_option linter.unusedVariables false in
@[data_synth]
theorem Finset.sum.arg_f.HasRevFDerivUpdate_rule {n : ℕ}
    (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDerivUpdate K (fun x => ∑ i, f x i)
      (fun x =>
        (∑ i, f x i, fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dx := df' dy dx
            dx) dx)) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have e : (fun x => ∑ i, f x i) = ∑ i, (f · i) := by
    funext x
    simp only [Finset.sum_apply]
  have h : ∀ x, HasAdjoint K (fun dx => (∑ i, df i x) dx) (fun dy => ∑ i, df' i x dy) := by
    intro x
    have h := HasAdjoint.sum (f := fun i dx => df i x dx) (f' := fun i dy => df' i x dy)
      fun i => hda i x
    have e2 : (fun dx => (∑ i, df i x) dx) = fun dx => ∑ i, df i x dx := by
      funext dx
      simp only [_root_.sum_apply]
    exact e2 ▸ h
  refine ⟨fun x => rfl, fun x => ∑ i, df i x, fun x => ?_, fun x => (h x).clm, fun x => h x,
    fun x dy dx => ?_⟩
  · rw [e]
    exact HasFDerivAt.sum fun i _ => hdf i x
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum']

set_option linter.unusedVariables false in
/-- The reverse update rule of `Fin.foldl` with an arbitrary initial closure `c` and final map
`fin` (the pullback of `init` is `fin ∘ c`): the generalization the induction on `n` needs, since
`Fin.foldl (n+1) f a = Fin.foldl n (f · ·.succ) (f a 0)` by definition, on the values and on the
witness alike, and the step `0` moves into the closure. -/
private theorem Fin.foldl.hasRevFDerivUpdate_aux {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]
    (init : X → A) (a₀ : X → A) (c : X → A → X → A × X) (fin : X → A → X → X)
    (hinit : HasRevFDerivUpdate K init
      (fun x => (a₀ x, fun da dx => let' (da, dx) := c x da dx; fin x da dx)))
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDerivUpdate K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀ x, c x)
        (a, fun da dx =>
          let' (da, dx) := df da dx
          fin x da dx)) := by
  induction n generalizing init a₀ c fin with
  | zero => exact hinit
  | succ n ih =>
    refine ih (fun x => f x (init x) 0) (fun x => (f' 0 (x, a₀ x)).1)
      (fun x da dx =>
        let' (dx, da) := (f' 0 (x, a₀ x)).2 da (dx, 0)
        let' (da, dx) := c x da dx
        (da, dx)) fin ?_ (fun x a i => f x a i.succ) (fun i => hf i.succ)
    obtain ⟨hiv, di, hid, di', hia, hiu⟩ := hinit
    obtain ⟨h0v, d0, h0d, d0', h0a, h0u⟩ := hf 0
    have hiv' : ∀ x, a₀ x = init x := hiv
    have hiu' : ∀ x da dx, fin x (c x da dx).1 (c x da dx).2 = dx + di' x da := hiu
    refine ⟨fun x => ?_,
      fun x => (d0 (x, init x)).comp ((ContinuousLinearMap.id K X).prod (di x)), fun x => ?_,
      fun x => (ContinuousLinearMap.fst K X A).comp (d0' (x, init x))
        + (di' x).comp ((ContinuousLinearMap.snd K X A).comp (d0' (x, init x))),
      fun x => ?_, fun x da dx => ?_⟩
    · simp only [h0v, hiv']
    · exact (h0d (x, init x)).comp (f := fun x => (x, init x)) x
        ((hasFDerivAt_id x).prodMk (hid x))
    · have e : (fun dx => ((d0 (x, init x)).comp ((ContinuousLinearMap.id K X).prod (di x))) dx) =
          fun dx => d0 (x, init x) (dx, di x dx) := rfl
      refine HasAdjoint.congr_adj _ _ _
        (e ▸ HasAdjoint.comp (h0a (x, init x)) (HasAdjoint.prodMk hasAdjoint_id (hia x))) ?_
      funext da
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
    · simp only [hiv', h0u, hiu', add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add,
        zero_add, add_assoc]

set_option linter.unusedVariables false in
@[data_synth]
theorem Fin.foldl.arg_initf.HasRevFDerivUpdate_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDerivUpdate K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀, fun da dx => (da, dx))
        (a, fun da dx =>
          let' (da, dx) := df da dx
          let dx := dinit da dx
          dx)) :=
  Fin.foldl.hasRevFDerivUpdate_aux init (fun x => (init' x).1) (fun _ da dx => (da, dx))
    (fun x => (init' x).2) hinit f hf

set_option linter.unusedVariables false in
@[data_synth]
theorem Fin.foldl.arg_initf.HasRevFDeriv_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasRevFDeriv K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := Fin.foldl n
          (fun (adf : A × (A → X → A×X)) (i : Fin n) =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
          (a₀, fun da dx => (da, dx))
        (a, fun da =>
          let' (da, dx) := df da 0
          let dx := dinit da dx
          dx)) :=
  (Fin.foldl.arg_initf.HasRevFDerivUpdate_rule init hinit f hf).toHasRevFDeriv
