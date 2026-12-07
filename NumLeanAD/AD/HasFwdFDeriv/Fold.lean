/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasFwdFDeriv.Arith
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The fold rules of forward mode

`Finset.sum` and `Fin.foldl`.
-/

@[expose] public section

open NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]

@[data_synth]
theorem Finset.sum.arg_f.HasFwdFDeriv_rule {n : ℕ}
    {f : X → Fin n → Y} {f' : Fin n → X → X → Y×Y}
    (hf : ∀ i, HasFwdFDeriv K (f · i) (f' i)) :
    HasFwdFDeriv K
      (fun x => ∑ i, f x i)
      (fun x dx => ∑ i, let ydy := f' i x dx; ydy) := by
  have hv : ∀ i x dx, (f' i x dx).1 = f x i := fun i => (hf i).val
  choose df hdf hdf' using fun i => (hf i).deriv
  have e : (fun x => ∑ i, f x i) = ∑ i, (f · i) := by
    funext x
    simp only [Finset.sum_apply]
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => ∑ i, df i x)
  · intro x
    rw [e]
    exact HasFDerivAt.sum fun i _ => hdf i x
  · intro x dx
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, hv]
    · simp only [Prod.snd_sum, ← hdf', _root_.sum_apply]

@[data_synth]
theorem Fin.foldl.arg_initf.HasFwdFDeriv_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A]
    (init : X → A) {init'} (hinit : HasFwdFDeriv K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X×A → X×A → A×A}
    (hf : ∀ i, HasFwdFDeriv K (fun xa : X×A => f xa.1 xa.2 i) (f' i)) :
    HasFwdFDeriv K
      (fun x => Fin.foldl n (f x) (init x))
      (fun x dx =>
        let' (a₀, da₀) := init' x dx;
        let' (a, da) := Fin.foldl n (fun ada i =>
          let' (a, da) := ada;
          f' i (x, a) (dx, da)) (a₀, da₀);
        (a, da)) := by
  -- `Fin.foldl (n+1) f a = Fin.foldl n (f · ·.succ) (f a 0)` by definition, on the values and on
  -- the witness alike, so the step `n + 1` is the step `n` from the initial value `f x (init x) 0`
  induction n generalizing init init' with
  | zero => exact hinit
  | succ n ih =>
    exact ih (fun x => f x (init x) 0)
      (HasFwdFDeriv.comp_rule (hf 0)
        (Prod.mk.arg_a0a1.HasFwdFDeriv_comp_rule HasFwdFDeriv.id_rule hinit))
      (fun x a i => f x a i.succ) (fun i => hf i.succ)
