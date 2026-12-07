/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasVecFwdFDeriv.Lambda
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Vectorized forward mode of `Fin.foldl`

The batch of the accumulator rides along the fold: the step's derivative at the packed `(x, a)`
with the batch `(dX, dA)`, as forward mode's `Fin.foldl.arg_initf.HasFwdFDeriv_rule`, by the same
induction.
-/

@[expose] public section

namespace NumLeanAD

open VecTangent

variable
  {K : Type*} [RCLike K] {I : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {XI : Type*} [BatchOps XI] [SMul K XI] [VecTangent K I X XI]

@[data_synth]
theorem Fin.foldl.arg_initf.HasVecFwdFDeriv_rule {n : ℕ}
    {A : Type*} [NormedAddCommGroup A] [NormedSpace K A]
    {AI : Type*} [BatchOps AI] [SMul K AI] [VecTangent K I A AI]
    (init : X → A) {init' : X → XI → A × AI} (hinit : HasVecFwdFDeriv K I init init')
    (f : X → A → Fin n → A) {f' : Fin n → X × A → XI × AI → A × AI}
    (hf : ∀ i, HasVecFwdFDeriv K I (fun xa : X × A => f xa.1 xa.2 i) (f' i)) :
    HasVecFwdFDeriv K I
      (fun x => Fin.foldl n (f x) (init x))
      (fun x dX =>
        let' (a₀, dA₀) := init' x dX
        let' (a, dA) := Fin.foldl n (fun adA i =>
          let' (a, dA) := adA
          f' i (x, a) (dX, dA)) (a₀, dA₀)
        (a, dA)) := by
  induction n generalizing init init' with
  | zero => exact hinit
  | succ n ih =>
    exact ih (fun x => f x (init x) 0)
      (HasVecFwdFDeriv.comp_rule (hf 0)
        (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule HasVecFwdFDeriv.id_rule hinit))
      (fun x a i => f x a i.succ) (fun i => hf i.succ)

end NumLeanAD
