/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasVecFwdFDeriv.Lambda
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Vectorized forward mode: the arity lemmas of `autodiff`

The `fn` rule of a primitive `F` from its uncurried theorem, as `HasFwdFDeriv.fn_rule_of_uncurried₁`
to `₄` do in forward mode: `comp_rule` after `Prod.mk` steps, the batches paired as the points.
-/

@[expose] public section

namespace NumLeanAD.Autodiff

open VecTangent

variable
  {K : Type*} [RCLike K] {I : Type*}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
  {VI : Type*} [BatchOps VI] [SMul K VI] [VecTangent K I V VI]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {XI : Type*} [BatchOps XI] [SMul K XI] [VecTangent K I X XI]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {YI : Type*} [BatchOps YI] [SMul K YI] [VecTangent K I Y YI]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]
  {ZI : Type*} [BatchOps ZI] [SMul K ZI] [VecTangent K I Z ZI]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace K U]
  {UI : Type*} [BatchOps UI] [SMul K UI] [VecTangent K I U UI]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]
  {WI : Type*} [BatchOps WI] [SMul K WI] [VecTangent K I W WI]

theorem HasVecFwdFDeriv.fn_rule_of_uncurried₁ {F : X → W} {F' : X → XI → W × WI}
    (hF : HasVecFwdFDeriv K I F F') {f : V → X} {f' : V → VI → X × XI}
    (hf : HasVecFwdFDeriv K I f f') :
    HasVecFwdFDeriv K I (fun v => F (f v))
      (fun v dV =>
        let' (a, dA) := f' v dV
        F' a dA) :=
  HasVecFwdFDeriv.comp_rule hF hf

theorem HasVecFwdFDeriv.fn_rule_of_uncurried₂ {F : X → Y → W}
    {F' : X × Y → XI × YI → W × WI}
    (hF : HasVecFwdFDeriv K I (fun p : X × Y => F p.1 p.2) F') {f : V → X} {g : V → Y}
    {f' : V → VI → X × XI} {g' : V → VI → Y × YI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I (fun v => F (f v) (g v))
      (fun v dV =>
        let' (a, dA) := f' v dV
        let' (b, dB) := g' v dV
        F' (a, b) (dA, dB)) :=
  HasVecFwdFDeriv.comp_rule hF (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule hf hg)

theorem HasVecFwdFDeriv.fn_rule_of_uncurried₃ {F : X → Y → Z → W}
    {F' : X × (Y × Z) → XI × (YI × ZI) → W × WI}
    (hF : HasVecFwdFDeriv K I (fun p : X × (Y × Z) => F p.1 p.2.1 p.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z}
    {f' : V → VI → X × XI} {g' : V → VI → Y × YI} {h' : V → VI → Z × ZI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') (hh : HasVecFwdFDeriv K I h h') :
    HasVecFwdFDeriv K I (fun v => F (f v) (g v) (h v))
      (fun v dV =>
        let' (a, dA) := f' v dV
        let' (b, dB) := g' v dV
        let' (c, dC) := h' v dV
        F' (a, (b, c)) (dA, (dB, dC))) :=
  HasVecFwdFDeriv.comp_rule hF
    (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule hf (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule hg hh))

theorem HasVecFwdFDeriv.fn_rule_of_uncurried₄ {F : X → Y → Z → U → W}
    {F' : X × (Y × (Z × U)) → XI × (YI × (ZI × UI)) → W × WI}
    (hF : HasVecFwdFDeriv K I (fun p : X × (Y × (Z × U)) => F p.1 p.2.1 p.2.2.1 p.2.2.2) F')
    {f : V → X} {g : V → Y} {h : V → Z} {k : V → U}
    {f' : V → VI → X × XI} {g' : V → VI → Y × YI} {h' : V → VI → Z × ZI} {k' : V → VI → U × UI}
    (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') (hh : HasVecFwdFDeriv K I h h')
    (hk : HasVecFwdFDeriv K I k k') :
    HasVecFwdFDeriv K I (fun v => F (f v) (g v) (h v) (k v))
      (fun v dV =>
        let' (a, dA) := f' v dV
        let' (b, dB) := g' v dV
        let' (c, dC) := h' v dV
        let' (d, dD) := k' v dV
        F' (a, (b, (c, d))) (dA, (dB, (dC, dD)))) :=
  HasVecFwdFDeriv.comp_rule hF
    (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule hf (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule hg
      (Prod.mk.arg_a0a1.HasVecFwdFDeriv_comp_rule hh hk)))

end NumLeanAD.Autodiff
