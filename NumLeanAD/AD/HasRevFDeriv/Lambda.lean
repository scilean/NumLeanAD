/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv.Basic
public import NumLeanAD.AD.HasRevFDeriv.Decomposition
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The lambda-calculus rules of reverse mode

`id`, `const`, `comp`, `let`, `letIn`, `pi`, `proj` for both relations; `Prod.mk`, `Prod.fst`,
`Prod.snd`. The decompositions of the domain (the `proj_rule`s' hypothesis), the lenses and the
restrictions of a rule to a component are in `Decomposition.lean`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint hasAdjoint_id hasAdjoint_zero inner_pi_def)

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]

----------------------------------------------------------------------------------------------------
-- Lambda Theorems ---------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

namespace HasRevFDeriv

@[data_synth]
theorem id_rule : HasRevFDeriv K (fun x : X => x) (fun x => (x,fun dy => dy)) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.id K X, fun x => hasFDerivAt_id x,
    fun _ => hasAdjoint_id⟩

@[data_synth]
theorem const_rule (y : Y) : HasRevFDeriv K (fun _ : X => y) (fun _ => (y, fun _ => 0)) :=
  ⟨fun _ => rfl, fun _ => 0, fun x => hasFDerivAt_const y x, fun _ => hasAdjoint_zero⟩

@[data_synth]
theorem comp_rule (g : X → Y) (f : Y → Z) {g' f'}
    (hg : HasRevFDeriv K g g') (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K
      (fun x => f (g x))
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' y
        (z, fun dz =>
          let dy := df' dz
          let dx := dg' dy
          dx)) := by
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_, fun x => (df (g x)).comp (dg x), fun x => (hfd (g x)).comp x (hgd x),
    fun x => ?_⟩
  · simp only [hgv, hfv]
  · have e : (fun dx => ((df (g x)).comp (dg x)) dx) = fun dx => df (g x) (dg x dx) := rfl
    refine HasAdjoint.congr_adj _ _ _ (e ▸ HasAdjoint.comp (hfa (g x)) (hga x)) ?_
    funext dz
    simp only [hgv]

@[data_synth]
theorem let_rule (g : X → Y) (f : Y → X → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDeriv K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasRevFDeriv K
      (fun x =>
        let y := g x
        f y x)
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' (y,x)
        (z, fun dz =>
          let' (dy, dx) := df' dz
          let dx := dg' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_,
    fun x => (df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X)), fun x => ?_,
    fun x => ?_⟩
  · simp only [hgv, hfv]
  · exact (hfd (g x, x)).comp (f := fun x => (g x, x)) x ((hgd x).prodMk (hasFDerivAt_id x))
  · have e : (fun dx => ((df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X))) dx) =
        fun dx => df (g x, x) (dg x dx, dx) := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (hfa (g x, x)) (HasAdjoint.prodMk (hga x) hasAdjoint_id)) ?_
    funext dz
    simp only [hgv, hgu, add_comm]

set_option linter.unusedVariables false in
/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDeriv K (fun x i => f x i)
      (fun x =>
        (fun i => f x i, fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy i
            let dx := df' dyi dx
            dx) (0 : X))) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  refine ⟨fun x => rfl, fun x => ContinuousLinearMap.pi fun i => df i x, fun x => ?_, fun x => ?_⟩
  · refine hasFDerivAt_pi'.2 fun i => ?_
    rw [ContinuousLinearMap.proj_pi]
    exact hdf i x
  · have h : HasAdjoint K (fun dx => ContinuousLinearMap.pi (fun i => df i x) dx)
        (fun dy => ∑ i, df' i x (dy i)) := by
      constructor
      intro dx dy
      rw [AdjointSpace.sum_inner, inner_pi_def]
      exact Finset.sum_congr rfl fun i _ => (hda i x).adjoint_inner_left dx (dy i)
    refine HasAdjoint.congr_adj _ _ _ h ?_
    funext dy
    simp only [hdu, Fin.foldl_add_eq_add_sum', zero_add]

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasRevFDeriv K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) (hdec : Decomposition K p₁ p₂ q) :
    HasRevFDeriv K f
      (fun x =>
        let x₁ := p₁ x
        let' (y,dg') := g' x₁
        (y, fun dy =>
          let dx₁ := dg' dy
          let dx := q dx₁ 0
          dx)) := by
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  let P : X →L[K] X₁ := ⟨IsLinearMap.mk' p₁ hp₁.linear, hp₁.cont⟩
  subst hf
  exact ⟨fun x => hgv (p₁ x), fun x => (dg (p₁ x)).comp P,
    fun x => (hgd (p₁ x)).comp x P.hasFDerivAt,
    fun x => ⟨fun dx dy => (HasAdjoint.comp (hga (p₁ x)) hdec.adj₁).adjoint_inner_left dx dy⟩⟩

end HasRevFDeriv

namespace HasRevFDerivUpdate

@[data_synth]
theorem id_rule : HasRevFDerivUpdate K (fun x : X => x) (fun x => (x, fun dx dx' => dx' + dx)) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.id K X, fun x => hasFDerivAt_id x,
    fun _ => ContinuousLinearMap.id K X, fun _ => hasAdjoint_id, fun _ _ _ => rfl⟩

@[data_synth]
theorem const_rule {y : Y} :
    HasRevFDerivUpdate K (fun _ : X => (y : Y)) (fun _ => (y, fun _ dx => dx)) :=
  ⟨fun _ => rfl, fun _ => 0, fun x => hasFDerivAt_const y x, fun _ => 0, fun _ => hasAdjoint_zero,
    fun _ _ dx => by simp⟩

@[data_synth]
theorem comp_rule (g : X → Y) (f : Y → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDeriv K f f') :
    HasRevFDerivUpdate K
      (fun x => f (g x))
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' y
        (z, fun dz dx =>
          let dy := df' dz
          let dx := dg' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_, fun x => (df (g x)).comp (dg x), fun x => (hfd (g x)).comp x (hgd x),
    fun x => (dg' x).comp (hfa (g x)).clm, fun x => HasAdjoint.comp (hfa (g x)) (hga x),
    fun x dz dx => ?_⟩
  · simp only [hgv, hfv]
  · simp only [hgv, hgu, ContinuousLinearMap.comp_apply, HasAdjoint.clm_apply]

@[data_synth]
theorem let_rule (g : X → Y) (f : Y → X → Z) {g' f'}
    (hg : HasRevFDerivUpdate K g g') (hf : HasRevFDerivUpdate K (fun yx : Y×X => f yx.1 yx.2) f') :
    HasRevFDerivUpdate K
      (fun x =>
        let y := g x
        f y x)
      (fun x =>
        let' (y,dg') := g' x
        let' (z,df') := f' (y,x)
        (z, fun dz dx =>
          let' (dy,dx) := df' dz (0,dx)
          let dx := dg' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => ?_,
    fun x => (df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X)), fun x => ?_,
    fun x => (ContinuousLinearMap.snd K Y X).comp (df' (g x, x))
      + (dg' x).comp ((ContinuousLinearMap.fst K Y X).comp (df' (g x, x))),
    fun x => ?_, fun x dz dx => ?_⟩
  · simp only [hgv, hfv]
  · exact (hfd (g x, x)).comp (f := fun x => (g x, x)) x ((hgd x).prodMk (hasFDerivAt_id x))
  · have e : (fun dx => ((df (g x, x)).comp ((dg x).prod (ContinuousLinearMap.id K X))) dx) =
        fun dx => df (g x, x) (dg x dx, dx) := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (hfa (g x, x)) (HasAdjoint.prodMk (hga x) hasAdjoint_id)) ?_
    funext dz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', add_comm]
  · simp only [hgv, hgu, hfu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Prod.snd_add, Prod.fst_add,
      zero_add, add_assoc]

/-- A `let` whose value depends on the variable, under a binder: the variable's cotangent is summed
before it is pulled back through the value, once (the body over the packed domain `X × Y`). -/
@[data_synth]
theorem letIn_rule (v : X → Y) {v'} (hv : HasRevFDerivUpdate K v v')
    (f : X → Y → Z) {f'} (hf : HasRevFDerivUpdate K (fun xy : X×Y => f xy.1 xy.2) f') :
    HasRevFDerivUpdate K
      (fun x => letIn (v x) (f x))
      (fun x =>
        let' (y,dv') := v' x
        let' (z,df') := f' (x,y)
        (z, fun dz dx =>
          let' (dx,dy) := df' dz (dx,0)
          let dx := dv' dy dx
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hv
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => ?_,
    fun x => (df (x, v x)).comp ((ContinuousLinearMap.id K X).prod (dg x)), fun x => ?_,
    fun x => (ContinuousLinearMap.fst K X Y).comp (df' (x, v x))
      + (dg' x).comp ((ContinuousLinearMap.snd K X Y).comp (df' (x, v x))),
    fun x => ?_, fun x dz dx => ?_⟩
  · simp only [hgv, hfv, letIn]
  · exact (hfd (x, v x)).comp (f := fun x => (x, v x)) x ((hasFDerivAt_id x).prodMk (hgd x))
  · have e : (fun dx => ((df (x, v x)).comp ((ContinuousLinearMap.id K X).prod (dg x))) dx) =
        fun dx => df (x, v x) (dx, dg x dx) := rfl
    refine HasAdjoint.congr_adj _ _ _
      (e ▸ HasAdjoint.comp (hfa (x, v x)) (HasAdjoint.prodMk hasAdjoint_id (hga x))) ?_
    funext dz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  · simp only [hgv, hgu, hfu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Prod.snd_add, Prod.fst_add,
      zero_add, add_assoc]

/-- A `let` whose value does not depend on the variable, under a binder: the variable is a constant
of the body, for which the rules see no variable to differentiate, and it stays out of the
pullback's cotangents (the body under the binder `y`, as a sum's or a fold's parameter). -/
@[data_synth 1100]
theorem letIn_const_rule {α : Sort*} (v : α) (f : X → α → Z) {f' : α → X → Z×(Z→X→X)}
    (hf : ∀ y, HasRevFDerivUpdate K (fun x => f x y) (f' y)) :
    HasRevFDerivUpdate K (fun x => letIn v (fun y => f x y))
      (fun x =>
        let' (z,df') := f' v x
        (z, fun dz dx => df' dz dx)) :=
  hf v

set_option linter.unusedVariables false in
/-- The eta-expanded `fun x i => f x i` is the shape the compiler recognizes. -/
@[data_synth]
theorem pi_rule {n : ℕ} (f : X → Fin n → Y) {f' : Fin n → X → Y×(Y→X→X)}
    (hf : ∀ i, HasRevFDerivUpdate K (f · i) (f' i)) :
    HasRevFDerivUpdate K (fun x i => f x i)
      (fun x =>
        (fun i => f x i, fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy i
            let dx := df' dyi dx
            dx) dx)) := by
  choose df hdf df' hda hdu using fun i => (hf i).deriv
  have h : ∀ x, HasAdjoint K (ContinuousLinearMap.pi fun i => df i x)
      (fun dy => ∑ i, df' i x (dy i)) := by
    intro x
    constructor
    intro dx dy
    rw [AdjointSpace.sum_inner, inner_pi_def]
    exact Finset.sum_congr rfl fun i _ => (hda i x).adjoint_inner_left dx (dy i)
  refine ⟨fun x => rfl, fun x => ContinuousLinearMap.pi fun i => df i x, fun x => ?_,
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · refine hasFDerivAt_pi'.2 fun i => ?_
    rw [ContinuousLinearMap.proj_pi]
    exact hdf i x
  · simp only [HasAdjoint.clm_apply, hdu, Fin.foldl_add_eq_add_sum']

set_option linter.unusedVariables false in
@[data_synth]
theorem proj_rule
    {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace K X₁] [Inner K X₁] [AdjointSpace K X₁]
    {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace K X₂] [Inner K X₂] [AdjointSpace K X₂]
    (f : X → Y) (g : X₁ → Y) (p₁ : X → X₁) (p₂ : X → X₂) (q : X₁ → X₂ → X) {g'}
    (hg : HasRevFDerivUpdate K g g') (hf : f = fun x => g (p₁ x) := by rfl)
    (hp₁ : IsContinuousLinearMap K p₁ := by fun_prop) (hdec : Decomposition K p₁ p₂ q) :
    HasRevFDerivUpdate K f
      (fun x =>
        let x₁ := p₁ x
        let' (y,dg') := g' x₁
        (y, fun dy dx =>
          let dx₁ := p₁ dx
          let dx₂ := p₂ dx
          let dx₁ := dg' dy dx₁
          let dx := q dx₁ dx₂
          dx)) := by
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  let P : X →L[K] X₁ := ⟨IsLinearMap.mk' p₁ hp₁.linear, hp₁.cont⟩
  subst hf
  have ha : ∀ x, HasAdjoint K ((dg (p₁ x)).comp P) (fun dy => q (dg' (p₁ x) dy) 0) :=
    fun x => ⟨fun dx dy => (HasAdjoint.comp (hga (p₁ x)) hdec.adj₁).adjoint_inner_left dx dy⟩
  refine ⟨fun x => hgv (p₁ x), fun x => (dg (p₁ x)).comp P,
    fun x => (hgd (p₁ x)).comp x P.hasFDerivAt, fun x => (ha x).clm, ha, fun x dy dx => ?_⟩
  show q ((g' (p₁ x)).2 dy (p₁ dx)) (p₂ dx) = dx + q (dg' (p₁ x) dy) 0
  rw [hgu, ← add_zero (p₂ dx), hdec.q_add, hdec.mk_proj]

end HasRevFDerivUpdate

end NumLeanAD

open NumLeanAD ComplexConjugate
open NumLean (AdjointSpace HasAdjoint hasAdjoint_id hasAdjoint_zero)

/-- `⟪x, y⟫[K]`: the inner product of `x` and `y` over the scalar `K`, `@inner K _ _ x y`. -/
macro "⟪" x:term ", " y:term "⟫[" K:term "]" : term => `(@Inner.inner $K _ _ $x $y)
open ComplexConjugate

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]

@[data_synth]
theorem Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule (f : X → Y) (g : X → Z) {f' g'}
  (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
  HasRevFDeriv K
    (fun x => (f x, g x))
    (fun x =>
      let' (y, df') := f' x
      let' (z, dg') := g' x
      ((y,z), fun dyz =>
        let' (dy,dz) := dyz
        let dx := df' dy
        let dx := dg' dz dx
        dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => (df x).prod (dg x), fun x => (hfd x).prodMk (hgd x), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.prodMk (hfa x) (hga x)) ?_
    funext dyz
    simp only [hgu]

@[data_synth]
theorem Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule (f : X → Y) (g : X → Z) {f' g'}
  (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
  HasRevFDerivUpdate K
    (fun x => (f x, g x))
    (fun x =>
      let' (y, df') := f' x
      let' (z, dg') := g' x
      ((y,z), fun dyz dx =>
        let' (dy,dz) := dyz
        let dx := df' dy dx
        let dx := dg' dz dx
        dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => (df x).prod (dg x), fun x => (hfd x).prodMk (hgd x),
    fun x => (df' x).comp (ContinuousLinearMap.fst K Y Z) + (dg' x).comp (ContinuousLinearMap.snd K Y Z),
    fun x => ?_, fun x dyz dx => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.prodMk (hfa x) (hga x)) ?_
    funext dyz
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  · simp only [hfu, hgu, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_assoc]

@[data_synth]
theorem Prod.fst.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun xy : X×Y => xy.1) (fun xy => (xy.1, fun dx => (dx,0))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.fst K X Y, fun _ => hasFDerivAt_fst,
    fun _ => HasAdjoint.fst hasAdjoint_id⟩

@[data_synth]
theorem Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun xy : X×Y => xy.1)
      (fun xy => (xy.1, fun dx dxy => let' (dx',dy') := dxy; (dx'+dx,dy'))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.fst K X Y, fun _ => hasFDerivAt_fst,
    fun _ => ContinuousLinearMap.inl K X Y, fun _ => HasAdjoint.fst hasAdjoint_id,
    fun _ dx dxy => Prod.ext rfl (add_zero dxy.2).symm⟩

@[data_synth]
theorem Prod.snd.arg_self.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun xy : X×Y => xy.2) (fun xy => (xy.2, fun dy => (0,dy))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.snd K X Y, fun _ => hasFDerivAt_snd,
    fun _ => HasAdjoint.snd hasAdjoint_id⟩

@[data_synth]
theorem Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K
      (fun xy : X×Y => xy.2)
      (fun xy => (xy.2, fun dy dxy => let' (dx',dy') := dxy; (dx',dy'+dy))) :=
  ⟨fun _ => rfl, fun _ => ContinuousLinearMap.snd K X Y, fun _ => hasFDerivAt_snd,
    fun _ => ContinuousLinearMap.inr K X Y, fun _ => HasAdjoint.snd hasAdjoint_id,
    fun _ dy dxy => Prod.ext (add_zero dxy.1).symm rfl⟩
