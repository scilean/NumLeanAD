/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.UniformSpace.Pi

@[expose] public section

namespace NumLeanAD

variable (R : Type _) [Semiring R]
    {X : Type _} [TopologicalSpace X] [AddCommMonoid X] [Module R X]
    {Y : Type _} [TopologicalSpace Y] [AddCommMonoid Y] [Module R Y]

@[fun_prop]
structure IsContinuousLinearMap (f : X → Y) : Prop where
  linear : IsLinearMap R f
  cont : Continuous f

namespace IsContinuousLinearMap

variable
  {R : Type _} [Semiring R]
  {X : Type _} [TopologicalSpace X] [AddCommMonoid X] [Module R X]
  {Y : Type _} [TopologicalSpace Y] [AddCommMonoid Y] [Module R Y]
  {Z : Type _} [TopologicalSpace Z] [AddCommMonoid Z] [Module R Z]

@[fun_prop]
theorem id_rule : IsContinuousLinearMap R fun x : X => x :=
  ⟨IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl), continuous_id⟩

@[fun_prop]
theorem comp_rule
    (g : X → Y) (hg : IsContinuousLinearMap R g)
    (f : Y → Z) (hf : IsContinuousLinearMap R f) :
    IsContinuousLinearMap R fun x => f (g x) :=
  ⟨IsLinearMap.mk
    (fun x y => by rw [hg.linear.map_add, hf.linear.map_add])
    (fun c x => by rw [hg.linear.map_smul, hf.linear.map_smul]),
   hf.cont.comp hg.cont⟩

@[fun_prop]
theorem fst_rule
    (f : X → Y×Z) (hf : IsContinuousLinearMap R f) :
    IsContinuousLinearMap R fun (x : X) => (f x).fst :=
  ⟨IsLinearMap.mk
    (fun x y => by rw [hf.linear.map_add]; rfl)
    (fun c x => by rw [hf.linear.map_smul]; rfl),
   continuous_fst.comp hf.cont⟩

@[fun_prop]
theorem snd_rule
    (f : X → Y×Z) (hf : IsContinuousLinearMap R f) :
    IsContinuousLinearMap R fun (x : X) => (f x).snd :=
  ⟨IsLinearMap.mk
    (fun x y => by rw [hf.linear.map_add]; rfl)
    (fun c x => by rw [hf.linear.map_smul]; rfl),
   continuous_snd.comp hf.cont⟩

@[fun_prop]
theorem prod_mk_rule
    (g : X → Y) (hg : IsContinuousLinearMap R g)
    (f : X → Z) (hf : IsContinuousLinearMap R f) :
    IsContinuousLinearMap R fun x => (g x, f x) :=
  ⟨IsLinearMap.mk
    (fun x y => by rw [hg.linear.map_add, hf.linear.map_add]; rfl)
    (fun c x => by rw [hg.linear.map_smul, hf.linear.map_smul]; rfl),
   hg.cont.prodMk hf.cont⟩

end IsContinuousLinearMap

end NumLeanAD
