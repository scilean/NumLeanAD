/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.PlatformLemmas
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
public import NumLeanAD.AD.HasVecFwdFDeriv
public import NumLeanAD.Analysis.IsContinuousLinearMap
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `Platform.select`

`fun x => Platform.select R (f x) (g x)`: code that runs a different algorithm per platform of the
scalar `R` (NumLean's `Scalar/Platform.lean`, `docs/design/platform.md` there). Every rule takes **both
branches**: the derivative is the selection of the two derivatives, under a premise on each branch.
At `Float32`/`Float64` the selection is its `cpu` branch by `rfl` (`select_float64`), so the
derivative program reduces to the `cpu` branch's; at `ℝ` the platform is `Platform.undetermined`,
which no proof can name, so a theorem at `ℝ` about such a derivative is proved for both branches.
There is no rule that drops a branch: that needs a proof of the platform (`select_of_cpu`), which the
user supplies, not the engine.

The output has the shape of the `ite` rules (`Ite.lean`): both primals bound, the selection over
the values and over the pullbacks (the reverse engine wants a pair, not a selection of pairs). At a
known scalar the compiler drops the other branch's bindings (they are pure and dead after
`Platform.select`, `@[macro_inline]`, reduced).

Also here: the selections of the derivative operators themselves (`fderiv_select`,
`fwdFDeriv_select`, `revFDeriv_select`, `revFDerivUpdate_select`), which need no differentiability
(the function is one of the two branches on each platform), and the `fun_prop` rule of
`IsContinuousLinearMap`. `Continuous`/`Differentiable` of a selection are NumLean's
(`Platform.Lemmas.continuous_select`, `differentiable_select`, …).
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (Platform HasPlatform platform)

section Rules

variable
  {R : Type} [HasPlatform R]
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] in
/-- The forward derivative of a selection: the selection of the branches' forward derivatives. -/
@[data_synth]
theorem Platform.select.arg_cpugpu.HasFwdFDeriv_rule (f g : X → Y) {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K (fun x => Platform.select R (f x) (g x))
      (fun x dx => Platform.select R (f' x dx) (g' x dx)) := by
  cases h : platform R <;> simp only [Platform.select, h] <;> assumption

/-- The reverse derivative of a selection: both primals, the selection of the values and of the
pullbacks. -/
@[data_synth]
theorem Platform.select.arg_cpugpu.HasRevFDeriv_rule (f g : X → Y) {f' g'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => Platform.select R (f x) (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (Platform.select R y z, fun dy => Platform.select R (df dy) (dg dy))) := by
  cases h : platform R <;> simp only [Platform.select, h] <;> assumption

/-- The accumulating reverse derivative of a selection. -/
@[data_synth]
theorem Platform.select.arg_cpugpu.HasRevFDerivUpdate_rule (f g : X → Y) {f' g'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => Platform.select R (f x) (g x))
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (Platform.select R y z, fun dy dx => Platform.select R (df dy dx) (dg dy dx))) := by
  cases h : platform R <;> simp only [Platform.select, h] <;> assumption

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] in
/-- `fderiv` of a selection is the selection of the `fderiv`s; no differentiability needed. -/
theorem fderiv_select (f g : X → Y) :
    fderiv K (fun x => Platform.select R (f x) (g x)) = Platform.select R (fderiv K f) (fderiv K g) := by
  cases h : platform R <;> simp only [Platform.select, h]

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] in
/-- `fwdFDeriv` of a selection is the selection of the `fwdFDeriv`s. -/
theorem fwdFDeriv_select (f g : X → Y) :
    fwdFDeriv K (fun x => Platform.select R (f x) (g x)) =
      Platform.select R (fwdFDeriv K f) (fwdFDeriv K g) := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- `revFDeriv` of a selection is the selection of the `revFDeriv`s. -/
theorem revFDeriv_select (f g : X → Y) :
    revFDeriv K (fun x => Platform.select R (f x) (g x)) =
      Platform.select R (revFDeriv K f) (revFDeriv K g) := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- `revFDerivUpdate` of a selection is the selection of the `revFDerivUpdate`s. -/
theorem revFDerivUpdate_select (f g : X → Y) :
    revFDerivUpdate K (fun x => Platform.select R (f x) (g x)) =
      Platform.select R (revFDerivUpdate K f) (revFDerivUpdate K g) := by
  cases h : platform R <;> simp only [Platform.select, h]

end Rules

section Vec

variable
  {R : Type} [HasPlatform R]
  {K : Type*} [RCLike K] {I : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {XI : Type*} [BatchOps XI] [SMul K XI] [VecTangent K I X XI]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {YI : Type*} [BatchOps YI] [SMul K YI] [VecTangent K I Y YI]

/-- The vectorized forward derivative of a selection. -/
@[data_synth]
theorem Platform.select.arg_cpugpu.HasVecFwdFDeriv_rule (f g : X → Y)
    {f' g' : X → XI → Y × YI} (hf : HasVecFwdFDeriv K I f f') (hg : HasVecFwdFDeriv K I g g') :
    HasVecFwdFDeriv K I (fun x => Platform.select R (f x) (g x))
      (fun x dX => Platform.select R (f' x dX) (g' x dX)) := by
  cases h : platform R <;> simp only [Platform.select, h] <;> assumption

end Vec

section FunProp

variable
  {R : Type} [HasPlatform R]
  {K : Type _} [Semiring K]
  {X : Type _} [TopologicalSpace X] [AddCommMonoid X] [Module K X]
  {Y : Type _} [TopologicalSpace Y] [AddCommMonoid Y] [Module K Y]

/-- A selection of two continuous linear maps is one. -/
@[fun_prop]
theorem IsContinuousLinearMap.select_rule (f g : X → Y) (hf : IsContinuousLinearMap K f)
    (hg : IsContinuousLinearMap K g) :
    IsContinuousLinearMap K (fun x => Platform.select R (f x) (g x)) := by
  cases h : platform R <;> simp only [Platform.select, h] <;> assumption

end FunProp

end NumLeanAD
