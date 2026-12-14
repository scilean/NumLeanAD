/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.RealFun
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Division by a constant

`fun x => f x / c` with `c` independent of `x` is `f` scaled by `1 / c`, with no side condition:
in a field `y / c = y * c⁻¹` for every `c` (`c = 0` gives the zero map, whose derivative is zero).
The engine's `HDiv.hDiv.arg_a0a1.*` rules (`NumLeanAD/AD/HasRevFDeriv.lean`) have the divisor as a
second function slot and the side condition `∀ x, g x ≠ 0`, which a constant `((n : ℕ) : R)` cannot
discharge (`n` may be `0`); these `fn` rules take `c` as a plain argument (one function slot, so the
engine tries them first at the same priority) and are proved through `has*_comp_scalar`
(`Rules/RealFun.lean`) with `HasDerivAt.div_const`. The pullback is `df (dy * (1 / c))`, the form
of `comp_scalar`.
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (ROps ToReal LawfulROps)

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R] {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem HDiv.hDiv.arg_a0.HasFwdFDeriv_const_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (c : R) (f : X → R) {f'} (hf : HasFwdFDeriv R f f'),
    HasFwdFDeriv R (fun x => f x / c)
      (fun x dx => let' (y, dy) := f' x dx; (y / c, dy * (1 / c))) := by
  letI := rclikeOfOps R
  intro _ c f f' hf
  exact hasFwdFDeriv_comp_scalar (fun y => y / c) (fun _ => 1 / c) f hf
    (fun x => (hasDerivAt_id (f x)).div_const c)

set_option linter.unusedVariables false in
@[data_synth]
theorem HDiv.hDiv.arg_a0.HasRevFDeriv_const_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (c : R) (f : X → R) {f'}
      (hf : HasRevFDeriv R f f'),
    HasRevFDeriv R (fun x => f x / c)
      (fun x => let' (y, df) := f' x; (y / c, fun dy => df (dy * (1 / c)))) := by
  letI := rclikeOfOps R
  intro _ _ _ c f f' hf
  exact hasRevFDeriv_comp_scalar (fun y => y / c) (fun _ => 1 / c) f hf
    (fun x => (hasDerivAt_id (f x)).div_const c)

set_option linter.unusedVariables false in
@[data_synth]
theorem HDiv.hDiv.arg_a0.HasRevFDerivUpdate_const_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (c : R) (f : X → R) {f'}
      (hf : HasRevFDerivUpdate R f f'),
    HasRevFDerivUpdate R (fun x => f x / c)
      (fun x => let' (y, df) := f' x; (y / c, fun dy dx => df (dy * (1 / c)) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ c f f' hf
  exact hasRevFDerivUpdate_comp_scalar (fun y => y / c) (fun _ => 1 / c) f hf
    (fun x => (hasDerivAt_id (f x)).div_const c)

end NumLeanAD
