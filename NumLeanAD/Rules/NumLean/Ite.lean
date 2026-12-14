/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `ite` with a condition independent of the variable

`fun x => if c then f x else g x` for a proposition `c` that does not depend on `x` (the index
conditions `if i.val = 0 then … else …` of the GradBench primals `ode`, `det`, `lstm`, `ht`): the
derivative is the derivative of the branch taken, `fun x => if c then f' x else g' x`, for the three
relations. The output is in the engine's pair shape: both branches' primals are computed
(`let' (y, df) := f' x`, `let' (z, dg) := g' x`) and the `ite` selects among them, in the primal and
in the pullback; an `ite` of pairs is refused by the reverse engine ("the output is not a pair").
The `dite` rules take the branches under the proof binder `h` (`f : c → X → Y`, premise
`∀ h, HasRevFDeriv K (f h) (f' h)`): a binders-first slot of the rule compiler (`Rule.slotFirst`),
which the engine visits in a scope with `h` as a parameter, so the output keeps the `dite` and the
branch proof reaches the branch's pullback (`IteRuleTest`). The rules have no NumLean content (they
are stated over the engine's `[RCLike K]` spaces); they live here because the generic rule files
are the engine's.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] in
@[data_synth]
theorem ite.arg_te.HasFwdFDeriv_rule (c : Prop) [Decidable c] (f g : X → Y) {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K (fun x => if c then f x else g x)
      (fun x dx => if c then f' x dx else g' x dx) := by
  split <;> assumption

@[data_synth]
theorem ite.arg_te.HasRevFDeriv_rule (c : Prop) [Decidable c] (f g : X → Y) {f' g'}
    (hf : HasRevFDeriv K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => if c then f x else g x)
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (if c then y else z, fun dy => if c then df dy else dg dy)) := by
  split <;> assumption

@[data_synth]
theorem ite.arg_te.HasRevFDerivUpdate_rule (c : Prop) [Decidable c] (f g : X → Y) {f' g'}
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => if c then f x else g x)
      (fun x =>
        let' (y, df) := f' x
        let' (z, dg) := g' x
        (if c then y else z, fun dy dx => if c then df dy dx else dg dy dx)) := by
  split <;> assumption

/-! ### `dite`: `fun x => if h : c then f h x else g h x`

The branches take the proof `h`, so neither can be evaluated outside its branch: the output is
the pair of two `dite`s, with the projections of `f' h x` and `g' h x` under the binder. -/

omit [Inner K X] [AdjointSpace K X] [Inner K Y] [AdjointSpace K Y] in
@[data_synth]
theorem dite.arg_te.HasFwdFDeriv_rule (c : Prop) [Decidable c] (f : c → X → Y) (g : ¬c → X → Y)
    {f' : c → X → X → Y × Y} {g' : ¬c → X → X → Y × Y}
    (hf : ∀ h, HasFwdFDeriv K (f h) (f' h)) (hg : ∀ h, HasFwdFDeriv K (g h) (g' h)) :
    HasFwdFDeriv K (fun x => if h : c then f h x else g h x)
      (fun x dx => if h : c then f' h x dx else g' h x dx) := by
  split
  · exact hf _
  · exact hg _

@[data_synth]
theorem dite.arg_te.HasRevFDeriv_rule (c : Prop) [Decidable c] (f : c → X → Y) (g : ¬c → X → Y)
    {f' : c → X → Y × (Y → X)} {g' : ¬c → X → Y × (Y → X)}
    (hf : ∀ h, HasRevFDeriv K (f h) (f' h)) (hg : ∀ h, HasRevFDeriv K (g h) (g' h)) :
    HasRevFDeriv K (fun x => if h : c then f h x else g h x)
      (fun x =>
        (if h : c then (f' h x).1 else (g' h x).1,
          fun dy => if h : c then (f' h x).2 dy else (g' h x).2 dy)) := by
  split
  · exact hf _
  · exact hg _

@[data_synth]
theorem dite.arg_te.HasRevFDerivUpdate_rule (c : Prop) [Decidable c] (f : c → X → Y)
    (g : ¬c → X → Y) {f' : c → X → Y × (Y → X → X)} {g' : ¬c → X → Y × (Y → X → X)}
    (hf : ∀ h, HasRevFDerivUpdate K (f h) (f' h)) (hg : ∀ h, HasRevFDerivUpdate K (g h) (g' h)) :
    HasRevFDerivUpdate K (fun x => if h : c then f h x else g h x)
      (fun x =>
        (if h : c then (f' h x).1 else (g' h x).1,
          fun dy dx => if h : c then (f' h x).2 dy dx else (g' h x).2 dy dx)) := by
  split
  · exact hf _
  · exact hg _

end NumLeanAD
