/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.Monad.Rev
public import NumLeanAD.AD.Tape.Basic
meta import NumLeanAD.Meta.Tactic.DataSynth.Elab
import NumLeanAD.Meta.Tactic.DataSynth.Elab

/-!
# Reverse mode of monadic functions with an explicit tape

`HasRevFDerivTapeM K f τ fP fB`: the forward pass `fP : X → m' (Y × τ)` returns the value and a
tape, the backward pass `fB : τ → Y → m' X` reads it; by definition the closure relation
`HasRevFDerivM` (`AD/Monad/Rev.lean`) of the recombined pair, as `HasRevFDerivTape` is for pure
functions (`AD/Tape/Basic.lean`). Over any monad with a reverse mode: the tape rules of `pure`,
precomposition and `bind` (the tape of a `bind` is the pair of its two tapes, the backward pass runs
the continuation's first) follow from the closure laws and the monad laws of `m'`.

For `StateT` the forward pass's state is the state and the backward pass's state its cotangent, as
in closure form; `get` and `set` have tapes `Unit` and the tape of the new value.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

variable {K : Type} [RCLike K] {m m' : Type → Type} [Monad m] [Monad m']
  [RevFDerivMonad K m m'] [LawfulMonad m']
  {X : Type} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]

variable (K) in
/-- Reverse mode with a tape: the closure relation of `fun x => (y, fB t)` for `(y, t) ← fP x`. -/
def HasRevFDerivTapeM (f : X → m Y) (τ : Type) (fP : X → m' (Y × τ)) (fB : τ → Y → m' X) : Prop :=
  HasRevFDerivM K f (fun x => fP x >>= fun yt => pure (yt.1, fB yt.2))

namespace HasRevFDerivTapeM

/-- `pure (f x)`: the tape of `f`. -/
theorem pure_rule {f : X → Y} {τ : Type} {fP : X → Y × τ} {fB : τ → Y → X}
    (hf : HasRevFDerivTape K f τ fP fB) :
    HasRevFDerivTapeM (m := m) K (fun x => pure (f x)) τ (fun x => pure (fP x))
      (fun t dy => pure (fB t dy)) := by
  have h := RevFDerivMonad.pure_rule (m := m) hf
  unfold HasRevFDerivTapeM
  convert h using 2
  simp

/-- `f (g x)`: the two tapes. -/
theorem comp_rule {f : Y → m Z} {g : X → Y} {τf τg : Type} {fP : Y → m' (Z × τf)}
    {fB : τf → Z → m' Y} {gP : X → Y × τg} {gB : τg → Y → X}
    (hf : HasRevFDerivTapeM K f τf fP fB) (hg : HasRevFDerivTape K g τg gP gB) :
    HasRevFDerivTapeM K (fun x => f (g x)) (τf × τg)
      (fun x => fP (gP x).1 >>= fun zt => pure (zt.1, (zt.2, (gP x).2)))
      (fun t dz => fB t.1 dz >>= fun dy => pure (gB t.2 dy)) := by
  have h := RevFDerivMonad.comp_rule (m := m) hf hg
  unfold HasRevFDerivTapeM
  convert h using 2
  simp

/-- `g x >>= fun y => f (x, y)`: the two tapes; the backward pass runs the continuation's first and
adds the variable's two cotangents. -/
theorem bind_rule {g : X → m Y} {f : X × Y → m Z} {τg τf : Type} {gP : X → m' (Y × τg)}
    {gB : τg → Y → m' X} {fP : X × Y → m' (Z × τf)} {fB : τf → Z → m' (X × Y)}
    (hg : HasRevFDerivTapeM K g τg gP gB) (hf : HasRevFDerivTapeM K f τf fP fB) :
    HasRevFDerivTapeM K (fun x => g x >>= fun y => f (x, y)) (τg × τf)
      (fun x => gP x >>= fun yt => fP (x, yt.1) >>= fun zt => pure (zt.1, (yt.2, zt.2)))
      (fun t dz => fB t.2 dz >>= fun dxy => gB t.1 dxy.2 >>= fun dx => pure (dxy.1 + dx)) := by
  have h := RevFDerivMonad.bind_rule (m := m) hg hf
  unfold HasRevFDerivTapeM
  convert h using 2
  simp

end HasRevFDerivTapeM

/-! ### `StateT` -/

section StateT

variable {S : Type} [NormedAddCommGroup S] [NormedSpace K S] [Inner K S] [AdjointSpace K S]

/-- `get`: no tape; the backward pass adds the value's cotangent to the state's. -/
theorem StateT.get_tape_rule :
    HasRevFDerivTapeM K (fun _ : X => (get : StateT S m S)) Unit
      (fun _ => (get : StateT S m' S) >>= fun s => pure (s, ()))
      (fun _ ds => (modify fun dS => ds + dS : StateT S m' PUnit) >>= fun _ => pure 0) := by
  have h := StateT.get_rev_rule (K := K) (m := m) (m' := m') (S := S) (X := X)
  unfold HasRevFDerivTapeM
  convert h using 2
  simp

/-- `set (f x)`: the tape of `f`; the backward pass reads the state's cotangent, the cotangent of
`f x`, and resets it to `0`. -/
theorem StateT.set_tape_rule {f : X → S} {τ : Type} {fP : X → S × τ} {fB : τ → S → X}
    (hf : HasRevFDerivTape K f τ fP fB) :
    HasRevFDerivTapeM K (fun x => (set (f x) : StateT S m PUnit)) τ
      (fun x => (set (fP x).1 : StateT S m' PUnit) >>= fun _ => pure (PUnit.unit, (fP x).2))
      (fun t _ => (get : StateT S m' S) >>= fun dS =>
        (set (0 : S) : StateT S m' PUnit) >>= fun _ => pure (fB t dS)) := by
  have h := StateT.set_rev_rule (K := K) (m := m) (m' := m') (S := S) hf
  unfold HasRevFDerivTapeM
  convert h using 2
  simp

end StateT

end NumLeanAD
