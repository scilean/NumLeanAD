/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv

/-!
# Reverse mode with an explicit tape

`HasRevFDeriv K f f'` returns the pullback as a closure, `f' x = (f x, fun dy => …)`; every value
the pullback reads is captured by that closure, and a fold allocates one closure per iteration.
`HasRevFDerivTape K f τ fP fB` splits the closure into data and code: the forward pass
`fP : X → Y × τ` returns the value and a *tape* `t : τ`, the values the backward pass reads, and
the backward pass `fB : τ → Y → X` is one function shared by every call site, applied to the tape.
The tape type `τ` is an output of the relation (`out τ fP fB in f`): each rule states the tape of
its construct, and a composite's tape is the product of its parts' tapes. The tape does not take
the input `x`: the pullback of a composed function (`comp`, `let`, a fold's step) needs the inputs
of its *inner* functions, which only the tape can carry; a rule whose backward pass reads an
operand stores that operand (`*`, `•`, `dot`), one whose backward pass reads nothing has the tape
`Unit` (`getElem`, `+`, projections), and a product of `Unit`s costs nothing.

The relation is the closure relation on the recombined pair, so every rule is the closure rule
read through `let' (y, t) := fP x; (y, fB t)`, and `toHasRevFDeriv` is the identity. The
accumulating form `HasRevFDerivTapeUpdate` (`fB : τ → Y → X → X`, adding into the cotangent of
`x`) stands over `HasRevFDerivUpdate` the same way; the two conversions mirror the closure ones.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]

variable (K) in
/-- `fP x = (f x, t)` and `fB t` is the adjoint of the derivative of `f` at `x`: the closure
relation `HasRevFDeriv` on `fun x => let' (y, t) := fP x; (y, fB t)`. The tape type `τ` does not
depend on `x`. -/
def HasRevFDerivTape (f : X → Y) (τ : Type*) (fP : X → Y × τ) (fB : τ → Y → X) : Prop :=
  HasRevFDeriv K f (fun x => let' (y, t) := fP x; (y, fB t))

variable (K) in
/-- The accumulating form: `fB t dy dx = dx + (adjoint) dy`, over `HasRevFDerivUpdate`. -/
def HasRevFDerivTapeUpdate (f : X → Y) (τ : Type*) (fP : X → Y × τ) (fB : τ → Y → X → X) :
    Prop :=
  HasRevFDerivUpdate K f (fun x => let' (y, t) := fP x; (y, fB t))

/-- `f'` is the closure form of the forward pass `fP` and the backward pass `fB`: the pullback of
`f' x` is `fB` applied to the tape of `fP x` and to `c x`, the part of the input that the caller has
at hand anyway (a fold's `x`, for a step at `(x, a)`), which so needs no slot on the tape. What a
stack rule asks of its step: the step stays an ordinary closure premise, and the engine supplies
the split (`τ`, `fP`, `fB`, this proof) from the closure it has forced. -/
def TapeSplit {α κ β τ γ : Type*} (f' : α → β × γ) (c : α → κ) (fP : α → β × τ) (fB : κ → τ → γ) :
    Prop :=
  ∀ x, f' x = (let' (y, t) := fP x; (y, fB (c x) t))

/-- A closure derivative with a split is the derivative stated by the split. -/
theorem HasRevFDerivUpdate.ofSplit {f : X → Y} {f' : X → Y × (Y → X → X)} {κ τ : Type*} {c : X → κ}
    {fP : X → Y × τ} {fB : κ → τ → Y → X → X}
    (h : HasRevFDerivUpdate K f f') (hs : TapeSplit f' c fP fB) :
    HasRevFDerivUpdate K f (fun x => let' (y, t) := fP x; (y, fB (c x) t)) := by
  have : f' = fun x => let' (y, t) := fP x; (y, fB (c x) t) := funext hs
  subst this
  exact h

namespace HasRevFDerivTape

/-- The tape form as the closure form: the pullback is the backward pass applied to the tape. -/
theorem toHasRevFDeriv {f : X → Y} {τ : Type*} {fP : X → Y × τ} {fB : τ → Y → X}
    (h : HasRevFDerivTape K f τ fP fB) :
    HasRevFDeriv K f (fun x => let' (y, t) := fP x; (y, fB t)) := h

/-- The accumulating form of a tape derivative: `fB t dy` added to `dx`. -/
theorem toUpdate {f : X → Y} {τ : Type*} {fP : X → Y × τ} {fB : τ → Y → X}
    (h : HasRevFDerivTape K f τ fP fB) :
    HasRevFDerivTapeUpdate K f τ fP (fun t dy dx => dx + fB t dy) :=
  HasRevFDeriv.toHasRevFDerivUpdate h

end HasRevFDerivTape

namespace HasRevFDerivTapeUpdate

/-- The accumulating tape form as the closure form. -/
theorem toHasRevFDerivUpdate {f : X → Y} {τ : Type*} {fP : X → Y × τ} {fB : τ → Y → X → X}
    (h : HasRevFDerivTapeUpdate K f τ fP fB) :
    HasRevFDerivUpdate K f (fun x => let' (y, t) := fP x; (y, fB t)) := h

/-- The plain tape form of an accumulating one: the backward pass from the cotangent `0`. -/
theorem toTape {f : X → Y} {τ : Type*} {fP : X → Y × τ} {fB : τ → Y → X → X}
    (h : HasRevFDerivTapeUpdate K f τ fP fB) :
    HasRevFDerivTape K f τ fP (fun t dy => fB t dy 0) :=
  HasRevFDerivUpdate.toHasRevFDeriv h

end HasRevFDerivTapeUpdate

/-! ### The lambda rules

Each rule is the closure rule of `AD/HasRevFDeriv.lean` with the pullback's captured values made
a tape: `id`, `const` and the projections tape nothing (`Unit`); `comp` tapes `τ_g × τ_f`; `let`
tapes the value's tape beside the continuation's; the proof is the closure rule, the two witnesses
agreeing definitionally once the `let'`s are reduced. -/

namespace HasRevFDerivTape

/-- The identity tapes nothing. -/
theorem id_rule : HasRevFDerivTape K (fun x : X => x) Unit (fun x => (x, ())) (fun _ dy => dy) :=
  HasRevFDeriv.id_rule

/-- A constant tapes nothing; its pullback is `0` (plain) or leaves `dx` (accumulating). -/
theorem const_rule (y : Y) :
    HasRevFDerivTape K (fun _ : X => y) Unit (fun _ => (y, ())) (fun _ _ => 0) :=
  HasRevFDeriv.const_rule y

/-- Composition: the tape is the pair of the two tapes; the backward pass runs `f` then `g`. -/
theorem comp_rule (g : X → Y) (f : Y → Z) {τg τf : Type*} {gP gB fP fB}
    (hg : HasRevFDerivTape K g τg gP gB) (hf : HasRevFDerivTape K f τf fP fB) :
    HasRevFDerivTape K (fun x => f (g x)) (τg × τf)
      (fun x =>
        let' (y, tg) := gP x
        let' (z, tf) := fP y
        (z, (tg, tf)))
      (fun t dz =>
        let' (tg, tf) := t
        let dy := fB tf dz
        let dx := gB tg dy
        dx) :=
  HasRevFDeriv.comp_rule g f hg.toHasRevFDeriv hf.toHasRevFDeriv

/-- `let y := g x; f y x`: the value's tape beside the continuation's; the continuation's
pullback splits into the cotangents of `y` and of `x`. -/
theorem let_rule (g : X → Y) (f : Y → X → Z) {τg τf : Type*} {gP gB fP fB}
    (hg : HasRevFDerivTapeUpdate K g τg gP gB)
    (hf : HasRevFDerivTape K (fun yx : Y × X => f yx.1 yx.2) τf fP fB) :
    HasRevFDerivTape K (fun x => let y := g x; f y x) (τg × τf)
      (fun x =>
        let' (y, tg) := gP x
        let' (z, tf) := fP (y, x)
        (z, (tg, tf)))
      (fun t dz =>
        let' (tg, tf) := t
        let' (dy, dx) := fB tf dz
        let dx := gB tg dy dx
        dx) :=
  HasRevFDeriv.let_rule g f hg.toHasRevFDerivUpdate hf.toHasRevFDeriv

/-- A pair: the pair of the tapes; the two cotangents pulled back in turn. -/
theorem prodMk_rule (f : X → Y) (g : X → Z) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTape K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTape K (fun x => (f x, g x)) (τf × τg)
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        ((y, z), (tf, tg)))
      (fun t dyz =>
        let' (tf, tg) := t
        let' (dy, dz) := dyz
        let dx := fB tf dy
        let dx := gB tg dz dx
        dx) :=
  Prod.mk.arg_a0a1.HasRevFDeriv_comp_rule f g hf.toHasRevFDeriv hg.toHasRevFDerivUpdate

/-- The first projection tapes nothing. -/
theorem fst_rule :
    HasRevFDerivTape K (fun xy : X × Y => xy.1) Unit (fun xy => (xy.1, ()))
      (fun _ dx => (dx, 0)) :=
  Prod.fst.arg_self.HasRevFDeriv_simple_rule

/-- The second projection tapes nothing. -/
theorem snd_rule :
    HasRevFDerivTape K (fun xy : X × Y => xy.2) Unit (fun xy => (xy.2, ()))
      (fun _ dy => (0, dy)) :=
  Prod.snd.arg_self.HasRevFDeriv_simple_rule

/-- A sum: the pair of the tapes, the cotangent passed to both operands. -/
theorem add_rule (f g : X → Y) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTape K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTape K (fun x => f x + g x) (τf × τg)
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y + z, (tf, tg)))
      (fun t dy =>
        let' (tf, tg) := t
        let dx := fB tf dy
        let dx := gB tg dy dx
        dx) :=
  HAdd.hAdd.arg_a0a1.HasRevFDeriv_rule f g _ _ hf.toHasRevFDeriv hg.toHasRevFDerivUpdate

/-- A difference: the pair of the tapes, the cotangent negated for the second operand. -/
theorem sub_rule (f g : X → Y) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTape K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTape K (fun x => f x - g x) (τf × τg)
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y - z, (tf, tg)))
      (fun t dy =>
        let' (tf, tg) := t
        let dx := fB tf dy
        let dx := gB tg (-dy) dx
        dx) :=
  HSub.hSub.arg_a0a1.HasRevFDeriv_rule f g _ _ hf.toHasRevFDeriv hg.toHasRevFDerivUpdate

/-- A negation: the operand's tape, the cotangent negated. -/
theorem neg_rule (f : X → Y) {τf : Type*} {fP fB} (hf : HasRevFDerivTape K f τf fP fB) :
    HasRevFDerivTape K (fun x => -f x) τf
      (fun x => let' (y, tf) := fP x; (-y, tf))
      (fun tf dy => let dx := fB tf (-dy); dx) :=
  Neg.neg.arg_a0.HasRevFDeriv_rule f _ hf.toHasRevFDeriv

/-- Scalar multiplication: the backward pass reads both operands, so the tape holds them (`K × Y`)
beside the operands' tapes. -/
theorem smul_rule (f : X → K) (g : X → Y) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTape K g τg gP gB) :
    HasRevFDerivTape K (fun x => f x • g x) ((K × Y) × (τf × τg))
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y • z, ((y, z), (tf, tg))))
      (fun t dy =>
        let' (yz, tt) := t
        let' (y, z) := yz
        let' (tf, tg) := tt
        let ds := ⟪z, dy⟫[K]
        let dx := gB tg ((starRingEnd K) y • dy)
        let dx := fB tf ds dx
        dx) :=
  HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule f g _ _ hf.toHasRevFDerivUpdate hg.toHasRevFDeriv

/-- Scalar product: the backward pass reads both operands, so the tape holds them (`K × K`). A
`Unit` tape re-reading the input is not available, the input of an inner function being absent
from the backward pass; when one operand is a constant, the tape of the other is dead and an
emitter drops it (the Horner step `acc * t` tapes nothing). -/
theorem mul_rule (f g : X → K) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTape K g τg gP gB) :
    HasRevFDerivTape K (fun x => f x * g x) ((K × K) × (τf × τg))
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y * z, ((y, z), (tf, tg))))
      (fun t dy =>
        let' (yz, tt) := t
        let' (y, z) := yz
        let' (tf, tg) := tt
        let dy₁ := (starRingEnd K) y • dy
        let dy₂ := (starRingEnd K) z • dy
        let dx := gB tg dy₁
        let dx := fB tf dy₂ dx
        dx) :=
  HMul.hMul.arg_a0a1.HasRevFDeriv_rule f g _ _ hf.toHasRevFDerivUpdate hg.toHasRevFDeriv

end HasRevFDerivTape

/-! ### The accumulating rules -/

namespace HasRevFDerivTapeUpdate

/-- The identity tapes nothing. -/
theorem id_rule :
    HasRevFDerivTapeUpdate K (fun x : X => x) Unit (fun x => (x, ())) (fun _ dx dx' => dx' + dx) :=
  HasRevFDerivUpdate.id_rule

/-- A constant tapes nothing; its pullback is `0` (plain) or leaves `dx` (accumulating). -/
theorem const_rule (y : Y) :
    HasRevFDerivTapeUpdate K (fun _ : X => y) Unit (fun _ => (y, ())) (fun _ _ dx => dx) :=
  HasRevFDerivUpdate.const_rule

/-- Composition: the tape is the pair of the two tapes; the backward pass runs `f` then `g`. -/
theorem comp_rule (g : X → Y) (f : Y → Z) {τg τf : Type*} {gP gB fP fB}
    (hg : HasRevFDerivTapeUpdate K g τg gP gB) (hf : HasRevFDerivTape K f τf fP fB) :
    HasRevFDerivTapeUpdate K (fun x => f (g x)) (τg × τf)
      (fun x =>
        let' (y, tg) := gP x
        let' (z, tf) := fP y
        (z, (tg, tf)))
      (fun t dz dx =>
        let' (tg, tf) := t
        let dy := fB tf dz
        let dx := gB tg dy dx
        dx) :=
  HasRevFDerivUpdate.comp_rule g f hg.toHasRevFDerivUpdate hf.toHasRevFDeriv

/-- `let y := g x; f y x`: the value's tape beside the continuation's; the continuation's
pullback splits into the cotangents of `y` and of `x`. -/
theorem let_rule (g : X → Y) (f : Y → X → Z) {τg τf : Type*} {gP gB fP fB}
    (hg : HasRevFDerivTapeUpdate K g τg gP gB)
    (hf : HasRevFDerivTapeUpdate K (fun yx : Y × X => f yx.1 yx.2) τf fP fB) :
    HasRevFDerivTapeUpdate K (fun x => let y := g x; f y x) (τg × τf)
      (fun x =>
        let' (y, tg) := gP x
        let' (z, tf) := fP (y, x)
        (z, (tg, tf)))
      (fun t dz dx =>
        let' (tg, tf) := t
        let' (dy, dx) := fB tf dz (0, dx)
        let dx := gB tg dy dx
        dx) :=
  HasRevFDerivUpdate.let_rule g f hg.toHasRevFDerivUpdate hf.toHasRevFDerivUpdate

/-- A pair: the pair of the tapes; the two cotangents pulled back in turn. -/
theorem prodMk_rule (f : X → Y) (g : X → Z) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTapeUpdate K (fun x => (f x, g x)) (τf × τg)
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        ((y, z), (tf, tg)))
      (fun t dyz dx =>
        let' (tf, tg) := t
        let' (dy, dz) := dyz
        let dx := fB tf dy dx
        let dx := gB tg dz dx
        dx) :=
  Prod.mk.arg_a0a1.HasRevFDerivUpdate_comp_rule f g hf.toHasRevFDerivUpdate
    hg.toHasRevFDerivUpdate

/-- The first projection tapes nothing. -/
theorem fst_rule :
    HasRevFDerivTapeUpdate K (fun xy : X × Y => xy.1) Unit (fun xy => (xy.1, ()))
      (fun _ dx dxy => let' (dx', dy') := dxy; (dx' + dx, dy')) :=
  Prod.fst.arg_self.HasRevFDerivUpdate_simple_rule

/-- The second projection tapes nothing. -/
theorem snd_rule :
    HasRevFDerivTapeUpdate K (fun xy : X × Y => xy.2) Unit (fun xy => (xy.2, ()))
      (fun _ dy dxy => let' (dx', dy') := dxy; (dx', dy' + dy)) :=
  Prod.snd.arg_self.HasRevFDerivUpdate_simple_rule

/-- A sum: the pair of the tapes, the cotangent passed to both operands. -/
theorem add_rule (f g : X → Y) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTapeUpdate K (fun x => f x + g x) (τf × τg)
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y + z, (tf, tg)))
      (fun t dy dx =>
        let' (tf, tg) := t
        let dx := fB tf dy dx
        let dx := gB tg dy dx
        dx) :=
  HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule f g _ _ hf.toHasRevFDerivUpdate
    hg.toHasRevFDerivUpdate

/-- A difference: the pair of the tapes, the cotangent negated for the second operand. -/
theorem sub_rule (f g : X → Y) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTapeUpdate K (fun x => f x - g x) (τf × τg)
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y - z, (tf, tg)))
      (fun t dy dx =>
        let' (tf, tg) := t
        let dx := fB tf dy dx
        let dx := gB tg (-dy) dx
        dx) :=
  HSub.hSub.arg_a0a1.HasRevFDerivUpdate_rule f g _ _ hf.toHasRevFDerivUpdate
    hg.toHasRevFDerivUpdate

/-- A negation: the operand's tape, the cotangent negated. -/
theorem neg_rule (f : X → Y) {τf : Type*} {fP fB} (hf : HasRevFDerivTapeUpdate K f τf fP fB) :
    HasRevFDerivTapeUpdate K (fun x => -f x) τf
      (fun x => let' (y, tf) := fP x; (-y, tf))
      (fun tf dy dx => let dx := fB tf (-dy) dx; dx) :=
  Neg.neg.arg_a0.HasRevFDerivUpdate_rule f _ hf.toHasRevFDerivUpdate

theorem smul_rule (f : X → K) (g : X → Y) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTapeUpdate K (fun x => f x • g x) ((K × Y) × (τf × τg))
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y • z, ((y, z), (tf, tg))))
      (fun t dy dx =>
        let' (yz, tt) := t
        let' (y, z) := yz
        let' (tf, tg) := tt
        let ds := ⟪z, dy⟫[K]
        let dx := gB tg ((starRingEnd K) y • dy) dx
        let dx := fB tf ds dx
        dx) :=
  HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule f g _ _ hf.toHasRevFDerivUpdate
    hg.toHasRevFDerivUpdate

theorem mul_rule (f g : X → K) {τf τg : Type*} {fP fB gP gB}
    (hf : HasRevFDerivTapeUpdate K f τf fP fB) (hg : HasRevFDerivTapeUpdate K g τg gP gB) :
    HasRevFDerivTapeUpdate K (fun x => f x * g x) ((K × K) × (τf × τg))
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y * z, ((y, z), (tf, tg))))
      (fun t dy dx =>
        let' (yz, tt) := t
        let' (y, z) := yz
        let' (tf, tg) := tt
        let dy₁ := (starRingEnd K) y • dy
        let dy₂ := (starRingEnd K) z • dy
        let dx := gB tg dy₁ dx
        let dx := fB tf dy₂ dx
        dx) :=
  HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule f g _ _ hf.toHasRevFDerivUpdate
    hg.toHasRevFDerivUpdate

end HasRevFDerivTapeUpdate

end NumLeanAD
