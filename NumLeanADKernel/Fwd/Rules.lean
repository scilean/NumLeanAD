/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.KernelCorrect
public import NumLeanADKernel.Fwd.RuleAttr
public import NumLean.Kernel.Lib.Prim

/-!
# Derivative rules of primitives

A rule is a `PrimRule` (`Fwd/Map.lean`) with the proof `PrimRule.Correct` that it is right, registered by
`@[kernel_fwd_rule]` on the proof (`Fwd/RuleAttr.lean`). A program is differentiated with the registered rules:
`k.fwd (rules := fwd_rules%)`, and `fwd_rules_correct%` is the proof the theorems ask for.

* `fmaRule`, `fmaRule_correct`: the fused multiply-add `fma(a, x, y)` of the kernel library
  (`NumLean/Kernel/Lib/Fma.lean`). Its tangent
  is `fma(da, x, fma(a, dx, dy))`: two fused multiply-adds, as the primitive itself.

* `tanhRule`, `tanhRule_correct`: the hyperbolic tangent `tanh(x)` of the kernel library. Its tangent is
  `(1 - tanh(x)²) dx`.

Both are rules of operations of NumLean's library that have a derivative everywhere, so they accept the primitive
by its library operation (`PrimRule.total`), and a program that calls them at a differentiated value passes
`Kernel.smoothCheck`.

To add the rule of another primitive, in any module: define the `PrimRule` (the name of the primitive, the tangent
at the types of its arguments, and the proposition `ok` that says which function it is about), prove
`PrimRule.Correct`, and tag the proof.
-/

@[expose] public section

open Filter Topology

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

/-- **The rule of `fma(a, x, y)`**: the tangent `da x + (a dx + dy)`, computed by two fused multiply-adds. It is
about a primitive whose function is the fused multiply-add of the model, `ROps.fma` (over a lawful scalar:
`a x + y`). -/
def fmaRule : PrimRule where
  name := "fma"
  tan args ret xs dxs fb :=
    match args, ret, xs, dxs, fb with
    | [.real, .real, .real], .real, xs, dxs, _ =>
      Lib.fma.call (dxs ⟨0, by decide⟩, xs ⟨1, by decide⟩,
        Lib.fma.call (xs ⟨0, by decide⟩, dxs ⟨1, by decide⟩, dxs ⟨2, by decide⟩, ⟨⟩), ⟨⟩)
    | _, _, _, _, fb => fb
  ok := fun {R} [ROps R] {Rt} [SmallTensorOps R Rt] args ret f _ =>
    match args, ret, f with
    | [.real, .real, .real], .real, f =>
      ∀ w : Env R [.real, .real, .real], f.spec w = ROps.fma w.1 w.2.1 w.2.2.1
    | _, _, _ => False
  total args ret f :=
    match args, ret, f with
    | [.real, .real, .real], .real, f => match f.lib with
      | some .fma => true
      | _ => false
    | _, _, _ => false
  total_ok args ret f h v := by
    split at h
    · split at h
      · rename_i hl
        exact fun w => Prim.lib_spec _ _ hl w
      · cases h
    · cases h

attribute [local instance] nnfOfOps

/-- Over a lawful scalar the fused multiply-add is the product followed by the sum. -/
theorem Lemmas.fma_eq {R : Type} [ROps R] [ToReal R] [LawfulROps R] (a x y : R) : ROps.fma a x y = a * x + y :=
  LawfulROps.toReal_injective (by
    rw [LawfulROps.toReal_fma, LawfulRCOps.toReal_add (K := R), LawfulROps.toReal_mul])

theorem Lemmas.fma_hasTan {R : Type} [ROps R] [ToReal R] [LawfulROps R] {P : Type} [NormedAddCommGroup P]
    [NormedSpace R P] {p₀ dp : P} {x0 x1 x2 : P → R} {d0 d1 d2 : R} (h0 : HasTan p₀ dp x0 d0)
    (h1 : HasTan p₀ dp x1 d1) (h2 : HasTan p₀ dp x2 d2) :
    HasTan p₀ dp (fun p => ROps.fma (x0 p) (x1 p) (x2 p)) (ROps.fma d0 (x1 p₀) (ROps.fma (x0 p₀) d1 d2)) := by
  have e : (fun p => ROps.fma (x0 p) (x1 p) (x2 p)) = fun p => x0 p * x1 p + x2 p :=
    funext fun p => Lemmas.fma_eq _ _ _
  rw [e, Lemmas.fma_eq, Lemmas.fma_eq, ← add_assoc]
  exact (h0.mul h1).add h2

@[kernel_fwd_rule]
theorem fmaRule_correct : fmaRule.Correct := by
  intro R _ _ _ P _ _ p₀ dp Rt _ S Γ c ρ args ret f xs dxs fb X hx hdx hok
  unfold fmaRule at hok
  simp only at hok
  split at hok
  · rename_i f
    have key := Lemmas.fma_hasTan (R := R) (x0 := X ⟨0, by decide⟩) (x1 := X ⟨1, by decide⟩) (x2 := X ⟨2, by decide⟩)
      (hdx ⟨0, by decide⟩) (hdx ⟨1, by decide⟩) (hdx ⟨2, by decide⟩)
    rw [← hx ⟨0, by decide⟩, ← hx ⟨1, by decide⟩] at key
    exact HasTan.congr (.of_forall fun p => hok (Env.ofFn _ fun i => X i p)) key
  · exact hok.elim

/-- **The rule of `tanh(x)`**: the tangent `(1 - tanh(x)²) dx`. It is about a primitive whose function is the
hyperbolic tangent of the model, `ROps.tanh`. -/
def tanhRule : PrimRule where
  name := "tanh"
  tan args ret xs dxs fb :=
    match args, ret, xs, dxs, fb with
    | [.real], .real, xs, dxs, _ =>
      .rbin .mul (dxs ⟨0, by decide⟩)
        (.rbin .sub (.litNat 1)
          (.rbin .mul (Lib.tanh.call (xs ⟨0, by decide⟩, ⟨⟩)) (Lib.tanh.call (xs ⟨0, by decide⟩, ⟨⟩))))
    | _, _, _, _, fb => fb
  ok := fun {R} [ROps R] {Rt} [SmallTensorOps R Rt] args ret f _ =>
    match args, ret, f with
    | [.real], .real, f => ∀ w : Env R [.real], f.spec w = ROps.tanh w.1
    | _, _, _ => False
  total args ret f :=
    match args, ret, f with
    | [.real], .real, f => match f.lib with
      | some .tanh => true
      | _ => false
    | _, _, _ => false
  total_ok args ret f h v := by
    split at h
    · split at h
      · rename_i hl
        exact fun w => Prim.lib_spec _ _ hl w
      · cases h
    · cases h

theorem Lemmas.tanh_hasTan {R : Type} [ROps R] [ToReal R] [LawfulROps R] {P : Type} [NormedAddCommGroup P]
    [NormedSpace R P] {p₀ dp : P} {x : P → R} {d : R} (h : HasTan p₀ dp x d) :
    HasTan p₀ dp (fun p => ROps.tanh (x p)) (d * (1 - ROps.tanh (x p₀) * ROps.tanh (x p₀))) :=
  HasTan.comp (NumLeanAD.Scalar.hasDerivAt_tanh (x p₀)) h

@[kernel_fwd_rule]
theorem tanhRule_correct : tanhRule.Correct := by
  intro R _ _ _ P _ _ p₀ dp Rt _ S Γ c ρ args ret f xs dxs fb X hx hdx hok
  unfold tanhRule at hok
  simp only at hok
  split at hok
  · rename_i f
    have key := Lemmas.tanh_hasTan (R := R) (x := X ⟨0, by decide⟩) (hdx ⟨0, by decide⟩)
    rw [← hx ⟨0, by decide⟩] at key
    exact HasTan.congr (.of_forall fun p => hok (Env.ofFn _ fun i => X i p)) key
  · exact hok.elim

end NumLean.KernelLang
