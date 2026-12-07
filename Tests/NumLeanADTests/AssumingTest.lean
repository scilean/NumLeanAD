/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD

/-!
# `assuming … in … rewrite_by …` (`NumLeanAD/Meta/Tactic/Assuming.lean`), with plain Mathlib
-/

namespace NumLeanADTests.Assuming

/-- An operation (the model of an Ops-tier class). -/
class Foo (α : Type) where
  foo : α

instance (priority := low) instFooNat : Foo ℕ := ⟨7⟩

/-- A law over the operation (the model of a Lawful-tier class). `instFooNat` has low priority,
so that `Bar.toFoo` is tried first for `Foo ℕ` and a `Bar ℕ` in scope is used. -/
class Bar (α : Type) extends Foo α where
  law : foo = foo

/-- The lawful structure as a reducible definition, not an instance (the model of
`rclikeOfRCOps`). -/
abbrev barNat : Bar ℕ := { instFooNat with law := rfl }

def useFoo (α : Type) [Foo α] : α := Foo.foo

variable {ι : Type} (f : ι → ℕ)

/-! A hypothesis the normal form does not need: assumed, used by the term, gone after `simp`. -/

example : (assuming [Fintype ι] in (∑ i, f i) * 0 rewrite_by simp) = 0 := rfl

/-- info: 0 : ℕ -/
#guard_msgs in
#check assuming [Fintype ι] in (∑ i, f i) * 0 rewrite_by simp

/-! Without `rewrite_by`. -/

/-- info: 0 : ℕ -/
#guard_msgs in
#check assuming [Fintype ι] in (0 : ℕ)

/-! A let-bound instance that the term uses (local instances come first) is normalized to the
global one when it is that up to unfolding instances, through a lawful-tier instance too. -/

/-- info: @useFoo Nat instFooNat : Nat -/
#guard_msgs in
set_option pp.explicit true in
#check assuming (_ : Foo ℕ := ⟨7⟩) in useFoo ℕ

/-- info: @useFoo Nat instFooNat : Nat -/
#guard_msgs in
set_option pp.explicit true in
#check assuming (_ : Bar ℕ := barNat) in useFoo ℕ

/-- info: @useFoo Nat instFooNat : Nat -/
#guard_msgs in
set_option pp.explicit true in
#check assuming (_ : Bar ℕ := { instFooNat with law := rfl }) in useFoo ℕ

/-! A let-bound instance that is not the global one stays, zeta-reduced: the result is free of the
assumptions. -/

/-- info: @useFoo Nat (@Foo.mk Nat (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))) : Nat -/
#guard_msgs in
set_option pp.explicit true in
#check assuming (_ : Foo ℕ := ⟨8⟩) in useFoo ℕ

/-! Failures: a hypothesis left in the result, an instance derived from a hypothesis. -/

/--
error: assuming: the result depends on the assumptions
  ∑ i, f i
the instance subterm
  inst✝
of type
  Fintype ι
could not be normalized: no instance outside the assumptions
-/
#guard_msgs in
example : ℕ := assuming [Fintype ι] in ∑ i, f i

/--
error: assuming: the result depends on the assumptions
  useFoo ℕ
the instance subterm
  inst✝.toFoo
of type
  Foo ℕ
could not be normalized: not definitionally equal (at instances transparency) to the instance found outside the assumptions
  instFooNat
-/
#guard_msgs in
example : ℕ := assuming [Bar ℕ] in useFoo ℕ

end NumLeanADTests.Assuming
