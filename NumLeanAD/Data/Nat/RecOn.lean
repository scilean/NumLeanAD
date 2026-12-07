/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `natRecOn`

Recursion on a natural number as a compiled definition: the program of a recursive primitive of
`autodiff` (`NumLeanAD/Meta/Autodiff.lean`).
-/

@[expose] public section

namespace NumLeanAD.Autodiff

universe u

/-- Recursion on a natural number, compiled (unlike `Nat.rec`): the program of a recursive primitive
of `autodiff`, the derivative of the level below passed to the step. -/
@[specialize] def natRecOn {T : Nat → Sort u} (b : T 0) (s : ∀ n, T n → T (n + 1)) : (n : Nat) → T n
  | 0 => b
  | n + 1 => s n (natRecOn b s n)

end NumLeanAD.Autodiff
