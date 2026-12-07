/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# `Fin.foldl` of an addition is a sum

The reverse rules of `Finset.sum` and `pi` accumulate the pullbacks with `Fin.foldl`; this is the
sum they compute.
-/

@[expose] public section

namespace Fin

variable {M : Type*} [AddCommMonoid M]

/-- A `Fin.foldl` loop that adds `f i` to `init` is `init + ∑ i, f i`. Mathlib has `Fin.foldl` only
through lists (`Fin.foldl_eq_foldl_finRange`, `Fin.sum_ofFn`) and no lemma on a fold of `+` itself;
NumLean has it as `Fin.foldl_add_eq_add_sum`, which the engine (Mathlib only) cannot import; hence
the prime. -/
theorem foldl_add_eq_add_sum' : ∀ (n : ℕ) (f : Fin n → M) (init : M),
    Fin.foldl n (fun acc i => acc + f i) init = init + ∑ i, f i
  | 0, f, init => by simp
  | n + 1, f, init => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ← add_assoc]
    exact congrArg (· + f (Fin.last n)) (foldl_add_eq_add_sum' n (fun i => f i.castSucc) init)

end Fin
