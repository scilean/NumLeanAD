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

/-- A `Fin.foldl` loop that adds `f i` to `init` is `init + ∑ i, f i`. -/
theorem foldl_add_eq_add_sum : ∀ (n : ℕ) (f : Fin n → M) (init : M),
    Fin.foldl n (fun acc i => acc + f i) init = init + ∑ i, f i
  | 0, f, init => by simp
  | n + 1, f, init => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ← add_assoc]
    exact congrArg (· + f (Fin.last n)) (foldl_add_eq_add_sum n (fun i => f i.castSucc) init)

/-- A `Fin.foldl` loop that adds `f i` from `0` is `∑ i, f i`. -/
theorem foldl_add_eq_sum' (n : ℕ) (f : Fin n → M) :
    Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i, f i := by
  rw [foldl_add_eq_add_sum, zero_add]

end Fin
