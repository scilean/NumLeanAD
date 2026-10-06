module

import NumLeanAD

-- Minimal kernel-checked smoke test for the cached Mathlib baseline.
example (x : ℕ) : x + 0 = x := Nat.add_zero x
