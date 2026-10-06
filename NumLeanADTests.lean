module

import NumLeanAD
import NumLeanADTests.Bench.GeneratorsTest

-- Minimal kernel-checked smoke test for the cached Mathlib baseline.
example (x : ℕ) : x + 0 = x := Nat.add_zero x
