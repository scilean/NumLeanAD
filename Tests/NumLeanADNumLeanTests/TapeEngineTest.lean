/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import NumLeanADNumLeanTests.TapeEngine
meta import NumLeanADGradBench.Llsq
import NumLeanADNumLeanTests.TapeEngine

/-!
# The engine's tape form of `llsq`

The program, pinned: `Horner`'s step has the tape `Unit` (`TapeStack.empty Unit m`, the loop constant
`t` a parameter), the sum's step tapes `(t, r)`, the cotangent of `r` is summed before Horner's
backward loop, which runs once per outer step; and its value against the closure form at `Float64`.
-/

open NumLean NumLeanAD NumLeanADGradBench NumLeanADNumLeanTests.TapeEngine

/--
info: @[irreducible] def NumLeanADGradBench.Llsq.primal.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {m : ℕ} → R^[m] → ℕ → R × (R → R^[m]) :=
<not imported>
-/
#guard_msgs in
#print Llsq.primal.revDeriv

/-- The entries' largest distance between the tape form and the closure form. -/
meta def NumLeanADNumLeanTests.TapeEngine.maxDist (m n : Nat) : Float := Id.run do
  let x : Float64^[m] := Tensor.ofFn fun i => (i.val.toFloat + 1) * 0.25
  let a := llsqGradientStack x n
  let b := Llsq.gradientClosure x n
  let mut d : Float := 0
  for k in List.finRange m do
    d := max d (Float.abs (a[k] - b[k]))
  return d


/-- info: [0.000000, 0.000000, 0.000000] -/
#guard_msgs in
#eval [NumLeanADNumLeanTests.TapeEngine.maxDist 1 2, NumLeanADNumLeanTests.TapeEngine.maxDist 4 16,
  NumLeanADNumLeanTests.TapeEngine.maxDist 32 64]
