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
info: def NumLeanADNumLeanTests.TapeEngine.llsqGradientStack : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {m : ℕ} → R^[m] → ℕ → R^[m] :=
fun {R Rs} [RealModelOps R Rs] {m} x n =>
  (have as :=
        forAllInAcc₂ (0...n) ⟨0, TapeStack.empty (R × R) n⟩ fun as i h =>
          have xa₂ := as.fst;
          have t := Llsq.node n (finOfMem i h);
          have y₁ := Llsq.sign t;
          have as_1 :=
            forAllInAcc₂ (0...m) ⟨0, TapeStack.empty Unit m⟩ fun as i h =>
              have xa₂ := as.fst;
              have y₁ := xa₂ * t;
              have x₁ := x[(finOfMem i h).rev];
              have y₁ := y₁ + x₁;
              have x₂ := ();
              ⟨y₁, TapeStack.set as.snd (finOfMem i h) x₂⟩;
          have a := as_1.fst;
          have y₁ := y₁ - a;
          have y₁_1 := y₁ * y₁;
          have y₁_2 := xa₂ + y₁_1;
          ⟨y₁_2, TapeStack.set as.snd (finOfMem i h) (t, y₁)⟩;
      have a := as.fst;
      have s := as.snd;
      have y₁ := a / 2;
      (y₁, fun dy =>
        have dz := dy * (1 / 2);
        have dxda :=
          forAllInAcc₂ (0...n) ⟨0, dz⟩ fun dxda k h =>
            have i := (finOfMem k h).rev;
            have t := TapeStack.get s i;
            have dy := dxda.snd;
            have dx₁ := dxda.fst;
            have dx₂ := dy;
            have dy₁ := t.2 * dy;
            have dy₂ := t.2 * dy;
            have dx₂_1 := dy₁ + dy₂;
            have dz := -dx₂_1;
            have dxda :=
              forAllInAcc₂ (0...m) ⟨(dx₁, dx₂), dz⟩ fun dxda k h =>
                have i := (finOfMem k h).rev;
                have dy := dxda.snd;
                have dx₁ := dxda.fst;
                have dy₂ := t.1 * dy;
                have dx₂ := dy₂;
                have dx := dx₁.1;
                have dx₁₁ := dx.set i.rev (dx[i.rev] + dy);
                have dx₁₂ := dx₁.2;
                ⟨(dx₁₁, dx₁₂), dx₂⟩;
            have dx := dxda.fst;
            have dx_1 := dx.1;
            have da := dx.2;
            ⟨dx_1, da⟩;
        have dx := dxda.fst;
        dx)).2
    1
-/
#guard_msgs in
#print llsqGradientStack

/-- The entries' largest distance between the tape form and the closure form. -/
meta def NumLeanADNumLeanTests.TapeEngine.maxDist (m n : Nat) : Float := Id.run do
  let x : Float64^[m] := Tensor.ofFn fun i => (i.val.toFloat + 1) * 0.25
  let a := llsqGradientStack x n
  let b := Llsq.gradient x n
  let mut d : Float := 0
  for k in List.finRange m do
    d := max d (Float.abs (a[k] - b[k]))
  return d


/-- info: [0.000000, 0.000000, 0.000000] -/
#guard_msgs in
#eval [NumLeanADNumLeanTests.TapeEngine.maxDist 1 2, NumLeanADNumLeanTests.TapeEngine.maxDist 4 16,
  NumLeanADNumLeanTests.TapeEngine.maxDist 32 64]
