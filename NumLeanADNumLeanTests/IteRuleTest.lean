module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `ite` rules through the engine

`fun x => if c then f x else g x` with `c` independent of `x` at a generic lawful real scalar `R`:
a closed condition (`(0 : ℕ) = 0`), a variable one (`n = 0`), composed with a product, forward, and
a bound index inside `Tensor.ofFn` (`if i.val = 0 then …`, the shape of `ode`, `lstm`, `ht`). The
engine selects the rule (the `Prop` and its `Decidable` instance are pattern variables and a hole)
and pushes the branch into the pullback. Also pinned: the scalar-state `Fin.foldl` over a tensor
variable, which fails before the `ite` on `NormedAddCommGroup (R^[3] × R)` (gaps note E1), and
`dite`, whose rules compile to kind `other` and are never selected (E7).
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal ROps)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R]

example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => if n = 0 then x * x else x) f' := ⟨_, by data_synth⟩

example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => if n = 0 then x * x else x) f' := ⟨_, by data_synth⟩

example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R => if n = 0 then x * x else x) f' := ⟨_, by data_synth⟩

/-- The reverse output, through the simproc and `ops_simp`: the branch is taken in the pullback. -/
example (n : Nat) :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R => if n = 0 then x * x else x)) =
    (letI := rclikeOfOps R; fun x =>
      (if n = 0 then x * x else x, fun dr => if n = 0 then x * dr + x * dr else dr)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The forward output: the pair of the branch taken. -/
example (n : Nat) :
    (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => if n = 0 then x * x else x)) =
    (letI := rclikeOfOps R; fun x dx =>
      if n = 0 then (x * x, x * dx + x * dx) else (x, dx)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- The engine's raw outputs (`data_synth_trace`, `DataSynthTrace.lean`).

-- A closed condition, reverse: the `ite` of the primals and of the pullbacks.
/--
info: fun x =>
  let y₁ := x * x;
  let y₁ := if 0 = 0 then y₁ else x;
  (y₁, fun dy =>
    let dx :=
      if 0 = 0 then
        let dy₁ := (starRingEnd R) x • dy;
        let dy₂ := (starRingEnd R) x • dy;
        let dx := 0 + dy₁;
        let dx := dx + dy₂;
        dx
      else 0 + dy;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => if (0 : Nat) = 0 then x * x else x) f' :=
  ⟨_, by data_synth_trace⟩

-- A closed condition, forward: the forward rule's output is the `ite` of the pairs.
/--
info: fun x x' =>
  let y₁ := x * x;
  let y₂ := x * x' + x * x';
  let y := if 0 = 0 then (y₁, y₂) else (x, x');
  y
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => if (0 : Nat) = 0 then x * x else x) f' :=
  ⟨_, by data_synth_trace⟩

-- A variable condition, composed with a product, reverse.
/--
info: fun x =>
  let y₁ := x * x;
  let y₁ := if n = 0 then y₁ else x;
  let y₁_1 := y₁ * x;
  (y₁_1, fun dy =>
    let dy₁ := (starRingEnd R) y₁ • dy;
    let dy₂ := (starRingEnd R) x • dy;
    let dx := 0 + dy₁;
    let dx :=
      if n = 0 then
        let dy₁ := (starRingEnd R) x • dy₂;
        let dy₂ := (starRingEnd R) x • dy₂;
        let dx := dx + dy₁;
        let dx := dx + dy₂;
        dx
      else dx + dy₂;
    dx)
-/
#guard_msgs in
example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => (if n = 0 then x * x else x) * x) f' :=
  ⟨_, by data_synth_trace⟩

-- Composed, forward: the `ite` of pairs is destructured by the product rule.
/--
info: fun x x' =>
  let y₁ := x * x;
  let y₂ := x * x' + x * x';
  let y := if n = 0 then (y₁, y₂) else (x, x');
  let y_1 := y.1;
  let dy := y.2;
  let y₁ := y_1 * x;
  let y₂ := y_1 * x' + x * dy;
  (y₁, y₂)
-/
#guard_msgs in
example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => (if n = 0 then x * x else x) * x) f' :=
  ⟨_, by data_synth_trace⟩

-- A bound index inside `Tensor.ofFn`: the branch inside the per-entry pullback.
/--
info: fun x =>
  let y₁ :=
    ⊞ i =>
      let y₁ := x[i];
      let y₁_1 := y₁ * y₁;
      let y₁ := if ↑i = 0 then y₁_1 else y₁;
      y₁;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let y₁ := x[i];
          let dyi := dy[i];
          let dx :=
            if ↑i = 0 then
              let dy₁ := (starRingEnd R) y₁ • dyi;
              let dy₂ := (starRingEnd R) y₁ • dyi;
              let dx := dx.set i (dx[i] + dy₁);
              let dx := dx.set i (dx[i] + dy₂);
              dx
            else dx.set i (dx[i] + dyi);
          dx)
        0;
    dx)
-/
#guard_msgs in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] =>
        (Tensor.ofFn fun i : Fin n => if i.val = 0 then x[i] * x[i] else x[i] : R^[n]))
      f' :=
  ⟨_, by data_synth_trace⟩

-- A scalar-state `Fin.foldl` over a tensor variable fails before the `ite` is reached: the
-- state pair `R^[3] × R` has no `NormedAddCommGroup` for the engine at a generic `R` (E1).
/--
error: data_synth: no rule of NumLeanAD.HasRevFDerivUpdate applies to
  Fin.foldl 3 (fun acc i => acc + if ↑i = 0 then x[i] * x[i] else x[i]) 0
  Fin.foldl.arg_initf.HasRevFDerivUpdate_rule: premise hf (∀ i, …) on
  fun acc i => acc + if ↑i = 0 then x[i] * x[i] else x[i]: data_synth: failed to synthesize
  NormedAddCommGroup (R^[3] × R)
-/
#guard_msgs (whitespace := lax) in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[3] =>
        Fin.foldl 3 (fun acc i => acc + (if i.val = 0 then x[i] * x[i] else x[i])) 0)
      f' :=
  ⟨_, by data_synth_trace⟩

-- `dite`: the rules of `Rules/Ite.lean` compile to kind `other` (the function slots are under
-- the binder `h`) and the engine finds no rule for the head (E7).
/--
error: data_synth: no rule for @dite among the rules of NumLeanAD.HasRevFDerivUpdate, in
  if x_1 : n = 0 then x * x else x
-/
#guard_msgs in
example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => if _ : n = 0 then x * x else x) f' :=
  ⟨_, by data_synth_trace⟩

/--
error: data_synth: no rule for @dite among the rules of NumLeanAD.HasFwdFDeriv, in
  if x_1 : n = 0 then x * x else x
-/
#guard_msgs in
example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => if _ : n = 0 then x * x else x) f' :=
  ⟨_, by data_synth_trace⟩
