module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `ite` and `dite` rules through the engine

`fun x => if c then f x else g x` with `c` independent of `x` at a generic lawful real scalar `R`:
a closed condition (`(0 : ℕ) = 0`), a variable one (`n = 0`), composed with a product, forward, and
a bound index inside `Tensor.ofFn` (`if i.val = 0 then …`, the shape of `ode`, `lstm`, `ht`). The
engine selects the rule (the `Prop` and its `Decidable` instance are pattern variables and a hole)
and pushes the branch into the pullback. `dite` (`if h : c then f h x else g h x`): the rules'
function slots sit under the proof binder `h` (`Rule.slotFirst`), the engine visits each branch in
a scope with `h` as a parameter and the output keeps the `dite`, the branch proof passed to the
branch's pullback (`x[⟨i.val - 1, by omega⟩]` inside `Tensor.ofFn`, the shape of `ode`'s
right-hand side). Also pinned: the scalar-state `Fin.foldl` over a tensor variable, which fails
before the `ite` on `NormedAddCommGroup (R^[3] × R)` (gaps note E1).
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
  let ydf :=
    Vector.ofFn fun i =>
      let y₁ := x[i];
      let y₁_1 := y₁ * y₁;
      let y₁_2 := if ↑i = 0 then y₁_1 else y₁;
      (y₁_2, fun dyi dx =>
        let dx :=
          if ↑i = 0 then
            let dy₁ := (starRingEnd R) y₁ • dyi;
            let dy₂ := (starRingEnd R) y₁ • dyi;
            let dx := dx.set i (dx[i] + dy₁);
            let dx := dx.set i (dx[i] + dy₂);
            dx
          else dx.set i (dx[i] + dyi);
        dx);
  let y₁ := ⊞ i => ydf[i].1;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let x := ydf[i];
          let df' := x.2;
          let dyi := dy[i];
          let dx := df' dyi dx;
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

/-- The `dite` reverse output through the simproc and `ops_simp`: the branch proof is bound in the
primal and in the pullback. -/
example (n : Nat) :
    (letI := rclikeOfOps R; revFDeriv R (fun x : R => if _ : n = 0 then x * x else x)) =
    (letI := rclikeOfOps R; fun x =>
      (if _ : n = 0 then x * x else x, fun dr => if _ : n = 0 then x * dr + x * dr else dr)) := by
  letI := rclikeOfOps R
  simp only [revFDeriv_simproc, ops_simp]

/-- The `dite` forward output: the pair of the branch taken. -/
example (n : Nat) :
    (letI := rclikeOfOps R; fwdFDeriv R (fun x : R => if _ : n = 0 then x * x else x)) =
    (letI := rclikeOfOps R; fun x dx =>
      if _ : n = 0 then (x * x, x * dx + x * dx) else (x, dx)) := by
  letI := rclikeOfOps R
  simp only [fwdFDeriv_simproc, ops_simp]

-- `dite`, reverse: each branch is a scope over `h`, the `dite` stays in the primal and in the
-- pullback.
/--
info: fun x =>
  let y₁ :=
    if h : n = 0 then
      let y₁ := x * x;
      y₁
    else x;
  (y₁, fun dy =>
    let dx :=
      if h : n = 0 then
        let dy₁ := (starRingEnd R) x • dy;
        let dy₂ := (starRingEnd R) x • dy;
        let dx := 0 + dy₁;
        let dx := dx + dy₂;
        dx
      else
        let dx := 0 + dy;
        dx;
    dx)
-/
#guard_msgs in
example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R => if _ : n = 0 then x * x else x) f' :=
  ⟨_, by data_synth_trace⟩

-- `dite`, forward: the `dite` of the pairs.
/--
info: fun x x' =>
  let s :=
    if h : n = 0 then
      let y₁ := x * x;
      let y₂ := x * x' + x * x';
      (y₁, y₂)
    else (x, x');
  s
-/
#guard_msgs in
example (n : Nat) : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R => if _ : n = 0 then x * x else x) f' :=
  ⟨_, by data_synth_trace⟩

-- `dite` inside `Tensor.ofFn`, the shape of `ode`'s right-hand side (with the constant factor
-- `y[⟨i.val - 1, _⟩]` of `ode` the engine stops at E1): the branch proof `h` reaches the index
-- of the `else` branch's pullback.
/--
info: fun x =>
  let ydf :=
    Vector.ofFn fun i =>
      let y₁ :=
        if h : ↑i = 0 then
          let y₁ := x[i];
          y₁
        else
          let y₁ := x[⟨↑i - 1, ⋯⟩];
          y₁;
      (y₁, fun dyi dx =>
        let dx :=
          if h : ↑i = 0 then
            let dx := dx.set i (dx[i] + dyi);
            dx
          else
            let dx := dx.set ⟨↑i - 1, ⋯⟩ (dx[⟨↑i - 1, ⋯⟩] + dyi);
            dx;
        dx);
  let y₁ := ⊞ i => ydf[i].1;
  (y₁, fun dy =>
    let dx :=
      Fin.foldl n
        (fun dx i =>
          let x := ydf[i];
          let df' := x.2;
          let dyi := dy[i];
          let dx := df' dyi dx;
          dx)
        0;
    dx)
-/
#guard_msgs in
set_option linter.unusedVariables false in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R
      (fun x : R^[n] =>
        (Tensor.ofFn fun i : Fin n =>
          if h : i.val = 0 then x[i] else x[(⟨i.val - 1, by omega⟩ : Fin n)] : R^[n]))
      f' :=
  ⟨_, by data_synth_trace⟩
