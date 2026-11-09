module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `for_all_fast` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R`: the sum of the entries of
`x : R^[n]` as a `for_all_fast` loop (`loopSum`), what `for_all_simp` makes of the `do` block
(`forAllInAcc` over `0...n` with the read at `⟨i, h.2⟩`), the three relations through
`forAllInAcc.arg_initf.*_rule`, the raw outputs pinned (`data_synth_trace`) and the simproc forms.
Then a loop with two mutable variables (`loopSumProd`): its `MProd` state through
`forAllIn'_mprod2_eq_forAllInAcc` and the `MProd` rules (`Rules/MProd.lean`), the raw outputs
pinned. The `letI` is in the proof context as well: the engine synthesizes
`NormedAddCommGroup (R^[n] × R)` for the slot's packed pair there, as the `Fin.foldl` rule needs it
too (`IteRuleTest`). The `do` block's `have`s are zeta-reduced before the engine (it takes `let`
telescopes, not `have`); the two reads of the loop's result are shared again by the emitter.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal)
open NumLeanAD NumLeanADNumLeanTests

set_option linter.style.haveILetI false

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRealModelOps R] {n : ℕ}

/-- The sum of the entries as a `for_all_fast` loop. -/
def loopSum (x : R^[n]) : R := Id.run do
  let mut s := 0
  for_all_fast i in 0...n do
    s := s + x[i]
  return s

/-- `for_all_simp` on the `do` block: the loop as `forAllInAcc`, the read at `⟨i, h.2⟩`. -/
example : (fun x : R^[n] => loopSum x) =
    fun x : R^[n] => forAllInAcc (0...n) 0 fun s i h => s + x[(⟨i, h.2⟩ : Fin n)] := by
  simp only [loopSum, for_all_simp]

example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => loopSum x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSum, for_all_simp]; data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => loopSum x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSum, for_all_simp]; data_synth⟩

example : letI := rclikeOfOps R
    ∃ f', HasRevFDerivUpdate R (fun x : R^[n] => loopSum x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSum, for_all_simp]; data_synth⟩

-- The engine's raw reverse output (`data_synth_trace`, `DataSynthTrace.lean`): the loop runs
-- forward with one closure per iteration (the read's pullback writes one entry of `dx`), the
-- pullback runs the closures from the seed.
/--
info: fun x =>
  let x :=
    forAllInAcc (0...n) (0, fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x₁ := x[⟨i, ⋯⟩];
      let y₁ := a + x₁;
      (y₁, fun da dx =>
        let dx₂ := 0 + da;
        let dx₁ := dx.set ⟨i, ⋯⟩ (dx[⟨i, ⋯⟩] + da);
        let x := df dx₂ dx₁;
        let da := x.1;
        let dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    let dx := x.2;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => loopSum x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSum, for_all_simp]; data_synth_trace⟩

-- The raw forward output: the pair `(s, ds)` as the state.
/--
info: fun x x' =>
  let x :=
    forAllInAcc (0...n) (0, 0) fun ada i h =>
      let a := ada.1;
      let da := ada.2;
      let x₁ := x[⟨i, ⋯⟩];
      let x₂ := x'[⟨i, ⋯⟩];
      let y₁ := a + x₁;
      let y₂ := da + x₂;
      (y₁, y₂);
  let a := x.1;
  let da := x.2;
  (a, da)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => loopSum x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSum, for_all_simp]; data_synth_trace⟩

/-- The reverse output through the simproc form (`-zeta`: the lets are the program's sharing;
`ops_simp` drops the seed's `0 + da`). The simproc leaves `have`s and the loop's own membership
proofs, so the equality with the program written here closes by `rfl`. -/
example : (letI := rclikeOfOps R; revFDeriv R (fun x : R^[n] => loopSum x)) =
    (letI := rclikeOfOps R; fun x =>
      let r := forAllInAcc (0...n) ((0 : R), fun (da : R) (dx : R^[n]) => (da, dx)) fun adf i h =>
        let a := adf.1
        let df := adf.2
        let x₁ := x[(⟨i, h.2⟩ : Fin n)]
        let y₁ := a + x₁
        (y₁, fun da dx =>
          let dx₂ := da
          let dx₁ := dx.set (⟨i, h.2⟩ : Fin n) (dx[(⟨i, h.2⟩ : Fin n)] + da)
          let r := df dx₂ dx₁
          let da := r.1
          let dx := r.2
          (da, dx))
      let a := r.1
      let df := r.2
      (a, fun dy =>
        let r := df dy 0
        let dx := r.2
        dx)) := by
  letI := rclikeOfOps R
  conv_lhs => simp only [loopSum, for_all_simp]
  simp -zeta only [revFDeriv_simproc, ops_simp]
  rfl

/-- The forward output through the simproc form. -/
example : (letI := rclikeOfOps R; fwdFDeriv R (fun x : R^[n] => loopSum x)) =
    (letI := rclikeOfOps R; fun x dx =>
      let r := forAllInAcc (0...n) ((0 : R), (0 : R)) fun ada i h =>
        let a := ada.1
        let da := ada.2
        let x₁ := x[(⟨i, h.2⟩ : Fin n)]
        let x₂ := dx[(⟨i, h.2⟩ : Fin n)]
        let y₁ := a + x₁
        let y₂ := da + x₂
        (y₁, y₂)
      let a := r.1
      let da := r.2
      (a, da)) := by
  letI := rclikeOfOps R
  conv_lhs => simp only [loopSum, for_all_simp]
  simp -zeta only [fwdFDeriv_simproc, ops_simp]
  rfl

/-! ### Two mutable variables: an `MProd` state -/

/-- `Σ_i x_i + Π_i x_i` with two mutable variables. -/
def loopSumProd (x : R^[n]) : R := Id.run do
  let mut s : R := 0
  let mut p : R := 1
  for_all_fast i in 0...n do
    s := s + x[i]
    p := p * x[i]
  return s + p

/-- `for_all_simp` on the two-variable block: the loop as `forAllInAcc` on the `Prod` state
(`forAllInAcc_mprod`, E36), the result's projections (zeta duplicates the loop; the engine's emitter
shares it again). -/
example : (fun x : R^[n] => loopSumProd x) =
    fun x : R^[n] =>
      (forAllInAcc (0...n) ((0, 1) : R × R) fun acc i h =>
        (acc.1 + x[(⟨i, h.2⟩ : Fin n)], acc.2 * x[(⟨i, h.2⟩ : Fin n)])).1 +
      (forAllInAcc (0...n) ((0, 1) : R × R) fun acc i h =>
        (acc.1 + x[(⟨i, h.2⟩ : Fin n)], acc.2 * x[(⟨i, h.2⟩ : Fin n)])).2 := by
  simp only [loopSumProd, for_all_simp]

/-- A tensor among the variables, passed through: the default path reads and pulls back in place,
one entry per step (no `MProd`, no `Tensor.set 0`, no full-size add in the loop). -/
def loopPassThrough (x : R^[n]) : R := Id.run do
  let mut y := x
  let mut s : R := 0
  for_all_fast i in 0...n do
    s := s + y[i]
    y := y
  return s

/--
info: fun x =>
  let x :=
    forAllInAcc (0...n) ((x, 0), fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x₁ := a.1;
      let x₁_1 := a.2;
      let x₁_2 := x₁[⟨i, ⋯⟩];
      let y₁ := x₁_1 + x₁_2;
      ((x₁, y₁), fun da dx =>
        let dy := da.1;
        let dz := da.2;
        let dx₂₁ := 0 + dy;
        let dx₂₂ := 0 + dz;
        let dx₂₁ := dx₂₁.set ⟨i, ⋯⟩ (dx₂₁[⟨i, ⋯⟩] + dz);
        let x := df (dx₂₁, dx₂₂) dx;
        let da := x.1;
        let dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  let x₁ := a.2;
  (x₁, fun dy =>
    let x := df (0, dy) 0;
    let da := x.1;
    let dx := x.2;
    let dy := da.1;
    let dx := dx + dy;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => loopPassThrough x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopPassThrough, for_all_simp]; data_synth_trace⟩


-- The raw reverse output of `loopSumProd`: the state a virtual pair, the seed `(dy, dy)`.
/--
info: fun x =>
  let x :=
    forAllInAcc (0...n) ((0, 1), fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x₁ := a.1;
      let x₁_1 := x[⟨i, ⋯⟩];
      let y₁ := x₁ + x₁_1;
      let x₁ := a.2;
      let y₁_1 := x₁ * x₁_1;
      ((y₁, y₁_1), fun da dx =>
        let dy := da.1;
        let dz := da.2;
        let dx₂₁ := 0 + dy;
        let dx₁ := dx.set ⟨i, ⋯⟩ (dx[⟨i, ⋯⟩] + dy);
        let dy₁ := (starRingEnd R) x₁ • dz;
        let dy₂ := (starRingEnd R) x₁_1 • dz;
        let dx₁ := dx₁.set ⟨i, ⋯⟩ (dx₁[⟨i, ⋯⟩] + dy₁);
        let dx₂₂ := 0 + dy₂;
        let x := df (dx₂₁, dx₂₂) dx₁;
        let da := x.1;
        let dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  let y₁ := a.1;
  let y₁_1 := a.2;
  let y₁ := y₁ + y₁_1;
  (y₁, fun dy =>
    let x := df (dy, dy) 0;
    let dx := x.2;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => loopSumProd x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSumProd, for_all_simp]; data_synth_trace⟩

-- The raw forward output.
/--
info: fun x x' =>
  let x :=
    forAllInAcc (0...n) ((0, 1), 0) fun ada i h =>
      let a := ada.1;
      let da := ada.2;
      let x₁ := a.1;
      let x₂ := da.1;
      let x₁_1 := x[⟨i, ⋯⟩];
      let x₂_1 := x'[⟨i, ⋯⟩];
      let y₁ := x₁ + x₁_1;
      let y₂ := x₂ + x₂_1;
      let x₁ := a.2;
      let x₂ := da.2;
      let y₁_1 := x₁ * x₁_1;
      let y₂_1 := x₁ * x₂_1 + x₁_1 * x₂;
      ((y₁, y₁_1), y₂, y₂_1);
  let a := x.1;
  let da := x.2;
  let x₁ := a.1;
  let x₂ := da.1;
  let x₁_1 := a.2;
  let x₂_1 := da.2;
  let y₁ := x₁ + x₁_1;
  let y₂ := x₂ + x₂_1;
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => loopSumProd x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSumProd, for_all_simp]; data_synth_trace⟩

/-! The same block with the simproc off: a state that reaches the engine as an `MProd`, through the
rules of `Rules/MProd.lean`. -/

-- The raw reverse output, the simproc off: one loop on the `MProd` state, each closure pulling `⟨ds, dp⟩` back
-- through `MProd.mk`, the reads and the projections; the loop's result, used through both
-- projections, is let-bound by the engine (E16) and the pullback seeds it once with `⟨dy, dy⟩`.
/--
info: fun x =>
  let y₁ := ⟨0, 1⟩;
  let x :=
    forAllInAcc (0...n) (y₁, fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x₁ := a.fst;
      let x₁_1 := x[⟨i, ⋯⟩];
      let y₁ := x₁ + x₁_1;
      let x₁ := a.snd;
      let y₁_1 := x₁ * x₁_1;
      let y₁ := ⟨y₁, y₁_1⟩;
      (y₁, fun da dx =>
        let dy := da.fst;
        let dz := da.snd;
        let dx' := MProd.fst 0;
        let dy' := MProd.snd 0;
        let dx₂ := ⟨dx' + dy, dy'⟩;
        let dx₁ := dx.set ⟨i, ⋯⟩ (dx[⟨i, ⋯⟩] + dy);
        let dy₁ := (starRingEnd R) x₁ • dz;
        let dy₂ := (starRingEnd R) x₁_1 • dz;
        let dx₁ := dx₁.set ⟨i, ⋯⟩ (dx₁[⟨i, ⋯⟩] + dy₁);
        let dx' := dx₂.fst;
        let dy' := dx₂.snd;
        let dx₂ := ⟨dx', dy' + dy₂⟩;
        let x := df dx₂ dx₁;
        let da := x.1;
        let dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  let y₁ := a.fst;
  let y₁_1 := a.snd;
  let y₁ := y₁ + y₁_1;
  (y₁, fun dy =>
    let dx' := MProd.fst 0;
    let dy' := MProd.snd 0;
    let dx := ⟨dx' + dy, dy'⟩;
    let dx' := dx.fst;
    let dy' := dx.snd;
    let dx := ⟨dx', dy' + dy⟩;
    let x := df dx 0;
    let dx := x.2;
    dx)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun x : R^[n] => loopSumProd x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSumProd, for_all_simp, -forAllInAcc_mprod]; data_synth_trace⟩

-- The raw forward output, the simproc off: the `MProd` state and its tangent side by side.
/--
info: fun x x' =>
  let y₁ := ⟨0, 1⟩;
  let x :=
    forAllInAcc (0...n) (y₁, 0) fun ada i h =>
      let a := ada.1;
      let da := ada.2;
      let x₁ := a.fst;
      let x₂ := da.fst;
      let x₁_1 := x[⟨i, ⋯⟩];
      let x₂_1 := x'[⟨i, ⋯⟩];
      let y₁ := x₁ + x₁_1;
      let y₂ := x₂ + x₂_1;
      let x₁ := a.snd;
      let x₂ := da.snd;
      let y₁_1 := x₁ * x₁_1;
      let y₂_1 := x₁ * x₂_1 + x₁_1 * x₂;
      let y₁ := ⟨y₁, y₁_1⟩;
      let y₂ := ⟨y₂, y₂_1⟩;
      (y₁, y₂);
  let a := x.1;
  let da := x.2;
  let x₁ := a.fst;
  let x₂ := da.fst;
  let x₁_1 := a.snd;
  let x₂_1 := da.snd;
  let y₁ := x₁ + x₁_1;
  let y₂ := x₂ + x₂_1;
  (y₁, y₂)
-/
#guard_msgs in
example : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun x : R^[n] => loopSumProd x) f' := by
  letI := rclikeOfOps R
  exact ⟨_, by simp only [loopSumProd, for_all_simp, -forAllInAcc_mprod]; data_synth_trace⟩
