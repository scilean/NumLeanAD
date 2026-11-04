module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace

/-!
# The `for_all_fast` rules through the engine

At a generic lawful real scalar `R` with `letI := rclikeOfOps R`: the sum of the entries of
`x : R^[n]` as a `for_all_fast` loop (`loopSum`), what `for_all_simp` makes of the `do` block
(`forAllInAcc` over `0...n` with the read at `⟨i, h.2⟩`), the three relations through
`forAllInAcc.arg_initf.*_rule`, the raw outputs pinned (`data_synth_trace`) and the simproc forms.
The `letI` is in the proof context as well: the engine synthesizes `NormedAddCommGroup (R^[n] × R)`
for the slot's packed pair there, as the `Fin.foldl` rule needs it too (`IteRuleTest`).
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
