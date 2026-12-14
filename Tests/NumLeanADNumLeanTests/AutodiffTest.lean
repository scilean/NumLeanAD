/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
import NumLeanADNumLeanTests.DataSynthTrace
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `autodiff` end to end

`autodiff scale in a x` on `scale a x = a • x` (two arguments, a scalar and a tensor),
`autodiff normSq in x` on `normSq x = x.dot x` (one argument), `autodiff axpy3 in a x y` on
`a • x + y` (three) and `autodiff lin4 in a b x y` on `a • x + b • y` (four, the largest arity):
the generated programs are pinned (`#print`), the rules are applied by the engine inside a bigger
function without unfolding the primitive (`data_synth_trace` shows `scale.revDeriv`), the gradient
of the bigger function is extracted with `assuming` and checked at `Float64` against the exact
gradient and central finite differences. The programs are `@[irreducible]` unless
`(reducible := true)`. The rejections (a recursive definition, a name that is not an argument, an
implicit binder, five named arguments) are pinned too. `autodiff quad in a x (rules := tape)` pins
the tape form (`quad.Tape`, `quad.revDerivPrimal`, `quad.revDerivPullback`, the tape theorem) and
runs it at `Float64` against the closure form.
-/

open NumLean (Tensor RealModelOps LawfulRealModelOps ToReal Float64 ROps)
open NumLeanAD NumLeanADNumLeanTests

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

/-- `a • x`: a two-argument function of a scalar and a tensor. -/
def scale {n : ℕ} (a : R) (x : R^[n]) : R^[n] := a • x

autodiff scale in a x

-- The reverse program: the value and the pullback `dy ↦ (⟪x, dy⟫, a • dy)`, over the operations
-- classes (`•` and `dot`).
/--
info: @[irreducible] private def scale.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R^[n] × (R^[n] → R × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} a x =>
  have y₁ := a;
  have y₁_1 := x;
  have y₁_2 := y₁ • y₁_1;
  (y₁_2, fun dy =>
    have ds := y₁_1.dot dy;
    have dy := y₁ • dy;
    (ds, dy))
-/
#guard_msgs in
#print scale.revDeriv

-- The forward program: `(a • x, a • dx + da • x)`.
/--
info: @[irreducible] private def scale.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R × R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} a x p' =>
  have y₂ := p'.1;
  have y₂_1 := p'.2;
  have y₁ := a;
  have y₁_1 := x;
  have y₁_2 := y₁ • y₁_1;
  have y₂ := y₁ • y₂_1 + y₂ • y₁_1;
  (y₁_2, y₂)
-/
#guard_msgs in
#print scale.fwdDeriv

-- The rule: one premise per named argument, the pullback calls `scale.revDeriv`.
/--
info: @scale.arg_ax.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R]
  {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] [inst_7 : Inner R V]
  [inst_8 : NumLean.AdjointSpace R V] (f : V → R) (g : V → R^[n]) {f' : V → R × (R → V)}
  {g' : V → R^[n] × (R^[n] → V → V)},
  HasRevFDeriv R f f' →
    HasRevFDerivUpdate R g g' →
      HasRevFDeriv R (fun v => scale (f v) (g v)) fun v =>
        let x := f' v;
        let a := x.1;
        let df := x.2;
        let x := g' v;
        let b := x.1;
        let dg := x.2;
        let x := scale.revDeriv a b;
        let w := x.1;
        let dF := x.2;
        (w, fun dw =>
          let x := dF dw;
          let da := x.1;
          let db := x.2;
          let dv := df da;
          let dv := dg db dv;
          dv)
-/
#guard_msgs in
#check @scale.arg_ax.HasRevFDeriv_rule

/-- `x.dot x`: a one-argument function with a scalar result. -/
def normSq {n : ℕ} (x : R^[n]) : R := x.dot x

autodiff normSq in x

/--
info: @[irreducible] private def normSq.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R × (R → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  let y₁ := x.dot x;
  (y₁, fun dy =>
    let dz := dy • x;
    let dy := dy • x;
    let dx := dz + dy;
    dx)
-/
#guard_msgs in
#print normSq.revDeriv

-- The one-argument rule: `comp_rule` with `normSq.revDeriv`.
/--
info: @normSq.arg_x.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R]
  {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] [inst_7 : Inner R V]
  [inst_8 : NumLean.AdjointSpace R V] (f : V → R^[n]) {f' : V → R^[n] × (R^[n] → V)},
  HasRevFDeriv R f f' →
    HasRevFDeriv R (fun v => normSq (f v)) fun v =>
      let x := f' v;
      let a := x.1;
      let df := x.2;
      let x := normSq.revDeriv a;
      let w := x.1;
      let dF := x.2;
      (w, fun dw =>
        let da := dF dw;
        let dv := df da;
        dv)
-/
#guard_msgs in
#check @normSq.arg_x.HasRevFDeriv_rule

-- One argument also gets the accumulating program and the `simple` rule of `HasRevFDerivUpdate`
-- (E17): the pullback adds into `dx` in place, no cotangent built from zero.
/--
info: @[irreducible] private def normSq.revDerivUpdate : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R × (R → R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  let y₁ := x.dot x;
  (y₁, fun dr dx =>
    let dz := dr • x;
    let dy := dr • x;
    let dx := dx + dz;
    let dx := dx + dy;
    dx)
-/
#guard_msgs in
#print normSq.revDerivUpdate

/--
info: @normSq.arg_x.HasRevFDerivUpdate_simple_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R],
  HasRevFDerivUpdate R (fun x => normSq x) fun x =>
    let x := normSq.revDerivUpdate x;
    let w := x.1;
    let dF := x.2;
    (w, fun dw dv => dF dw dv)
-/
#guard_msgs in
#check @normSq.arg_x.HasRevFDerivUpdate_simple_rule

/-! ### Three and four named arguments -/

/-- `a • x + y`: three arguments. -/
def axpy3 {n : ℕ} (a : R) (x y : R^[n]) : R^[n] := a • x + y

autodiff axpy3 in a x y

-- The program over the nested pair `R × (R^[n] × R^[n])`: the pullback `dy ↦ (⟪x, dy⟫, a • dy, dy)`.
/--
info: @[irreducible] private def axpy3.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R^[n] → R^[n] × (R^[n] → R × R^[n] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} a x y =>
  let y₁ := a;
  let y₁_1 := (x, y);
  let x₁ := y₁_1.1;
  let x₁_1 := y₁_1.2;
  let y₁_2 := y₁ • x₁;
  let y₁_3 := y₁_2 + x₁_1;
  (y₁_3, fun dy =>
    have ds := x₁.dot dy;
    have dz := y₁ • dy;
    (ds, dz, dy))
-/
#guard_msgs in
#print axpy3.revDeriv

-- The rule: three premises (the second and third `Update`), the cotangent of the nested pair
-- peeled as `(da, dbc)`, `(db, dc)`.
/--
info: @axpy3.arg_axy.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R]
  {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] [inst_7 : Inner R V]
  [inst_8 : NumLean.AdjointSpace R V] (f : V → R) (g h : V → R^[n]) {f' : V → R × (R → V)}
  {g' h' : V → R^[n] × (R^[n] → V → V)},
  HasRevFDeriv R f f' →
    HasRevFDerivUpdate R g g' →
      HasRevFDerivUpdate R h h' →
        HasRevFDeriv R (fun v => axpy3 (f v) (g v) (h v)) fun v =>
          let x := f' v;
          let a := x.1;
          let df := x.2;
          let x := g' v;
          let b := x.1;
          let dg := x.2;
          let x := h' v;
          let c := x.1;
          let dh := x.2;
          let x := axpy3.revDeriv a b c;
          let w := x.1;
          let dF := x.2;
          (w, fun dw =>
            let x := dF dw;
            let da := x.1;
            let dbc := x.2;
            let x := dbc;
            let db := x.1;
            let dc := x.2;
            let dv := df da;
            let dv := dg db dv;
            let dv := dh dc dv;
            dv)
-/
#guard_msgs in
#check @axpy3.arg_axy.HasRevFDeriv_rule

/-- `a • x + b • y`: four arguments, the largest arity. -/
def lin4 {n : ℕ} (a b : R) (x y : R^[n]) : R^[n] := a • x + b • y

autodiff lin4 in a b x y

-- The program over `R × (R × (R^[n] × R^[n]))`.
/--
info: @[irreducible] private def lin4.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R → R^[n] → R^[n] → R^[n] × (R^[n] → R × R × R^[n] × R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} a b x y =>
  let y₁ := a;
  let y₁_1 := (b, x, y);
  let x₁ := y₁_1.2;
  let x₁_1 := x₁.1;
  let x₁ := x₁.2;
  let x₁_2 := y₁_1.1;
  let y₁_2 := y₁ • x₁_1;
  let y₁_3 := x₁_2 • x₁;
  let y₁_4 := y₁_2 + y₁_3;
  (y₁_4, fun dy =>
    have ds := x₁_1.dot dy;
    have dz := y₁ • dy;
    have ds_1 := x₁.dot dy;
    have dz_1 := x₁_2 • dy;
    (ds, ds_1, dz, dz_1))
-/
#guard_msgs in
#print lin4.revDeriv

-- The forward rule: four premises, the tangents as the nested tuple `(da, db, dc, dd)`.
/--
info: @lin4.arg_abxy.HasFwdFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R]
  {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] (f g : V → R) (h k : V → R^[n])
  {f' g' : V → V → R × R} {h' k' : V → V → R^[n] × R^[n]},
  HasFwdFDeriv R f f' →
    HasFwdFDeriv R g g' →
      HasFwdFDeriv R h h' →
        HasFwdFDeriv R k k' →
          HasFwdFDeriv R (fun v => lin4 (f v) (g v) (h v) (k v)) fun v dv =>
            let x := f' v dv;
            let a := x.1;
            let da := x.2;
            let x := g' v dv;
            let b := x.1;
            let db := x.2;
            let x := h' v dv;
            let c := x.1;
            let dc := x.2;
            let x := k' v dv;
            let d := x.1;
            let dd := x.2;
            lin4.fwdDeriv a b c d (da, db, dc, dd)
-/
#guard_msgs in
#check @lin4.arg_abxy.HasFwdFDeriv_rule

/-! ### The rules at a call site -/

section Lawful

variable [ToReal R] [LawfulRealModelOps R]

-- `scale` inside a bigger function: the engine applies `scale.arg_ax.HasRevFDeriv_rule` (the
-- `dot` rule's premise on `scale (w.dot w) w`) and the output calls `scale.revDeriv`; `scale`
-- is not unfolded.
/--
info: fun w =>
  let y₁ := w.dot w;
  let x := scale.revDeriv y₁ w;
  let w_1 := x.1;
  let dF := x.2;
  let y₁ := w_1.dot w;
  (y₁, fun dy =>
    let dz := dy • w_1;
    let dy := dy • w;
    let x := dF dy;
    let da := x.1;
    let db := x.2;
    let dz_1 := da • w;
    let dy := da • w;
    let dx := dz + dz_1;
    let dx := dx + dy;
    let dv := dx + db;
    dv)
-/
#guard_msgs in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] => (scale (w.dot w) w).dot w) f' :=
  ⟨_, by data_synth_trace⟩

-- Both primitives, nested: `normSq (scale (normSq w) w)`; the inner `normSq w` is at the variable,
-- so its `simple` accumulating rule applies (`normSq.revDerivUpdate w`, seeded with `0` by the
-- `comp` rule's `HasRevFDeriv` premise), the outer one goes through the `fn` rule.
/--
info: fun w =>
  let x := normSq.revDerivUpdate w;
  let w_1 := x.1;
  let dF := x.2;
  let x := scale.revDeriv w_1 w;
  let w := x.1;
  let dF_1 := x.2;
  let x := normSq.revDeriv w;
  let w := x.1;
  let dF_2 := x.2;
  (w, fun dy =>
    let da := dF_2 dy;
    let x := dF_1 da;
    let da := x.1;
    let db := x.2;
    let dv := dF da 0;
    let dv := dv + db;
    dv)
-/
#guard_msgs in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] => normSq (scale (normSq w) w)) f' :=
  ⟨_, by data_synth_trace⟩

-- Three arguments at a call site, all depending on `w`: the engine applies
-- `axpy3.arg_axy.HasRevFDeriv_rule` and splits the cotangent of the nested pair.
/--
info: fun w =>
  let y₁ := w.dot w;
  let x := axpy3.revDeriv y₁ w w;
  let w_1 := x.1;
  let dF := x.2;
  let y₁ := w_1.dot w;
  (y₁, fun dy =>
    let dz := dy • w_1;
    let dy := dy • w;
    let x := dF dy;
    let da := x.1;
    let dbc := x.2;
    let db := dbc.1;
    let dc := dbc.2;
    let dz_1 := da • w;
    let dy := da • w;
    let dx := dz + dz_1;
    let dx := dx + dy;
    let dv := dx + db;
    let dv := dv + dc;
    dv)
-/
#guard_msgs in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] => (axpy3 (w.dot w) w w).dot w) f' :=
  ⟨_, by data_synth_trace⟩

-- Four arguments, forward mode: `lin4.arg_abxy.HasFwdFDeriv_rule` with the nested tangent tuple.
/--
info: fun w w' =>
  let y₁ := w.dot w;
  let y₂ := w.dot w' + w'.dot w;
  let y := lin4.fwdDeriv y₁ y₁ w w (y₂, y₂, w', w');
  let y_1 := y.1;
  let dy := y.2;
  let y₁ := y_1.dot w;
  let y₂ := y_1.dot w' + dy.dot w;
  (y₁, y₂)
-/
#guard_msgs in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasFwdFDeriv R (fun w : R^[n] => (lin4 (w.dot w) (w.dot w) w w).dot w) f' :=
  ⟨_, by data_synth_trace⟩

end Lawful

/-- The gradient of `w ↦ ⟪axpy3 ⟪w, w⟫ w w, w⟫ = ⟪w, w⟫² + ⟪w, w⟫`, extracted. -/
def grad3 {n : ℕ} (w : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun w => (axpy3 (w.dot w) w w).dot w) w).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/-- The gradient of `w ↦ ⟪lin4 ⟪w, w⟫ ⟪w, w⟫ w w, w⟫ = 2 ⟪w, w⟫²`, extracted. -/
def grad4 {n : ℕ} (w : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun w => (lin4 (w.dot w) (w.dot w) w w).dot w) w).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/-- The gradient of `w ↦ ⟪scale ⟪w, w⟫ w, w⟫ = ⟪w, w⟫²`, extracted: a program that calls
`scale.revDeriv`. -/
def gradBig {n : ℕ} (w : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun w => (scale (w.dot w) w).dot w) w).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def gradBig : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} w =>
  (have y₁ := w.dot w;
      have x := scale.revDeriv y₁ w;
      have w_1 := x.1;
      have dF := x.2;
      have y₁ := w_1.dot w;
      (y₁, fun dy =>
        have dz := dy • w_1;
        have dy := dy • w;
        have x := dF dy;
        have da := x.1;
        have db := x.2;
        have dz_1 := da • w;
        have dy := da • w;
        have dx := dz + dz_1;
        have dx := dx + dy;
        have dv := dx + db;
        dv)).2
    1
-/
#guard_msgs in
#print gradBig

end Generic

/-! ### Rejections -/

section Rejections

variable {R Rs : Type} [RealModelOps R Rs]

/-- `x ^ n` by recursion on `n`. -/
def powR (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => x * powR x n

autodiff powR in x

/-- error: autodiff: scale has no argument `z` -/
#guard_msgs in
autodiff scale in z

/-- error: autodiff: the argument `n` of scale is not an explicit binder -/
#guard_msgs in
autodiff scale in n

/-- `(a + b + c) • x + y`: five differentiable arguments. -/
def five {n : ℕ} (a b c : R) (x y : R^[n]) : R^[n] := (a + b + c) • x + y

-- The arity is capped by the lemmas of `Autodiff/Lemmas.lean`; further arguments are grouped in
-- a pair by hand.
/--
error: autodiff: 5 named arguments; one to 4 are supported (the arity lemmas of `Autodiff/Lemmas.lean`); group further arguments in a pair
-/
#guard_msgs in
autodiff five in a b c x y

end Rejections

/-! ### A side condition -/

section Side

variable {R Rs : Type} [RealModelOps R Rs]

/-- `x / 2`: a division of the differentiated quantity by a numeral. -/
def half (x : R) : R := x / 2

-- A division by a constant is the one-slot rule `HDiv.hDiv.arg_a0.*_const_rule`
-- (`Rules/DivConst.lean`), with no side condition: the pullback scales by `1 / 2`.
autodiff half in x

/--
info: @[irreducible] private def half.revDeriv : {R Rs : Type} → [RealModelOps R Rs] → R → R × (R → R) :=
fun {R Rs} [RealModelOps R Rs] x =>
  have y₁ := x / 2;
  (y₁, fun dy =>
    have dx := dy * (1 / 2);
    dx)
-/
#guard_msgs in
#print half.revDeriv

/-- `x / (exp x + 1)`: a division whose divisor depends on `x`. -/
def ratio (x : R) : R := x / (ROps.exp x + 1)

-- The division rule's side condition `∀ x, g x ≠ 0` reaches the discharger as
-- `∀ x, exp x + 1 ≠ 0` (the engine's function `g` unfolded to the source, E9), which the default
-- stages do not prove and `scalar_ne_zero` (`Rules/Positivity.lean`) proves through `toReal`: the
-- programs' simprocs run it (`(disch := …)` on the `simp` steps of the `rewrite_by` sequence), so
-- the programs are synthesized, and the theorems' `data_synth` runs it, so the uncurried theorem
-- and the rules are proved.
autodiff ratio in x

/--
info: @[irreducible] private def ratio.revDeriv : {R Rs : Type} → [RealModelOps R Rs] → R → R × (R → R) :=
fun {R Rs} [RealModelOps R Rs] x =>
  let y := ROps.exp x;
  let y₁ := y + 1;
  let y₁_1 := x / y₁;
  (y₁_1, fun dy =>
    let s := (y₁ ^ 2)⁻¹;
    let dy₁ := -s * (x * dy);
    let dy₂ := s * (y₁ * dy);
    let dx := dy₁ * y;
    let dx := dx + dy₂;
    dx)
-/
#guard_msgs in
#print ratio.revDeriv

/--
info: half.arg_x.HasRevFDeriv_rule {R Rs : Type} [RealModelOps R Rs] [ToReal R] [NumLean.LawfulROps R]
  [NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R] {V : Type} [NormedAddCommGroup V]
  [NormedSpace R V] [Inner R V] [NumLean.AdjointSpace R V] (f : V → R) {f' : V → R × (R → V)}
  (hf : HasRevFDeriv R f f') :
  HasRevFDeriv R (fun v => half (f v)) fun v =>
    let x := f' v;
    let a := x.1;
    let df := x.2;
    let x := half.revDeriv a;
    let w := x.1;
    let dF := x.2;
    (w, fun dw =>
      let da := dF dw;
      let dv := df da;
      dv)
-/
#guard_msgs in
#check half.arg_x.HasRevFDeriv_rule

end Side

/-! ### The options -/

section Options

variable {R Rs : Type} [RealModelOps R Rs]

/-- `x + x`. -/
def twice {n : ℕ} (x : R^[n]) : R^[n] := x + x

-- `(conv := …)` replaces the program's rewrite sequence, `(disch := …)` the discharger (never
-- run here: `twice` has no side condition, so the linters would flag the tactic), `(rules := rev)`
-- skips the forward program and rule, `(reducible := true)` leaves the program reducible (no
-- `@[irreducible]` in the pin).
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
autodiff twice in x
  (conv := simp -zeta only [twice]; simp -zeta only [revFDeriv_simproc, ops_simp])
  (disch := intros; norm_num)
  (rules := rev)
  (reducible := true)

/--
info: private def twice.revDeriv : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R^[n] → R^[n] × (R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} x =>
  let y₁ := x + x;
  (y₁, fun dy =>
    let dx := dy + dy;
    dx)
-/
#guard_msgs in
#print twice.revDeriv

/-- error: Unknown constant `_private.NumLeanADNumLeanTests.AutodiffTest.0.twice.fwdDeriv` -/
#guard_msgs in
#check twice.fwdDeriv

end Options

/-! ### The tape form -/

section Tape

variable {R Rs : Type} [RealModelOps R Rs]

/-- `let y := x.dot x; let z := a * y; z * y`: a let telescope whose pullback reads `x`, `y`, `a`
and `z`. -/
def quad {n : ℕ} (a : R) (x : R^[n]) : R := let y := x.dot x; let z := a * y; z * y

autodiff quad in a x (rules := tape)

-- The tape is the live set of the closure-form pullback (`x`, `y`, `a`, `z`), over the binders its
-- type needs.
/--
info: @[reducible] private def quad.Tape : {R : Type} → Type :=
fun {R} => R × R
-/
#guard_msgs in
#print quad.Tape

-- The forward pass: the primal telescope of `quad.revDeriv` returning the value and the tape.
/--
info: private def quad.revDerivPrimal : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R × quad.Tape :=
fun {R Rs} [RealModelOps R Rs] {n} a x =>
  let y₁ := x;
  let y₁ := y₁.dot y₁;
  let x₁ := a;
  let y₁_1 := x₁ * y₁;
  let y₁_2 := y₁_1 * y₁;
  (y₁_2, y₁, y₁_1)
-/
#guard_msgs in
#print quad.revDerivPrimal

-- The backward pass: the pullback's body over the named arguments and the projections of the tape:
-- `a` and `x` are read from the arguments, not stored.
/--
info: private def quad.revDerivPullback : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → quad.Tape → R → R × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} a x t dy =>
  let y₁ := t.1;
  let y₁_1 := t.2;
  let dy₁ := y₁_1 * dy;
  let dy₂ := y₁ * dy;
  let dy₁_1 := a * dy₂;
  let dy₂ := y₁ * dy₂;
  let dx₁ := dy₁ + dy₁_1;
  let dz := dx₁ • x;
  let dy := dx₁ • x;
  let dx₂ := dz + dy;
  (dy₂, dx₂)
-/
#guard_msgs in
#print quad.revDerivPullback

-- The closure theorem over the two programs, by `rfl`.
/--
info: @quad.arg_ax.HasRevFDeriv_tape_uncurried : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] [NumLean.LawfulTensorKernelOps Rs R],
  HasRevFDeriv R (fun p => quad p.1 p.2) fun p =>
    let x := (fun p => quad.revDerivPrimal p.1 p.2) p;
    let w := x.1;
    let t := x.2;
    (w, (fun p => quad.revDerivPullback p.1 p.2) p t)
-/
#guard_msgs in
#check @quad.arg_ax.HasRevFDeriv_tape_uncurried

end Tape

/-! ### At `Float64` -/

def w3 : Float64^[3] := ⊞[0.5, -1.0, 2.0]
def ones3 : Float64^[3] := ⊞[1.0, 1.0, 1.0]

-- The pullback of `scale` at `(2, w3)` on `(1, 1, 1)`: `(⟪w3, 1⟫, 2 • 1) = (1.5, (2, 2, 2))`.
/-- info: (1.500000, [2.000000,2.000000,2.000000]) -/
#guard_msgs in
#eval (scale.revDeriv 2.0 w3).2 ones3

-- The forward derivative of `scale` at `(2, w3)` along `(1, (1, 1, 1))`: `2 • 1 + 1 • w3`.
/-- info: ([1.000000,-2.000000,4.000000], [2.500000,1.000000,4.000000]) -/
#guard_msgs in
#eval scale.fwdDeriv 2.0 w3 (1.0, ones3)

-- `∇ ⟪w, w⟫² = 4 ⟪w, w⟫ w = 21 w` at `w3`.
/-- info: [10.500000,-21.000000,42.000000] -/
#guard_msgs in
#eval gradBig w3

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradBig w3) ((4 * w3.dot w3) • w3) ≤ 1e-12

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradBig w3) (fdGrad (fun w => (scale (w.dot w) w).dot w) w3 1e-5) ≤ 1e-5

-- The pullback of `axpy3` at `(2, w3, w3)` on `(1, 1, 1)`: `(⟪w3, 1⟫, 2 • 1, 1)`.
/-- info: (1.500000, ([2.000000,2.000000,2.000000], [1.000000,1.000000,1.000000])) -/
#guard_msgs in
#eval (axpy3.revDeriv 2.0 w3 w3).2 ones3

-- The forward derivative of `lin4` at `(2, 3, w3, w3)` along `(1, 1, 1, 1)`:
-- `(5 w3, 2 • 1 + w3 + 3 • 1 + w3) = (5 w3, 5 + 2 w3)`.
/-- info: ([2.500000,-5.000000,10.000000], [6.000000,3.000000,9.000000]) -/
#guard_msgs in
#eval lin4.fwdDeriv 2.0 3.0 w3 w3 (1.0, 1.0, ones3, ones3)

-- `∇ (⟪w, w⟫² + ⟪w, w⟫) = 4 ⟪w, w⟫ w + 2 w = 23 w` at `w3`.
/-- info: [11.500000,-23.000000,46.000000] -/
#guard_msgs in
#eval grad3 w3

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (grad3 w3) (fdGrad (fun w => (axpy3 (w.dot w) w w).dot w) w3 1e-5) ≤ 1e-5

-- `∇ 2 ⟪w, w⟫² = 8 ⟪w, w⟫ w = 42 w` at `w3`.
/-- info: [21.000000,-42.000000,84.000000] -/
#guard_msgs in
#eval grad4 w3

-- The tape form of `quad` at `(2, w3)` against its closure form: the backward pass on the tape
-- the forward pass returned, bit-identical (`(y², 4 a y • w)` with `y = ⟪w, w⟫ = 5.25`).
/-- info: (27.562500, [21.000000,-42.000000,84.000000]) -/
#guard_msgs in
#eval (quad.revDeriv 2.0 w3).2 1.0

/-- info: (27.562500, [21.000000,-42.000000,84.000000]) -/
#guard_msgs in
#eval let yt := quad.revDerivPrimal 2.0 w3; quad.revDerivPullback 2.0 w3 yt.2 1.0

/-- info: true -/
#guard_msgs in
#eval let yt := quad.revDerivPrimal 2.0 w3
  let c := (quad.revDeriv 2.0 w3).2 1.0
  let t := quad.revDerivPullback 2.0 w3 yt.2 1.0
  c.1 == t.1 && maxAbsDiff c.2 t.2 == 0

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (grad4 w3) (fdGrad (fun w => (lin4 (w.dot w) (w.dot w) w w).dot w) w3 1e-5) ≤ 1e-5

/-! ### `(unsafe := true)`: a side condition left as `sorry`, reported -/

/-- A division whose denominator is not known to be nonzero. -/
def invDot {R Rs : Type} [RealModelOps R Rs] {n : ℕ} (a : R) (x : R^[n]) : R := a / x.dot x

-- (one warning per derivation, `HasRevFDeriv` and `HasRevFDerivUpdate`: the program and its
-- theorem hold the one auxiliary theorem of the derivation, `DataSynth.withMemo`)
/--
warning: declaration uses `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
autodiff invDot in a x (rules := rev) (unsafe := true)

/-! ### A structural recursion: the derivative goes through it -/

/-- `x^(n+1)` of a vector's squared norm, by recursion on `n`. -/
@[autodiff x]
def recPow {R Rs : Type} [RealModelOps R Rs] {d : ℕ} : (n : ℕ) → (x : R^[d]) → R
  | 0, x => x.dot x
  | n + 1, x => x.dot x * recPow n x

-- `d/dx x³ = 3 x² = 12` at `2`: the recursion's variable after the named argument, `x` no tensor.
/-- info: 12.000000 -/
#guard_msgs in
#eval (powR.revDeriv (2.0 : Float64) 3).2 1.0

-- `∇ ⟪w, w⟫³ = 6 ⟪w, w⟫² w = 165.375 w` at `w3`.
/-- info: [82.687500,-165.375000,330.750000] -/
#guard_msgs in
#eval (recPow.revDeriv 2 w3).2 1.0

-- Forward: along `w3` itself, `∇ · w3 = 165.375 · 5.25`.
/-- info: (144.703125, 868.218750) -/
#guard_msgs in
#eval recPow.fwdDeriv 2 w3 w3

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff ((recPow.revDeriv 2 w3).2 1.0) (fdGrad (fun w => recPow 2 w) w3 1e-5) ≤ 1e-4

-- The theorem is by induction; nothing is assumed.
/--
info: '_private.NumLeanADNumLeanTests.AutodiffTest.0.recPow.arg_x.HasRevFDeriv_uncurried' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recPow.arg_x.HasRevFDeriv_uncurried

-- A recursion that is not `0` / `n + 1` of a natural number is refused by name.
/-- error: autodiff: everyOther is recursive, but not by the two equations `0` and `n + 1` of one natural number; other loops are `for_all_fast`, which have their rules -/
#guard_msgs in
@[autodiff x]
def everyOther {R Rs : Type} [RealModelOps R Rs] : (n : ℕ) → (x : R) → R
  | 0, x => x
  | 1, x => x
  | n + 2, x => x * everyOther n x

/-! ### `(subsets := true)`

`foo` differentiated in every proper subset of its named arguments too, each synthesized with the
others fixed, and the program of the arguments active at a call chosen by the engine. The body has a
nested primitive and a read, so no pass over the emitted program could separate its arguments. The
programs at the calls are pinned: without the option the first falls to the `fn` rule. The option does
not reach into a nested primitive: `subOuter.arg_b` is clean because `subTwo` has it too. -/

section Subsets

variable {R Rs : Type} [RealModelOps R Rs]

/-- A read of one entry of each argument. -/
def subTwo {n : ℕ} (i : Fin n) (a b : R^[n]) : R := a[i] * b[i]

autodiff subTwo in a b (subsets := true)

/-- A nested primitive and a read of the first argument. -/
def subOuter {n : ℕ} (i : Fin n) (a b : R^[n]) : R := subTwo (Rs := Rs) i a b + a[i]

autodiff subOuter in a b (subsets := true)

/--
info: @[irreducible] private def subOuter.arg_b.revDerivUpdate : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → Fin n → R^[n] → R^[n] → R × (R → R^[n] → R^[n]) :=
fun {R Rs} [RealModelOps R Rs] {n} i a b =>
  let x := subTwo.arg_b.revDerivUpdate i a b;
  let w := x.1;
  let dF := x.2;
  let y₁ := a[i];
  let y₁ := w + y₁;
  (y₁, fun dy dx =>
    have dx := dF dy dx;
    dx)
-/
#guard_msgs in
#print subOuter.arg_b.revDerivUpdate

/-- A constant first argument: `subOuter.arg_b`. -/
def gradSubConst {n : ℕ} (i : Fin n) (e x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => subOuter (Rs := Rs) i e x) x).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def gradSubConst : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → Fin n → R^[n] → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} i e x =>
  (have x := subOuter.arg_b.revDerivUpdate i e x;
      have w := x.1;
      have dF := x.2;
      (w, fun dy =>
        have dx := dF dy 0;
        dx)).2
    1
-/
#guard_msgs in
#print gradSubConst

/-- Both arguments, disjoint chains: the full program, through the lens. -/
def gradSubBoth {n : ℕ} (i : Fin n) (x y : R^[n]) : R^[n] × R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun p : R^[n] × R^[n] => subOuter (Rs := Rs) i p.1 p.2) (x, y)).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def gradSubBoth : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → Fin n → R^[n] → R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} i x y =>
  (have x := subOuter.revDerivUpdate i x y;
      have w := x.1;
      have dF := x.2;
      (w, fun dy =>
        have dx := dF dy 0;
        dx)).2
    1
-/
#guard_msgs in
#print gradSubBoth

/-- Three arguments, for a tuple among them. -/
@[autodiff a b e (subsets := true)]
def subThreeA {n : ℕ} (i : Fin n) (a b e : R^[n]) : R := subOuter (Rs := Rs) i a b * e[i]

/-- The first constant, the other two disjoint chains: `subThreeA.arg_be`. -/
def gradSubPair {n : ℕ} (i : Fin n) (e x y : R^[n]) : R^[n] × R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun p : R^[n] × R^[n] => subThreeA (Rs := Rs) i e p.1 p.2) (x, y)).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def gradSubPair : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → Fin n → R^[n] → R^[n] → R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} i e x y =>
  (have x := subThreeA.arg_be.revDerivUpdate i e x y;
      have w := x.1;
      have dF := x.2;
      (w, fun dy =>
        have dx := dF dy 0;
        dx)).2
    1
-/
#guard_msgs in
#print gradSubPair

/-- A forward derivative with a constant. -/
def fwdSubConst {n : ℕ} (i : Fin n) (e x dx : R^[n]) : R × R :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    fwdFDeriv R (fun x => subOuter (Rs := Rs) i e x) x dx
  rewrite_by simp -zeta only [fwdFDeriv_simproc, ops_simp]

/--
info: private def fwdSubConst : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → Fin n → R^[n] → R^[n] → R^[n] → R × R :=
fun {R Rs} [RealModelOps R Rs] {n} i e x dx =>
  have y := subOuter.arg_b.fwdDeriv i e x dx;
  y
-/
#guard_msgs in
#print fwdSubConst

/-- In a loop with a constant: one entry written per step, `subTwo.arg_b` updating in place. -/
def gradSubLoop {n : ℕ} (m : ℕ) (i : Fin n) (e x : R^[n]) : R^[n] :=
  assuming [ToReal R] [LawfulRealModelOps R] (_ : RCLike R := rclikeOfOps R) in
    (revFDeriv R (fun x => Fin.foldl m (fun (s : R) _ => s + subTwo (Rs := Rs) i e x) 0) x).2 1
  rewrite_by simp -zeta only [revFDeriv_simproc, ops_simp]

/--
info: private def gradSubLoop : {R Rs : Type} → [inst : RealModelOps R Rs] → {n : ℕ} → ℕ → Fin n → R^[n] → R^[n] → R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} m i e x =>
  (have x :=
        Fin.foldl m
          (fun adf i_1 =>
            have a := adf.1;
            have df := adf.2;
            have x := subTwo.arg_b.revDerivUpdate i e x;
            have w := x.1;
            have dF := x.2;
            have y₁ := a + w;
            (y₁, fun da dx =>
              have dx₂ := da;
              have dx₁ := dF da dx;
              have x := df dx₂ dx₁;
              have da := x.1;
              have dx := x.2;
              (da, dx)))
          (0, fun da dx => (da, dx));
      have a := x.1;
      have df := x.2;
      (a, fun dy =>
        have x := df dy 0;
        have dx := x.2;
        dx)).2
    1
-/
#guard_msgs in
#print gradSubLoop

end Subsets

/-- error: autodiff: `(subsets := true)` is not supported for a recursive function -/
#guard_msgs (error, drop all) in
@[autodiff x (subsets := true)]
def subRec {R Rs : Type} [RealModelOps R Rs] : (n : ℕ) → (x : R) → R
  | 0, x => x
  | n + 1, x => x * subRec n x

def subI : Fin 3 := ⟨1, by decide⟩

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradSubConst subI ones3 w3) (fdGrad (fun x => subOuter subI ones3 x) w3 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradSubBoth subI w3 ones3).1 (fdGrad (fun x => subOuter subI x ones3) w3 1e-6) ≤ 1e-6

/-- info: true -/
#guard_msgs in
#eval maxAbsDiff (gradSubPair subI ones3 w3 ones3).1
  (fdGrad (fun x => subThreeA subI ones3 x ones3) w3 1e-6) ≤ 1e-6
