module

import NumLeanADNumLean
import NumLeanADNumLeanTests.DataSynthTrace
meta import NumLeanADNumLeanTests.FiniteDifference
meta import NumLean

/-!
# `autodiff` end to end

`autodiff scale in a x` on `scale a x = a • x` (two arguments, a scalar and a tensor) and
`autodiff normSq in x` on `normSq x = x.dot x` (one argument): the generated programs are pinned
(`#print`), the rules are applied by the engine inside a bigger function without unfolding the
primitive (`data_synth_trace` shows `scale.revDeriv`), the gradient of the bigger function is
extracted with `assuming` and checked at `Float64` against the exact gradient and central finite
differences. The programs are `@[irreducible]` unless `(reducible := true)`. The rejections (a
recursive definition, a name that is not an argument, an implicit binder) are pinned too.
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
  let y₁ := a;
  let y₁_1 := x;
  let y₁_2 := y₁ • y₁_1;
  (y₁_2, fun dy =>
    let ds := y₁_1.dot dy;
    let dy := y₁ • dy;
    (ds, dy))
-/
#guard_msgs in
#print scale.revDeriv

-- The forward program: `(a • x, a • dx + da • x)`.
/--
info: @[irreducible] private def scale.fwdDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R → R^[n] → R × R^[n] → R^[n] × R^[n] :=
fun {R Rs} [RealModelOps R Rs] {n} a x p' =>
  let y₁ := a;
  let y₂ := p'.1;
  let y₁_1 := x;
  let y₂_1 := p'.2;
  let y₁_2 := y₁ • y₁_1;
  let y₂ := y₁ • y₂_1 + y₂ • y₁_1;
  (y₁_2, y₂)
-/
#guard_msgs in
#print scale.fwdDeriv

-- The rule: one premise per named argument, the pullback calls `scale.revDeriv`.
/--
info: @scale.arg_ax.HasRevFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] {n : ℕ} [inst_1 : ToReal R]
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] {V : Type} [inst_4 : NormedAddCommGroup V]
  [inst_5 : NormedSpace R V] [inst_6 : AdjointSpace R V] (f : V → R) (g : V → R^[n]) {f' : V → R × (R → V)}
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
  [inst_2 : NumLean.LawfulROps R] [inst_3 : NumLean.LawfulTensorRingOps Rs R] {V : Type} [inst_4 : NormedAddCommGroup V]
  [inst_5 : NormedSpace R V] [inst_6 : AdjointSpace R V] (f : V → R^[n]) {f' : V → R^[n] × (R^[n] → V)},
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

-- Both primitives, nested: `normSq (scale (normSq w) w)`.
/--
info: fun w =>
  let x := normSq.revDeriv w;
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
    let da := dF da;
    let dv := da + db;
    dv)
-/
#guard_msgs in
example {n : ℕ} : letI := rclikeOfOps R
    ∃ f', HasRevFDeriv R (fun w : R^[n] => normSq (scale (normSq w) w)) f' :=
  ⟨_, by data_synth_trace⟩

end Lawful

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

/-- error: autodiff: powR is recursive (a loop is a `Fin.foldl`, which has its rule) -/
#guard_msgs in
autodiff powR in x

/-- error: autodiff: scale has no argument `z` -/
#guard_msgs in
autodiff scale in z

/-- error: autodiff: the argument `n` of scale is not an explicit binder -/
#guard_msgs in
autodiff scale in n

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
autodiff ratio in x (disch := scalar_ne_zero)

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
  [NumLean.LawfulTensorRingOps Rs R] {V : Type} [NormedAddCommGroup V] [NormedSpace R V] [AdjointSpace R V] (f : V → R)
  {f' : V → R × (R → V)} (hf : HasRevFDeriv R f f') :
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
