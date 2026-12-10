/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all NumLeanADGradBench.Ode
import all NumLeanADGradBench.Det
import all NumLeanADGradBench.KMeans
import all NumLeanADGradBench.Gmm
import all NumLeanADGradBench.Lstm
import all NumLeanADGradBench.Ht

/-!
# The programs the engine synthesizes for the GradBench primals

The reverse (and, for `ht`, forward) programs of the primals of `Benchmarks/NumLeanADGradBench/`, printed and
pinned: a change of the engine that changes what a benchmark runs shows here. When it is intended,
`Benchmarks/scripts/update_pins.py LOG` applies the new output (`docs/design/gradbench.md`, "Pins").
-/

open NumLean NumLeanAD


/-! ## `ode` -/

namespace NumLeanADGradBench.Ode

-- The synthesized program: the fold's body calls `rk4Step.revDeriv` once per step (the stages
-- are inside it, shared), the final read seeds the pullback with a one-hot.
/--
info: @[irreducible] def NumLeanADGradBench.Ode.lastOutput.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n : ℕ} → R^[n + 1] → ℕ → R × (R → R^[n + 1]) :=
fun {R Rs} [RealModelOps R Rs] {n} x s =>
  let h := 2 / ↑s;
  let y₁ := Tensor.replicate 0;
  let x :=
    Fin.foldl s
      (fun adf i =>
        let a := adf.1;
        let df := adf.2;
        let x := rk4Step.revDerivUpdate x h a;
        let w := x.1;
        let dF := x.2;
        (w, fun da dx =>
          let dx := dF da (dx, 0);
          have dx_1 := dx.1;
          have da := dx.2;
          have x := df da dx_1;
          have da := x.1;
          have dx := x.2;
          (da, dx)))
      (y₁, fun da dx => (da, dx));
  let a := x.1;
  let df := x.2;
  let x₁ := a[⟨n, ⋯⟩];
  (x₁, fun dy =>
    let dy := Tensor.set 0 ⟨n, ⋯⟩ dy;
    let x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
#print lastOutput.revDeriv

end NumLeanADGradBench.Ode


/-! ## `det` -/

namespace NumLeanADGradBench.Det

-- The synthesized level: the expansion's loop calls `minor.revDerivUpdate` (one argument at the
-- variable `A`: its pullback accumulates into `dx` in place, E17) and the level below `fn'`, and
-- pulls back through them; the read `A[0, j]` pulls back as a one-hot update.
/--
info: def NumLeanADGradBench.Det.detByMinor.revDeriv.step : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    (n : ℕ) → (R^[n + 1, n + 1] → R × (R → R^[n + 1, n + 1])) → R^[n + 2, n + 2] → R × (R → R^[n + 2, n + 2]) :=
fun {R Rs} [RealModelOps R Rs] n fn' A =>
  let x :=
    forAllInAcc (0...n + 2) (0, fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let y₁ := sign ↑(finOfMem i h);
      let x₁ := A[(0, finOfMem i h)];
      let y₁_1 := y₁ * x₁;
      let x := minor.revDerivUpdate A (finOfMem i h);
      let w := x.1;
      let dF := x.2;
      let r := fn' w;
      let x₁ := r.1;
      let y₁_2 := y₁_1 * x₁;
      let y₁_3 := a + y₁_2;
      (y₁_3, fun da dx =>
        let dx₂ := da;
        let dy₁ := y₁_1 * da;
        let dy₂ := x₁ * da;
        let dy := r.2 dy₁;
        let dx₁ := dF dy dx;
        let dy₁ := y₁ * dy₂;
        have dx₁ := dx₁.set (0, finOfMem i h) (dx₁[(0, finOfMem i h)] + dy₁);
        have x := df dx₂ dx₁;
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print detByMinor.revDeriv.step

/--
info: 'NumLeanADGradBench.Det.detByMinor.arg_A.HasRevFDeriv_uncurried' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms detByMinor.arg_A.HasRevFDeriv_uncurried

end NumLeanADGradBench.Det


/-! ## `kmeans` -/

namespace NumLeanADGradBench.KMeans

-- The synthesized program: the loop over the points calls `sqDist.revDerivUpdate` once per point
-- (the centroids are the loop's variable, so the one-argument `simple` rule applies and the
-- pullback writes row `a i` of the accumulator in place: no zero `R^[k+1, d]` per point, E17).
/--
info: @[irreducible] def NumLeanADGradBench.KMeans.assignedCost.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] → {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → (Fin n → Fin (k + 1)) → R × (R → R^[k + 1, d]) :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids a =>
  let x :=
    forAllInAcc (0...n) (0, fun da dx => (da, dx)) fun adf i h =>
      let a_1 := adf.1;
      let df := adf.2;
      let x := sqDist.revDerivUpdate points centroids (finOfMem i h) (a (finOfMem i h));
      let w := x.1;
      let dF := x.2;
      let y₁ := a_1 + w;
      (y₁, fun da dx =>
        have dx₂ := da;
        have dx₁ := dF da dx;
        have x := df dx₂ dx₁;
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let df := x.2;
  (a, fun dy =>
    let x := df dy 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print assignedCost.revDeriv

-- The accumulating program of `sqDist`: the pullback writes `d` entries of the accumulator.
/--
info: @[irreducible] def NumLeanADGradBench.KMeans.sqDist.revDerivUpdate : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {n d k : ℕ} → R^[n, d] → R^[k + 1, d] → Fin n → Fin (k + 1) → R × (R → R^[k + 1, d] → R^[k + 1, d]) :=
fun {R Rs} [RealModelOps R Rs] {n d k} points centroids i j =>
  let as :=
    forAllInAcc₂ (0...d) ⟨0, TapeStack.empty R d⟩ fun as i_1 h =>
      let xa₂ := as.fst;
      let y₁ := points[(i, finOfMem i_1 h)];
      let x₁ := centroids[(j, finOfMem i_1 h)];
      let y₁ := y₁ - x₁;
      let y₁_1 := y₁ * y₁;
      let y₁_2 := xa₂ + y₁_1;
      ⟨y₁_2, TapeStack.set as.snd (finOfMem i_1 h) y₁⟩;
  let a := as.fst;
  let s := as.snd;
  (a, fun da dx =>
    let dxda :=
      forAllInAcc₂ (0...d) ⟨dx, da⟩ fun dxda k_1 h =>
        let dy := dxda.snd;
        let dx₁ := dxda.fst;
        let t := TapeStack.get s (finOfMem k_1 h).rev;
        let dx₂ := dy;
        let dy₁ := t * dy;
        let dy₂ := t * dy;
        let dx₂_1 := dy₁ + dy₂;
        let dz := -dx₂_1;
        have dx₁ := dx₁.set (j, (finOfMem k_1 h).rev) (dx₁[(j, (finOfMem k_1 h).rev)] + dz);
        ⟨dx₁, dx₂⟩;
    have dx := dxda.fst;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print sqDist.revDerivUpdate

end NumLeanADGradBench.KMeans


/-! ## `gmm` -/

namespace NumLeanADGradBench.Gmm

-- The synthesized program: the four `let` values call their programs (`sumPoints.revDeriv` holds
-- the stack of the points' tapes), the log-sum-exp of `alpha` pulls back as `softmax`.
/--
info: @[irreducible] def NumLeanADGradBench.Gmm.objectiveLoops.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {d k n : ℕ} →
      R^[k + 1] →
        R^[k + 1, d] →
          R^[k + 1, d] →
            R^[k + 1, LTri d] →
              R^[n, d] → ℕ → R → R × (R → R^[k + 1] × R^[k + 1, d] × R^[k + 1, d] × R^[k + 1, LTri d]) :=
fun {R Rs} [RealModelOps R Rs] {d k n} alpha mu q l x m gamma =>
  let y₁ := (mu, q, l);
  let x₁ := y₁.2;
  let x₁ := x₁.1;
  let x_1 := expEntries.revDerivUpdate x₁;
  let w := x_1.1;
  let dF := x_1.2;
  let x₁ := (mu, q, l);
  let x₁ := x₁.2;
  let x₁ := x₁.1;
  let x_2 := rowSums.revDerivUpdate x₁;
  let w_1 := x_2.1;
  let dF_1 := x_2.2;
  let y₁ := -↑(n * d) / 2 * ROps.log (2 * ROps.pi);
  let x₁ := alpha;
  let y₁_1 := x₁ + w_1;
  let x₁ := (mu, q, l);
  let x₁_1 := x₁.1;
  let x₁ := x₁.2;
  let x₁ := x₁.2;
  let x := sumPoints.revDeriv ((y₁_1, x₁_1), w, x₁) x;
  let w_2 := x.1;
  let dF_2 := x.2;
  let y₁ := y₁ + w_2;
  let y₁_2 := ↑n;
  let x₁ := alpha;
  let y₁_3 := x₁.logSumExp;
  let y₁_4 := y₁_2 * y₁_3;
  let y₁ := y₁ - y₁_4;
  let x₁_2 := (mu, q, l);
  let x₁_3 := x₁_2.2;
  let x₁_4 := x₁_3.2;
  let x := logWishartPrior.revDerivUpdate m gamma w_1 w x₁_4;
  let w := x.1;
  let dF_3 := x.2;
  let y₁ := y₁ + w;
  (y₁, fun dy =>
    let dy_1 := -dy;
    let dy₁ := y₁_2 * dy_1;
    let dz := dy₁ • x₁.softmax;
    let da := dF_3 dy (0, 0, 0);
    let dx₁₂₂ := da.1;
    let dx₂₁ := da.2.1;
    let dx₂₂₂₂₂ := da.2.2;
    let da := dF_2 dy;
    let dy := da.1;
    let dy_2 := dy.1;
    let dz_1 := dy.2;
    let dz_2 := da.2;
    let dy := dz_2.1;
    let dz_3 := dz_2.2;
    let dx₂₂₁ := dz + dy_2;
    let dx₁₂ := dx₁₂₂ + dy_2;
    let dx₂₁ := dx₂₁ + dy;
    let dx₂₂₂₂₂ := dx₂₂₂₂₂ + dz_3;
    let dx₂₂₂₁ := dF_1 dx₁₂ 0;
    have dx₂₂₁_1 := dF dx₂₁ dx₂₂₂₁;
    (dx₂₂₁, dz_1, dx₂₂₁_1, dx₂₂₂₂₂))
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print objectiveLoops.revDeriv

end NumLeanADGradBench.Gmm


/-! ## `lstm` -/

namespace NumLeanADGradBench.Lstm

-- The synthesized step: `simp only [stepBody, runLayers]` inlines `let r`, so the layer loop
-- appears under `r.1` and `r.2`; the engine let-binds the shared loop (E16) and its pullback `df`
-- runs once per step, on the cotangent `(db, dz)` of both uses; `inScale` (one argument, at the
-- chain `P.2`) accumulates into `E`'s cotangent in place through `inScale.revDerivUpdate` (E17).
/--
info: @[irreducible] def NumLeanADGradBench.Lstm.stepBody.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {l b c : ℕ} →
      (R^[l, 2, 4, b] × R^[3, b]) × R × R^[l, 2, b] →
        R^[c + 1, b] → Fin c → (R × R^[l, 2, b]) × (R × R^[l, 2, b] → (R^[l, 2, 4, b] × R^[3, b]) × R × R^[l, 2, b]) :=
fun {R Rs} [RealModelOps R Rs] {l b c} Ps seq t =>
  let y₁ := Ps.1;
  let x₁ := y₁.2;
  let x := inScale.revDerivUpdate x₁ ⊞ j => seq[(t.castSucc, j)];
  let w := x.1;
  let dF := x.2;
  let y₁ := Ps.2;
  let x₁ := y₁.2;
  let x :=
    forAllInAcc (0...l) ((w, x₁), fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x₁ := Ps.1;
      let x₁ := x₁.1;
      let x := layerBody.revDerivUpdate x₁ a (finOfMem i h);
      let w := x.1;
      let dF := x.2;
      (w, fun da dx =>
        let dv₁ := dx.1.1.1;
        have dx₁₁₁₂ := dx.1.1.2;
        have dx₁₁₂ := dx.1.2;
        have dx₁₂ := dx.2;
        let da := dF da (dv₁, 0);
        have dx₁₁₁₁ := da.1;
        have dx₂ := da.2;
        have x := df dx₂ (((dx₁₁₁₁, dx₁₁₁₂), dx₁₁₂), dx₁₂);
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let x₁ := a.1;
  let x₁_1 := a.2;
  let df := x.2;
  let x₁_2 := Ps.1;
  let x₁_3 := x₁_2.2;
  let x := outAffine.revDerivUpdate x₁_3 x₁;
  let w := x.1;
  let dF_1 := x.2;
  let x₁ := Ps.2;
  let x₁ := x₁.1;
  let x := stepLoss.revDerivUpdate w ⊞ j => seq[(t.succ, j)];
  let w := x.1;
  let dF_2 := x.2;
  let y₁ := x₁ - w;
  ((y₁, x₁_1), fun dy =>
    let dy_1 := dy.1;
    let dz := dy.2;
    let dz_1 := -dy_1;
    let dx₁ := dF_2 dz_1 0;
    let da := dF_1 dx₁ (0, 0);
    let dx₁₁ := da.2;
    let dx₂₁₂ := da.1;
    let x := df (dx₁₁, dz) (((0, dx₂₁₂), dy_1, 0), 0);
    let da := x.1;
    let dx := x.2;
    let dx' := dx.1;
    let dxy := dx'.1;
    let dx₁₁ := dxy.1;
    let dv := dxy.2;
    let dx₂ := dx'.2;
    let dx' := dx₂.1;
    let dy' := dx₂.2;
    let dy'_1 := dx.2;
    let dx₂ := dy'_1 + da;
    let dy := dx₂.1;
    let dz := dx₂.2;
    let dx₁₂ := dF dy dv;
    let dx₂₂ := dy' + dz;
    ((dx₁₁, dx₁₂), dx', dx₂₂))
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print stepBody.revDeriv

-- The synthesized program: the step loop calls `stepBody.revDerivUpdate` once per step (`((W, E), s)`
-- is the loop's packed variable, so the pullback accumulates in place).
/--
info: @[irreducible] def NumLeanADGradBench.Lstm.objective.revDeriv : {R Rs : Type} →
  [inst : RealModelOps R Rs] →
    {l b c : ℕ} → R^[l, 2, 4, b] → R^[3, b] → R^[l, 2, b] → R^[c + 1, b] → R × (R → R^[l, 2, 4, b] × R^[3, b]) :=
fun {R Rs} [RealModelOps R Rs] {l b c} W E state0 seq =>
  let x :=
    forAllInAcc (0...c) ((0, state0), fun da dx => (da, dx)) fun adf i h =>
      let a := adf.1;
      let df := adf.2;
      let x := stepBody.revDerivUpdate ((W, E), a) seq (finOfMem i h);
      let w := x.1;
      let dF := x.2;
      (w, fun da dx =>
        let dx := dF da (dx, 0);
        have dx_1 := dx.1;
        have da := dx.2;
        have x := df da dx_1;
        have da := x.1;
        have dx := x.2;
        (da, dx));
  let a := x.1;
  let y₁ := a.1;
  let df := x.2;
  let y₁ := y₁ / ↑(b * c);
  (y₁, fun dy =>
    let dx := dy * (1 / ↑(b * c));
    let x := df (dx, 0) 0;
    have dx := x.2;
    dx)
-/
#guard_msgs in
set_option pp.deepTerms true in
set_option pp.maxSteps 100000 in
#print objective.revDeriv

end NumLeanADGradBench.Lstm


/-! ## `ht` -/

namespace NumLeanADGradBench.Ht

-- The rule takes the two hypotheses; the program `angleAxisToRotationMatrix.fwdDeriv` does not.
/--
info: @angleAxisToRotationMatrix.arg_aa.HasFwdFDeriv_rule : ∀ {R Rs : Type} [inst : RealModelOps R Rs] [inst_1 : ToReal R]
  [inst_2 : LawfulROps R] [inst_3 : LawfulTensorRingOps Rs R] [LawfulTensorKernelOps Rs R],
  (∀ (aa : R^[3]), ¬ROps.sqrt (aa.dot aa) < 1e-4) →
    (∀ (aa : R^[3]), 0 < aa.dot aa) →
      ∀ {V : Type} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace R V] (f : V → R^[3])
        {f' : V → V → R^[3] × R^[3]},
        HasFwdFDeriv R f f' →
          HasFwdFDeriv R (fun v => angleAxisToRotationMatrix (f v)) fun v dv =>
            let x := f' v dv;
            let a := x.1;
            let da := x.2;
            angleAxisToRotationMatrix.fwdDeriv a da
-/
#guard_msgs in
#check @angleAxisToRotationMatrix.arg_aa.HasFwdFDeriv_rule

end NumLeanADGradBench.Ht
