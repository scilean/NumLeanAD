/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasFwdFDeriv.Lambda
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The arithmetic rules of forward mode

`+`, `-`, negation, `•`, `*`, `/`, `x⁻¹`, `x ^ n` and `Real.exp`, `Real.sin`, `Real.cos`.
-/

@[expose] public section

open NumLeanAD

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → Y} {g : X → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x + g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y + z, dy + dz)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => df x + dg x)
  · intro x
    exact (hfd x).add (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → Y} {g : X → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x - g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y - z, dy - dz)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => df x - dg x)
  · intro x
    exact (hfd x).sub (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', sub_apply]

@[data_synth]
theorem Neg.neg.arg_a0.HasFwdFDeriv_comp_rule
    {f : X → Y} {f'}
    (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K
      (fun x => - f x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (- y, - dy)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => -df x)
  · intro x
    exact (hfd x).neg
  · intro x dx
    simp only [hfv, ← hfd', neg_apply]

@[data_synth]
theorem Neg.neg.arg_a0.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv K
      (fun x : X => - x)
      (fun x dx => (- x, - dx)) := by
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun _ => -ContinuousLinearMap.id K X)
  · intro x
    exact (hasFDerivAt_id x).neg
  · intro x dx
    rfl

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasFwdFDeriv_comp_rule
    {f : X → K} {g : X → Y} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x • g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y • z, y • dz + dy • z)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => f x • dg x + (df x).smulRight (g x))
  · intro x
    exact (hfd x).smul (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasFwdFDeriv_comp_rule
    {f g : X → K} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g') :
    HasFwdFDeriv K
      (fun x => f x * g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y * z, y * dz + z * dy)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => f x • dg x + g x • df x)
  · intro x
    exact (hfd x).mul (hgd x)
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply,
      smul_apply, smul_eq_mul]

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule
    {f g : X → K} {f' g'}
    (hf : HasFwdFDeriv K f f') (hg : HasFwdFDeriv K g g')
    (hg' : ∀ x, g x ≠ 0) :
    HasFwdFDeriv K
      (fun x => f x / g x)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        let' (z, dz) := g' x dx;
        (y / z, (z * dy - y * dz) / z^2)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  obtain ⟨hgv, dg, hgd, hgd'⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x)
  · intro x
    rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · intro x dx
    simp only [hfv, hgv, ← hfd', ← hgd', add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    refine Prod.ext rfl ?_
    have hz := hg' x
    field_simp
    ring

@[data_synth]
theorem HDiv.hDiv.arg_a0.HasFwdFDeriv_comp_rule
    {f : X → K} (c : K) {f'}
    (hf : HasFwdFDeriv K f f')  :
    HasFwdFDeriv K
      (fun x => f x / c)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (y / c, dy / c)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  have e : (fun x => f x / c) = fun x => f x * c⁻¹ := funext fun x => div_eq_mul_inv _ _
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => c⁻¹ • df x)
  · intro x
    rw [e]
    exact (hfd x).mul_const c⁻¹
  · intro x dx
    simp only [hfv, ← hfd', smul_apply, smul_eq_mul, div_eq_inv_mul]

@[data_synth]
theorem Real.exp.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.exp x) (fun x dx => let y := Real.exp x; (y, dx * y)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
  · intro x
    exact (Real.hasDerivAt_exp x).hasFDerivAt
  · intro x dx
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]

@[data_synth]
theorem Real.sin.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.sin x) (fun x dx => (Real.sin x, dx * Real.cos x)) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x))
  · intro x
    exact (Real.hasDerivAt_sin x).hasFDerivAt
  · intro x dx
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]

@[data_synth]
theorem Real.cos.arg_x.HasFwdFDeriv_simple_rule :
    HasFwdFDeriv ℝ (fun x : ℝ => Real.cos x) (fun x dx => (Real.cos x, -(dx * Real.sin x))) := by
  apply hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x))
  · intro x
    exact (Real.hasDerivAt_cos x).hasFDerivAt
  · intro x dx
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      mul_neg]

namespace NumLeanAD

open scoped ComplexConjugate

variable {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]

@[data_synth]
theorem Inv.inv.arg_a0.HasFwdFDeriv_rule {g : X → K} {g'} (hg : HasFwdFDeriv K g g')
    (hg' : ∀ x, g x ≠ 0) :
    HasFwdFDeriv K (fun x => (g x)⁻¹)
      (fun x dx =>
        let' (z, dz) := g' x dx;
        (z⁻¹, -dz / z ^ 2)) := by
  have h := HDiv.hDiv.arg_a0a1.HasFwdFDeriv_comp_rule (K := K) (f := fun _ : X => (1 : K)) (g := g)
    (f' := fun _ _ => (1, 0)) (g' := g')
    (hasFwdFDeriv_from_hasFDerivAt (df := fun _ => 0) (fun x => hasFDerivAt_const 1 x)
      (fun _ _ => by simp)) hg hg'
  simpa only [one_div, mul_zero, one_mul, zero_sub] using h

@[data_synth]
theorem HPow.hPow.arg_a0.HasFwdFDeriv_rule {f : X → K} {f'} (n : ℕ) (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K (fun x => f x ^ n)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (y ^ n, (n : K) * y ^ (n - 1) * dy)) := by
  obtain ⟨hfv, df, hfd, hfd'⟩ := hf
  apply hasFwdFDeriv_from_hasFDerivAt (df := fun x => ((n : K) * f x ^ (n - 1)) • df x)
  · intro x
    simpa [nsmul_eq_mul, smul_smul, mul_comm] using (hfd x).pow n
  · intro x dx
    simp only [hfv, ← hfd', smul_apply, smul_eq_mul]

/-- The square: `2 * y` in place of the general rule's `↑2 * y ^ (2 - 1)`. -/
@[data_synth 1100]
theorem HPow.hPow.arg_a0.HasFwdFDeriv_sq_rule {f : X → K} {f'} (hf : HasFwdFDeriv K f f') :
    HasFwdFDeriv K (fun x => f x ^ 2)
      (fun x dx =>
        let' (y, dy) := f' x dx;
        (y ^ 2, 2 * y * dy)) := by
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using HPow.hPow.arg_a0.HasFwdFDeriv_rule 2 hf

end NumLeanAD
