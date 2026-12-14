/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasRevFDeriv.Lambda
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The arithmetic rules of reverse mode

`+`, `-`, negation, `•`, `*`, `/`, `x⁻¹`, `x ^ n` and `Real.exp`, `Real.sin`, `Real.cos`, for both
relations. The division rules' outputs contain `(z ^ 2)⁻¹`, so a second derivative meets `⁻¹` and
`^`.
-/

@[expose] public section

open NumLeanAD ComplexConjugate
open NumLean (AdjointSpace HasAdjoint hasAdjoint_id)

open ComplexConjugate

set_option linter.unusedVariables false

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace K Y] [Inner K Y] [AdjointSpace K Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace K Z] [Inner K Z] [AdjointSpace K Z]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace K W] [Inner K W] [AdjointSpace K W]

/-- The adjoint of `dx ↦ dx * c` on `ℝ` (the derivative map of a real function) is `dy ↦ dy * c`. -/
theorem hasAdjoint_mul_right (c : ℝ) :
    HasAdjoint ℝ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c) (fun dy => dy * c) := by
  constructor
  intro dx dy
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasRevFDeriv_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun x => f x + g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y + z, fun dy =>
                  let dx := df dy
                  let dx := dg dy dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x + dg x, fun x => (hfd x).add (hgd x), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.add (hfa x) (hga x)) ?_
    funext dy
    simp only [hgu]

@[data_synth]
theorem HAdd.hAdd.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x + g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y + z, fun dy dx =>
                  let dx := df dy dx
                  let dx := dg dy dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x + dg x, fun x => (hfd x).add (hgd x), fun x => df' x + dg' x,
    fun x => HasAdjoint.add (hfa x) (hga x), fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfu, hgu, add_apply, add_assoc]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasRevFDeriv_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDeriv K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDeriv K (fun x => f x - g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y - z, fun dy =>
                  let dx := df dy
                  let dx := dg (-dy) dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x - dg x, fun x => (hfd x).sub (hgd x), fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.sub (hfa x) (hga x)) ?_
    funext dy
    simp only [hgu, map_neg, sub_eq_add_neg]

@[data_synth]
theorem HSub.hSub.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x - g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y - z, fun dy dx =>
                  let dx := df dy dx
                  let dx := dg (-dy) dx
                  dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  refine ⟨fun x => ?_, fun x => df x - dg x, fun x => (hfd x).sub (hgd x), fun x => df' x - dg' x,
    fun x => HasAdjoint.sub (hfa x) (hga x), fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfu, hgu, add_apply, neg_apply, map_neg,
      sub_eq_add_neg, add_assoc]

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDeriv_rule
    (f : X → Y) (f')
    (hf : HasRevFDeriv K f f') :
    HasRevFDeriv K (fun x => -f x)
      (fun x =>
        let' (y,df) := f' x
        (-y, fun dy =>
          let dx := df (-dy)
          dx)) := by
  obtain ⟨hfv, df, hfd, hfa⟩ := hf
  refine ⟨fun x => ?_, fun x => -df x, fun x => (hfd x).neg, fun x => ?_⟩
  · simp only [hfv]
  · refine HasAdjoint.congr_adj _ _ _ (HasAdjoint.neg (hfa x)) ?_
    funext dy
    simp only [(hfa x).map_neg]

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDerivUpdate_rule
    (f : X → Y) (f')
    (hf : HasRevFDerivUpdate K f f') :
    HasRevFDerivUpdate K (fun x => -f x)
      (fun x =>
        let' (y,df) := f' x
        (-y, fun dy dx =>
          let dx := df (-dy) dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  refine ⟨fun x => ?_, fun x => -df x, fun x => (hfd x).neg, fun x => -df' x,
    fun x => HasAdjoint.neg (hfa x), fun x dy dx => ?_⟩
  · simp only [hfv]
  · simp only [hfu, neg_apply, map_neg]

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDeriv_simple_rule :
    HasRevFDeriv K (fun x : X => -x)
      (fun x =>
        let x := -x
        (x, fun dy => let dy := -dy; dy)) :=
  ⟨fun _ => rfl, fun _ => -ContinuousLinearMap.id K X, fun x => (hasFDerivAt_id x).neg,
    fun _ => HasAdjoint.neg hasAdjoint_id⟩

@[data_synth]
theorem Neg.neg.arg_a0.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate K (fun x : X => -x)
      (fun x =>
        let x := -x
        (x, fun dy dx => let dx := dx - dy; dx)) :=
  ⟨fun _ => rfl, fun _ => -ContinuousLinearMap.id K X, fun x => (hasFDerivAt_id x).neg,
    fun _ => -ContinuousLinearMap.id K X, fun _ => HasAdjoint.neg hasAdjoint_id,
    fun _ dy dx => sub_eq_add_neg dx dy⟩

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasRevFDeriv_rule
    (f : X → K) (g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => f x • g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y • z, fun dy : Y =>
          let ds := ⟪z, dy⟫[K]
          let dx := dg (conj y•dy)
          let dx := df ds dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun x => ?_, fun x => f x • dg x + (df x).smulRight (g x), fun x => (hfd x).smul (hgd x),
    fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_right (g x) (hfa x))) ?_
    funext dy
    simp only [hfv, hgv, hfu, (hga x).map_smul, AdjointSpace.inner_conj_symm]

@[data_synth]
theorem HSMul.hSMul.arg_a0a1.HasRevFDerivUpdate_rule
    (f : X → K) (g : X → Y) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x • g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y • z, fun dy dx =>
          let ds := ⟪z, dy⟫[K]
          let dx := dg (conj y•dy) dx
          let dx := df ds dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ x, HasAdjoint K (f x • dg x + (df x).smulRight (g x))
      (fun dy => conj (f x) • dg' x dy + df' x (conj ⟪dy, g x⟫[K])) := fun x =>
    HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_right (g x) (hfa x))
  refine ⟨fun x => ?_, fun x => f x • dg x + (df x).smulRight (g x), fun x => (hfd x).smul (hgd x),
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, map_smul, AdjointSpace.inner_conj_symm, add_assoc]

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDeriv_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') :
    HasRevFDeriv K (fun x => f x * g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y * z, fun dy =>
          let dy₁ := (conj y) • dy
          let dy₂ := (conj z) • dy
          let dx := dg dy₁
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  refine ⟨fun x => ?_, fun x => f x • dg x + g x • df x, fun x => (hfd x).mul (hgd x),
    fun x => ?_⟩
  · simp only [hfv, hgv]
  · refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_left (g x) (hfa x))) ?_
    funext dy
    simp only [hfv, hgv, hfu, (hga x).map_smul, map_smul]

@[data_synth]
theorem HMul.hMul.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') :
    HasRevFDerivUpdate K (fun x => f x * g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y * z, fun dy dx =>
          let dy₁ := (conj y) • dy
          let dy₂ := (conj z) • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have h : ∀ x, HasAdjoint K (f x • dg x + g x • df x)
      (fun dy => conj (f x) • dg' x dy + conj (g x) • df' x dy) := fun x =>
    HasAdjoint.add (HasAdjoint.smul_left (f x) (hga x)) (HasAdjoint.smul_left (g x) (hfa x))
  refine ⟨fun x => ?_, fun x => f x • dg x + g x • df x, fun x => (hfd x).mul (hgd x),
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, map_smul, add_assoc]

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasRevFDeriv_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDeriv K g g') (hg' : ∀ x, g x ≠ 0) :
    HasRevFDeriv K (fun x => f x / g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y / z, fun dy =>
          let s := ((conj z)^2)⁻¹
          let dy₁ := -s * (conj y) • dy
          let dy₂ := s * (conj z) • dy
          let dx := dg dy₁
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, hga⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  refine ⟨fun x => ?_,
    fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x,
    fun x => ?_, fun x => ?_⟩
  · simp only [hfv, hgv]
  · rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · have hz : conj (g x) ≠ 0 := (map_ne_zero _).mpr (hg' x)
    refine HasAdjoint.congr_adj _ _ _
      (HasAdjoint.add (HasAdjoint.smul_left (f x) (HasAdjoint.smul_right (-(g x ^ 2)⁻¹) (hga x)))
        (HasAdjoint.smul_left (g x)⁻¹ (hfa x))) ?_
    funext dy
    simp only [hfv, hgv, hfu, ← (hga x).map_smul, ← map_smul (df' x), smul_eq_mul,
      RCLike.inner_apply, map_mul, map_neg, map_inv₀, map_pow, RCLike.conj_conj]
    congr 1
    · field_simp
    · congr 1
      field_simp

@[data_synth]
theorem HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule
    (f g : X → K) (f' g')
    (hf : HasRevFDerivUpdate K f f') (hg : HasRevFDerivUpdate K g g') (hg' : ∀ x, g x ≠ 0) :
    HasRevFDerivUpdate K (fun x => f x / g x)
      (fun x =>
        let' (y,df) := f' x
        let' (z,dg) := g' x
        (y / z, fun dy dx =>
          let s := ((conj z)^2)⁻¹
          let dy₁ := -s * (conj y) • dy
          let dy₂ := s * (conj z) • dy
          let dx := dg dy₁ dx
          let dx := df dy₂ dx
          dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  obtain ⟨hgv, dg, hgd, dg', hga, hgu⟩ := hg
  have e : (fun x => f x / g x) = f * fun x => (g x)⁻¹ := funext fun x => div_eq_mul_inv _ _
  have h : ∀ x, HasAdjoint K
      (f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
        + (g x)⁻¹ • df x)
      (fun dy => conj (f x) • dg' x (conj ⟪dy, -(g x ^ 2)⁻¹⟫[K]) + conj (g x)⁻¹ • df' x dy) :=
    fun x => HasAdjoint.add
      (HasAdjoint.smul_left (f x) (HasAdjoint.smul_right (-(g x ^ 2)⁻¹) (hga x)))
      (HasAdjoint.smul_left (g x)⁻¹ (hfa x))
  refine ⟨fun x => ?_,
    fun x => f x • ((ContinuousLinearMap.smulRight (1 : K →L[K] K) (-(g x ^ 2)⁻¹)).comp (dg x))
      + (g x)⁻¹ • df x,
    fun x => ?_, fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv, hgv]
  · rw [e]
    exact (hfd x).mul ((hasFDerivAt_inv (hg' x)).comp x (hgd x))
  · have hz : conj (g x) ≠ 0 := (map_ne_zero _).mpr (hg' x)
    simp only [hfv, hgv, hfu, hgu, HasAdjoint.clm_apply, ← map_smul (dg' x), ← map_smul (df' x),
      smul_eq_mul, RCLike.inner_apply, map_mul, map_neg, map_inv₀, map_pow, RCLike.conj_conj,
      add_assoc]
    congr 2
    · congr 1
      field_simp
    · congr 1
      field_simp

@[data_synth]
theorem Real.exp.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.exp x)
      (fun x => let y := Real.exp x; (y, fun dy => dy * y)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x),
    fun x => (Real.hasDerivAt_exp x).hasFDerivAt, fun x => hasAdjoint_mul_right (Real.exp x)⟩

@[data_synth]
theorem Real.exp.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.exp x)
      (fun x => let y := Real.exp x; (y, fun dy dx => dx + dy * y)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x),
    fun x => (Real.hasDerivAt_exp x).hasFDerivAt,
    fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x),
    fun x => hasAdjoint_mul_right (Real.exp x), fun _ _ _ => rfl⟩

@[data_synth]
theorem Real.sin.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.sin x)
      (fun x => (Real.sin x, fun dy => dy * Real.cos x)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x),
    fun x => (Real.hasDerivAt_sin x).hasFDerivAt, fun x => hasAdjoint_mul_right (Real.cos x)⟩

@[data_synth]
theorem Real.sin.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.sin x)
      (fun x => (Real.sin x, fun dy dx => dx + dy * Real.cos x)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x),
    fun x => (Real.hasDerivAt_sin x).hasFDerivAt,
    fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos x),
    fun x => hasAdjoint_mul_right (Real.cos x), fun _ _ _ => rfl⟩

@[data_synth]
theorem Real.cos.arg_x.HasRevFDeriv_simple_rule :
    HasRevFDeriv ℝ (fun x : ℝ => Real.cos x)
      (fun x => (Real.cos x, fun dy => -(dy * Real.sin x))) := by
  refine ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x),
    fun x => (Real.hasDerivAt_cos x).hasFDerivAt, fun x => ?_⟩
  refine HasAdjoint.congr_adj _ _ _ (hasAdjoint_mul_right (-Real.sin x)) ?_
  funext dy
  simp only [mul_neg]

@[data_synth]
theorem Real.cos.arg_x.HasRevFDerivUpdate_simple_rule :
    HasRevFDerivUpdate ℝ (fun x : ℝ => Real.cos x)
      (fun x => (Real.cos x, fun dy dx => dx - dy * Real.sin x)) :=
  ⟨fun _ => rfl, fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x),
    fun x => (Real.hasDerivAt_cos x).hasFDerivAt,
    fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-Real.sin x),
    fun x => hasAdjoint_mul_right (-Real.sin x),
    fun _ dy dx => by simp only [ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, mul_neg, sub_eq_add_neg]⟩

namespace NumLeanAD

open scoped ComplexConjugate

variable {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]

@[data_synth]
theorem Inv.inv.arg_a0.HasRevFDerivUpdate_rule (g : X → K) {g'} (hg : HasRevFDerivUpdate K g g')
    (hg' : ∀ x, g x ≠ 0) :
    HasRevFDerivUpdate K (fun x => (g x)⁻¹)
      (fun x =>
        let' (z, dg) := g' x
        (z⁻¹, fun dy dx =>
          let dz := -((conj z) ^ 2)⁻¹ * dy
          dg dz dx)) := by
  have h := HDiv.hDiv.arg_a0a1.HasRevFDerivUpdate_rule (K := K) (fun _ : X => (1 : K)) g
    (fun _ => (1, fun _ dx => dx)) g' HasRevFDerivUpdate.const_rule hg hg'
  simpa only [one_div, map_one, smul_eq_mul, mul_one, one_mul] using h

@[data_synth]
theorem HPow.hPow.arg_a0.HasRevFDerivUpdate_rule (f : X → K) {f'} (n : ℕ)
    (hf : HasRevFDerivUpdate K f f') :
    HasRevFDerivUpdate K (fun x => f x ^ n)
      (fun x =>
        let' (y, df) := f' x
        (y ^ n, fun dy dx =>
          let dz := conj ((n : K) * y ^ (n - 1)) * dy
          df dz dx)) := by
  obtain ⟨hfv, df, hfd, df', hfa, hfu⟩ := hf
  have h : ∀ x, HasAdjoint K (((n : K) * f x ^ (n - 1)) • df x)
      (fun dy => conj ((n : K) * f x ^ (n - 1)) • df' x dy) :=
    fun x => HasAdjoint.smul_left _ (hfa x)
  refine ⟨fun x => ?_, fun x => ((n : K) * f x ^ (n - 1)) • df x, fun x => ?_,
    fun x => (h x).clm, fun x => h x, fun x dy dx => ?_⟩
  · simp only [hfv]
  · simpa [nsmul_eq_mul, smul_smul, mul_comm] using (hfd x).pow n
  · simp only [hfv, hfu, HasAdjoint.clm_apply, ← map_smul (df' x), smul_eq_mul]

/-- The square: `2 * y` in place of the general rule's `↑2 * y ^ (2 - 1)`. -/
@[data_synth 1100]
theorem HPow.hPow.arg_a0.HasRevFDerivUpdate_sq_rule (f : X → K) {f'} (hf : HasRevFDerivUpdate K f f') :
    HasRevFDerivUpdate K (fun x => f x ^ 2)
      (fun x =>
        let' (y, df) := f' x
        (y ^ 2, fun dy dx =>
          let dz := conj (2 * y) * dy
          df dz dx)) := by
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
    HPow.hPow.arg_a0.HasRevFDerivUpdate_rule f 2 hf

end NumLeanAD
