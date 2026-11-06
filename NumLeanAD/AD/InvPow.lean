module

public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The rules of `x⁻¹` and `x ^ n`

The division rules' outputs contain `(z ^ 2)⁻¹`, so a second derivative meets these two.
-/

@[expose] public section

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

variable [AdjointSpace K X]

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

end NumLeanAD
