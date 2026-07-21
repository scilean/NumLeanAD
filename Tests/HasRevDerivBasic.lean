import NumLeanAD.AD.HasRevDeriv

namespace NumLean

open FiberedAddTorsor

variable
  {𝕜 TX TY X Y : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup TX] [NormedSpace 𝕜 TX] [AdjointSpace 𝕜 TX] [CompleteSpace TX]
  [NormedAddCommGroup TY] [NormedSpace 𝕜 TY] [AdjointSpace 𝕜 TY] [CompleteSpace TY]
  [TopologicalSpace X] [TopologicalSpace Y]
  [FiberedAddTorsor TX X] [FiberedAddTorsor TY Y]

example {f : X → Y} {x : X} {f' : TX →L[𝕜] TY} (hf : HasTDerivAt f f' x) :
    HasRevDeriv 𝕜 f x (f x, fun dy dx => dx + _root_.adjoint 𝕜 f' dy) := by
  constructor
  exact ⟨f', hf, rfl⟩

section RealRules

example (x : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => x) x (x, fun dx dx' => dx' + dx) :=
  hasRevDeriv_id x

example (x y : ℝ) :
    HasRevDeriv ℝ (fun _ : ℝ => y) x (y, fun _ dx => dx) :=
  hasRevDeriv_const x y

example (x : ℝ × ℝ) :
    HasRevDeriv ℝ (Prod.fst : ℝ × ℝ → ℝ) x
      (x.1, fun dx dxy => dxy + (dx, 0)) :=
  hasRevDeriv_fst x

example (x : ℝ × ℝ) :
    HasRevDeriv ℝ (Prod.snd : ℝ × ℝ → ℝ) x
      (x.2, fun dy dxy => dxy + (0, dy)) :=
  hasRevDeriv_snd x

example (x : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => x + x) x
      (x + x, fun dy dx => dx + dy + dy) := by
  simpa [add_assoc] using
    hasRevDeriv_add (hasRevDeriv_id (𝕜 := ℝ) x) (hasRevDeriv_id (𝕜 := ℝ) x)

example (x : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => (x, x)) x
      ((x, x), fun dxy dx => dx + dxy.1 + dxy.2) := by
  simpa [add_assoc] using
    hasRevDeriv_prod (hasRevDeriv_id (𝕜 := ℝ) x) (hasRevDeriv_id (𝕜 := ℝ) x)

example (x : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => x) x (x, fun dy dx => dx + dy) := by
  simpa using hasRevDeriv_comp
    (hasRevDeriv_id (𝕜 := ℝ) x) (hasRevDeriv_id (𝕜 := ℝ) x)

example (x : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => x - x) x
      (x - x, fun dy dx => dx + dy - dy) := by
  simpa using
    hasRevDeriv_sub (hasRevDeriv_id (𝕜 := ℝ) x) (hasRevDeriv_id (𝕜 := ℝ) x)

example (x : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => -x) x
      (-x, fun dy dx => dx - dy) := by
  simpa using hasRevDeriv_neg (hasRevDeriv_id (𝕜 := ℝ) x)

example (x c : ℝ) :
    HasRevDeriv ℝ (fun x : ℝ => c * x) x
      (c * x, fun dy dx => dx + c * dy) := by
  simpa [smul_eq_mul] using
    hasRevDeriv_const_smul (hasRevDeriv_id (𝕜 := ℝ) x) c

end RealRules

end NumLean
