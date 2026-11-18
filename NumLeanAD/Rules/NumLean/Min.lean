module

public import NumLeanAD.Rules.NumLean.Scalar
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The minimum of finitely many values, and its derivative at a unique minimizer

`minOver k g` is the minimum of `g 0, …, g k` (a fold of `ROps.min`), `argminOver k g` the first
index where it is attained (a fold keeping the best index on a strict `<`). NumLean has neither
(`ai/notes/numlean_gaps.md`, G2); they live here until it does.

`min` is not differentiable at a tie, so its rule carries the hypothesis that the minimizer is
unique, `IsUniqueArgmin k g`: every other entry is strictly larger than the one `argminOver`
selects. Under it the minimizer stays the same near the point (the strict inequalities persist by
continuity), so `x ↦ minOver k (f x)` is locally `x ↦ f x i` with `i = argminOver k (f x)`, and its
derivative is that entry's (`hasFDerivAt_minOver`). The rules select the entry on the primal values
and return its derivative:

```
fun x => let i := argminOver k (fun j => f x j); let' (y, df) := f' i x; (y, fun dy => df dy)
```

The hypothesis is stated for every point (`∀ x, IsUniqueArgmin k (fun j => f x j)`), as the
relations are global; a program supplies it with `(assuming := …)` (GradBench's `kmeans`, whose
reference makes the same assumption, tie-breaking aside).
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (ROps ToReal LawfulROps)
open NumLean.ToReal (toReal)

variable {R : Type} [ROps R]

/-- The minimum of `g 0, …, g k`. -/
@[inline] def minOver (k : Nat) (g : Fin (k + 1) → R) : R :=
  Fin.foldl k (fun m j => ROps.min m (g j.succ)) (g 0)

/-- The first index where `g` attains its minimum (a later entry replaces the best on a strict
`<` only). -/
@[inline] def argminOver (k : Nat) (g : Fin (k + 1) → R) : Fin (k + 1) :=
  (Fin.foldl k (fun (bm : Fin (k + 1) × R) j =>
    if g j.succ < bm.2 then (j.succ, g j.succ) else bm) (0, g 0)).1

/-- The minimizer of `g` is unique: every entry but `argminOver k g` is strictly larger. -/
def IsUniqueArgmin (k : Nat) (g : Fin (k + 1) → R) : Prop :=
  ∀ j, j ≠ argminOver k g → g (argminOver k g) < g j

variable [ToReal R] [LawfulROps R]

theorem min_eq_or (a b : R) : ROps.min a b = a ∨ ROps.min a b = b := by
  rcases min_choice (toReal a) (toReal b) with h | h
  · exact Or.inl (LawfulROps.toReal_injective (by rw [LawfulROps.toReal_min, h]))
  · exact Or.inr (LawfulROps.toReal_injective (by rw [LawfulROps.toReal_min, h]))

/-- A fold of `ROps.min` is below every entry and the initial value, and is one of them. -/
theorem foldl_min_spec (n : Nat) (h : Fin n → R) (init : R) :
    (∀ j, toReal (Fin.foldl n (fun m j => ROps.min m (h j)) init) ≤ toReal (h j)) ∧
    toReal (Fin.foldl n (fun m j => ROps.min m (h j)) init) ≤ toReal init ∧
    (Fin.foldl n (fun m j => ROps.min m (h j)) init = init ∨
      ∃ j, Fin.foldl n (fun m j => ROps.min m (h j)) init = h j) := by
  induction n with
  | zero => exact ⟨fun j => j.elim0, by rw [Fin.foldl_zero], Or.inl (Fin.foldl_zero ..)⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j => h j.castSucc)
    rw [Fin.foldl_succ_last]
    refine ⟨fun j => ?_, ?_, ?_⟩
    · rw [LawfulROps.toReal_min]
      cases j using Fin.lastCases with
      | last => exact min_le_right _ _
      | cast i => exact (min_le_left _ _).trans (h1 i)
    · rw [LawfulROps.toReal_min]
      exact (min_le_left _ _).trans h2
    · rcases min_eq_or (Fin.foldl n (fun m j => ROps.min m (h j.castSucc)) init) (h (Fin.last n))
        with e | e
      · rw [e]
        exact h3.imp_right fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩
      · exact Or.inr ⟨Fin.last n, e⟩

theorem toReal_minOver_le {k : Nat} (g : Fin (k + 1) → R) (j : Fin (k + 1)) :
    toReal (minOver k g) ≤ toReal (g j) := by
  obtain ⟨h1, h2, -⟩ := foldl_min_spec k (fun j => g j.succ) (g 0)
  cases j using Fin.cases with
  | zero => exact h2
  | succ i => exact h1 i

theorem minOver_mem {k : Nat} (g : Fin (k + 1) → R) : ∃ j, minOver k g = g j := by
  obtain ⟨-, -, h3⟩ := foldl_min_spec k (fun j => g j.succ) (g 0)
  rcases h3 with e | ⟨j, e⟩
  · exact ⟨0, e⟩
  · exact ⟨j.succ, e⟩

/-- The minimum is the value at an index where every other value is strictly larger. -/
theorem minOver_eq_of_lt {k : Nat} {g : Fin (k + 1) → R} {i : Fin (k + 1)}
    (h : ∀ j, j ≠ i → toReal (g i) < toReal (g j)) : minOver k g = g i := by
  obtain ⟨j, e⟩ := minOver_mem g
  by_cases hj : j = i
  · rw [e, hj]
  · have hle := toReal_minOver_le g i
    rw [e] at hle
    exact absurd (h j hj) (not_lt.2 hle)

/-- `a < b` at the scalar is `toReal a < toReal b` (`RCLike.lt_iff_re_im` at `rclikeOfOps R`, whose
order is the operations' order). -/
theorem toReal_lt_of_lt {a b : R} (h : a < b) : toReal a < toReal b := by
  letI := rclikeOfOps R
  have := ((RCLike.lt_iff_re_im (K := R)).mp h).1
  rwa [Scalar.re_eq_toReal, Scalar.re_eq_toReal] at this

theorem minOver_eq_of_isUniqueArgmin {k : Nat} {g : Fin (k + 1) → R} (hu : IsUniqueArgmin k g) :
    minOver k g = g (argminOver k g) :=
  minOver_eq_of_lt fun j hj => toReal_lt_of_lt (hu j hj)

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
/-- At a unique minimizer the minimum is locally the minimizing entry, so it has that entry's
derivative. -/
theorem hasFDerivAt_minOver {k : Nat} :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] {f : X → Fin (k + 1) → R} {df : Fin (k + 1) → X → X →L[R] R}
      (hf : ∀ j x, HasFDerivAt (fun x => f x j) (df j x) x)
      (hu : ∀ x, IsUniqueArgmin k (f x)) (x : X),
      HasFDerivAt (fun x => minOver k (f x)) (df (argminOver k (f x)) x) x := by
  letI := rclikeOfOps R
  intro _ f df hf hu x
  obtain ⟨i, hi⟩ : ∃ i, i = argminOver k (f x) := ⟨_, rfl⟩
  rw [← hi]
  have hui : ∀ j, j ≠ i → f x i < f x j := by
    subst hi
    exact hu x
  have hc : ∀ l, ContinuousAt (fun y => toReal (f y l)) x := fun l => by
    have := (RCLike.continuous_re (K := R)).continuousAt.comp (hf l x).continuousAt
    simpa only [Function.comp_def, Scalar.re_eq_toReal] using this
  have hev : ∀ᶠ y in nhds x, ∀ j, j ≠ i → toReal (f y i) < toReal (f y j) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact ((hc i).eventually_lt (hc j) (toReal_lt_of_lt (hui j hj))).mono fun _ h _ => h
  exact (hf i x).congr_of_eventuallyEq (hev.mono fun y h => minOver_eq_of_lt h)

/-! ### The rules -/

set_option linter.unusedVariables false in
@[data_synth]
theorem minOver.arg_g.HasFwdFDeriv_rule (k : Nat) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Fin (k + 1) → R) {f' : Fin (k + 1) → X → X → R × R}
      (hf : ∀ j, HasFwdFDeriv R (fun x => f x j) (f' j))
      (hu : ∀ x, IsUniqueArgmin k (fun j => f x j)),
    HasFwdFDeriv R (fun x => minOver k (fun j => f x j))
      (fun x dx =>
        let i := argminOver k (f x)
        let' (y, dy) := f' i x dx
        (y, dy)) := by
  letI := rclikeOfOps R
  intro _ f f' hf hu
  have hv : ∀ j x dx, (f' j x dx).1 = f x j := fun j => (hf j).val
  choose df hdf hdf' using fun j => (hf j).deriv
  refine hasFwdFDeriv_from_hasFDerivAt
    (df := fun x => df (argminOver k (fun j => f x j)) x)
    (fun x => hasFDerivAt_minOver (f := f) hdf hu x) (fun x dx => ?_)
  refine Prod.ext ?_ ?_
  · exact (hv _ x dx).trans (minOver_eq_of_isUniqueArgmin (hu x)).symm
  · exact (hdf' _ x dx).symm

set_option linter.unusedVariables false in
@[data_synth]
theorem minOver.arg_g.HasRevFDeriv_rule (k : Nat) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → Fin (k + 1) → R)
      {f' : Fin (k + 1) → X → R × (R → X)}
      (hf : ∀ j, HasRevFDeriv R (fun x => f x j) (f' j))
      (hu : ∀ x, IsUniqueArgmin k (fun j => f x j)),
    HasRevFDeriv R (fun x => minOver k (fun j => f x j))
      (fun x =>
        let i := argminOver k (f x)
        let' (y, df) := f' i x
        (y, fun dy => df dy)) := by
  letI := rclikeOfOps R
  intro _ _ f f' hf hu
  have hv : ∀ j x, (f' j x).1 = f x j := fun j => (hf j).val
  choose df hdf hda using fun j => (hf j).deriv
  exact ⟨fun x => (hv _ x).trans (minOver_eq_of_isUniqueArgmin (hu x)).symm,
    fun x => df (argminOver k (fun j => f x j)) x,
    fun x => hasFDerivAt_minOver (f := f) hdf hu x, fun x => hda _ x⟩

set_option linter.unusedVariables false in
@[data_synth]
theorem minOver.arg_g.HasRevFDerivUpdate_rule (k : Nat) :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → Fin (k + 1) → R)
      {f' : Fin (k + 1) → X → R × (R → X → X)}
      (hf : ∀ j, HasRevFDerivUpdate R (fun x => f x j) (f' j))
      (hu : ∀ x, IsUniqueArgmin k (fun j => f x j)),
    HasRevFDerivUpdate R (fun x => minOver k (fun j => f x j))
      (fun x =>
        let i := argminOver k (f x)
        let' (y, df) := f' i x
        (y, fun dy dx => df dy dx)) := by
  letI := rclikeOfOps R
  intro _ _ f f' hf hu
  have hv : ∀ j x, (f' j x).1 = f x j := fun j => (hf j).val
  choose df hdf df' hda hdu using fun j => (hf j).deriv
  exact ⟨fun x => (hv _ x).trans (minOver_eq_of_isUniqueArgmin (hu x)).symm,
    fun x => df (argminOver k (fun j => f x j)) x,
    fun x => hasFDerivAt_minOver (f := f) hdf hu x,
    fun x => df' (argminOver k (fun j => f x j)) x, fun x => hda _ x,
    fun x dy dx => hdu _ x dy dx⟩

end NumLeanAD
