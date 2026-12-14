/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Basic
public import NumLeanAD.Rules.NumLean.SimpAttr
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The derivative rules of `for_all_fast`

`for_all_fast i in xs do …` (`NumLean/Meta/ForAll/Notation.lean`) is a `do` element of a pure `Id`
block; it elaborates to `bind (ForAllIn'.forAllIn' xs init (fun i h acc => Id.run (…; pure acc')))
(fun acc => …)`, the loop's mutable variables packed in the state (`MProd` for several). Over a
native range `Std.Rco α` (`Nat`, `USize`, …: `RcoNativeStep α`, `Interfaces/Fold/RcoNative.lean`)
the state of one variable runs `foldRcoNativeLoop`, the base loop, through
`instForAllIn'RcoNative`.

The body of `forAllIn'` takes the index, the membership proof and then the accumulator,
`fun i h acc => …`; the engine's packed slot (`Rule.slotPacked`, the shape of the `Fin.foldl`
rules) takes the accumulator first, `fun acc is => f x acc is`, so a rule stated on `forAllIn'`
compiles to no rule (`docs/design/engine-limits.md`, E12). `forAllInAcc xs init (fun acc i h => …)` is the same loop
with the accumulator first, and the rules are stated on it; `@[for_all_simp]` brings a
`for_all_fast` block to that shape: the `Id` wrappers (`Id.run`, `bind`, `pure`), `forAllIn'` as
`forAllInAcc` (`rfl`) and a `Nat`-indexed read `x[i]` on `R^[n]` as the `Fin n` read it is
(`rfl`, the `UntypedIndex` instance). The three rules have the shape of
`Fin.foldl.arg_initf.*_rule` (`NumLeanAD/AD/HasFwdFDeriv.lean`, `HasRevFDeriv.lean`) with the
membership proof `h` a binder of the premise beside the index, `∀ i h, R K (fun xa : X × A => f
xa.1 xa.2 i h) (f' i h)`, and the same output: the closure-form tape, one closure per iteration,
in a `forAllInAcc` loop of the same range. The engine compiles the slot under the `Prop` binder
`h` as it does the `dite` rules' (`Rules/Ite.lean`).

Proof route: `forAllInAcc_eq_fin_foldl` reduces the loop to `Fin.foldl` over the positions of the
range's enumeration `rcoNativeEntries xs` (NumLean's `foldRcoNativeLoop_eq_foldl`, the base loop
as `List.foldl` over `rcoNativeEntriesFrom`; then `List.foldl_eq_fin_foldl`, Batteries'
`Fin.foldl_eq_foldl_finRange` and `List.map_getElem_finRange`), on the function and on the
output alike, and the `Fin.foldl` rules close the goal. `finOfMem` is the `Fin n` of a
`for_all_fast h : i in 0...n` index, for the primals' `Fin`-indexed reads.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (ForAllIn' RcoNativeStep rcoNativeEntries foldRcoNativeLoop foldRcoNativeLoop_eq_foldl
  Tensor ArrayType HasDefaultFlatRepr)

universe u v

/-- `ForAllIn'.forAllIn' xs init (fun i h acc => f acc i h)`: the loop of `for_all_fast` over a
native range with the accumulator the first argument of the body, the shape of the engine's packed
slot. `@[inline]`, so the compiled code is the loop of `for_all_fast`. -/
@[inline] def forAllInAcc {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    {A : Type v} (xs : Std.Rco α) (init : A) (f : A → (i : α) → i ∈ xs → A) : A :=
  ForAllIn'.forAllIn' xs init fun i h acc => f acc i h

/-- The `Fin n` of the index of `for_all_fast h : i in 0...n` (`i : ℕ` with `h : i ∈ 0...n`). -/
@[inline] def finOfMem {n : ℕ} (i : ℕ) (h : i ∈ (0...n : Std.Rco ℕ)) : Fin n := ⟨i, h.2⟩

/-! ### `for_all_simp`: a `for_all_fast` block to the rules' shape -/

/-- The loop of `for_all_fast` over a native range as `forAllInAcc`. -/
@[for_all_simp]
theorem forAllIn'_eq_forAllInAcc {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    {A : Type v} (xs : Std.Rco α) (init : A) (f : (i : α) → i ∈ xs → A → A) :
    ForAllIn'.forAllIn' xs init f = forAllInAcc xs init fun acc i h => f i h acc := rfl

/-! The `Id` wrappers of the `do` block: `Id.run` is the value, `bind` is application
(`let s ← loop; k s` to `k loop`), `pure` is the value (the body's `pure acc'`). -/

attribute [for_all_simp] Id.run

/-- `bind` of `Id` is application. -/
@[for_all_simp]
theorem Id.bind_eq_apply {α β : Type u} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

/-- `pure` of `Id` is the value. -/
@[for_all_simp]
theorem Id.pure_eq_val {α : Type u} (a : α) : (pure a : Id α) = a := rfl

/-- A `Nat`-indexed read of `R^[n]` (the `UntypedIndex` instance: the proof `h : i < n` comes
from the loop's membership) is the read at `⟨i, h⟩`. -/
@[for_all_simp]
theorem Tensor.Lemmas.getElem_nat_eq_getElem_fin {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    {n : ℕ} (x : Tensor R (Fin n)) (i : ℕ) (h : i < n) :
    x[i]'h = x[(⟨i, h⟩ : Fin n)] := rfl

/-! ### The loop as `Fin.foldl` -/

/-- A left fold of a list is the `Fin.foldl` over its positions. -/
theorem _root_.List.foldl_eq_fin_foldl {ι : Type*} {A : Type*} (l : List ι) (g : A → ι → A)
    (init : A) : l.foldl g init = Fin.foldl l.length (fun acc i => g acc l[i.1]) init := by
  rw [Fin.foldl_eq_foldl_finRange]
  conv_lhs => rw [← List.map_getElem_finRange l]
  rw [List.foldl_map]

/-- `forAllInAcc` is `Fin.foldl` over the positions of the range's enumeration
`rcoNativeEntries xs` (`foldRcoNativeLoop_eq_foldl`). -/
theorem forAllInAcc_eq_fin_foldl {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    {A : Type v} (xs : Std.Rco α) (init : A) (f : A → (i : α) → i ∈ xs → A) :
    forAllInAcc xs init f =
      Fin.foldl (rcoNativeEntries xs).length
        (fun acc i => f acc (rcoNativeEntries xs)[i.1].1 (rcoNativeEntries xs)[i.1].2) init := by
  change foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init
    (fun i h acc => f acc i h) = _
  rw [foldRcoNativeLoop_eq_foldl, List.foldl_eq_fin_foldl]
  rfl

/-! ### The rules -/

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace K A]

omit [Inner K X] [AdjointSpace K X] in
@[data_synth]
theorem forAllInAcc.arg_initf.HasFwdFDeriv_rule (xs : Std.Rco α)
    (init : X → A) {init'} (hinit : HasFwdFDeriv K init init')
    (f : X → A → (i : α) → i ∈ xs → A) {f' : (i : α) → i ∈ xs → X×A → X×A → A×A}
    (hf : ∀ i h, HasFwdFDeriv K (fun xa : X×A => f xa.1 xa.2 i h) (f' i h)) :
    HasFwdFDeriv K
      (fun x => forAllInAcc xs (init x) (fun acc i h => f x acc i h))
      (fun x dx =>
        let' (a₀, da₀) := init' x dx;
        let' (a, da) := forAllInAcc xs (a₀, da₀) (fun ada i h =>
          let' (a, da) := ada;
          f' i h (x, a) (dx, da));
        (a, da)) := by
  simp only [forAllInAcc_eq_fin_foldl]
  exact Fin.foldl.arg_initf.HasFwdFDeriv_rule init hinit
    (fun x acc i => f x acc (rcoNativeEntries xs)[i.1].1 (rcoNativeEntries xs)[i.1].2)
    (fun i => hf _ _)

variable [Inner K A] [AdjointSpace K A]

set_option linter.unusedVariables false in
@[data_synth]
theorem forAllInAcc.arg_initf.HasRevFDerivUpdate_rule (xs : Std.Rco α)
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → (i : α) → i ∈ xs → A) {f' : (i : α) → i ∈ xs → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i h, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i h) (f' i h)) :
    HasRevFDerivUpdate K
      (fun x => forAllInAcc xs (init x) (fun acc i h => f x acc i h))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := forAllInAcc xs (a₀, fun da dx => (da, dx))
          (fun (adf : A × (A → X → A×X)) i h =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i h (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
        (a, fun da dx =>
          let' (da, dx) := df da dx
          let dx := dinit da dx
          dx)) := by
  simp only [forAllInAcc_eq_fin_foldl]
  exact Fin.foldl.arg_initf.HasRevFDerivUpdate_rule init hinit
    (fun x acc i => f x acc (rcoNativeEntries xs)[i.1].1 (rcoNativeEntries xs)[i.1].2)
    (fun i => hf _ _)

set_option linter.unusedVariables false in
@[data_synth]
theorem forAllInAcc.arg_initf.HasRevFDeriv_rule (xs : Std.Rco α)
    (init : X → A) {init'} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → (i : α) → i ∈ xs → A) {f' : (i : α) → i ∈ xs → X×A → A×(A→X×A→X×A)}
    (hf : ∀ i h, HasRevFDerivUpdate K (fun xa : X×A => f xa.1 xa.2 i h) (f' i h)) :
    HasRevFDeriv K
      (fun x => forAllInAcc xs (init x) (fun acc i h => f x acc i h))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, df) := forAllInAcc xs (a₀, fun da dx => (da, dx))
          (fun (adf : A × (A → X → A×X)) i h =>
            let' (a, df) := adf
            let' (b, dfᵢ) := f' i h (x, a)
            (b, fun da dx =>
              let' (dx, da) := dfᵢ da (dx, 0)
              let' (da, dx) := df da dx
              (da, dx)))
        (a, fun da =>
          let' (da, dx) := df da 0
          let dx := dinit da dx
          dx)) :=
  (forAllInAcc.arg_initf.HasRevFDerivUpdate_rule xs init hinit f hf).toHasRevFDeriv

end NumLeanAD
