/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.GetElem
public import NumLeanAD.Rules.NumLean.Dot
public import NumLeanAD.Rules.NumLean.MProd
public import NumLeanAD.Rules.NumLean.Tape.Stack

/-!
# Tape rules over `Tensor`

The tape forms (`NumLeanAD/AD/Tape/Basic.lean`) of the Tensor rules a GradBench gradient needs:
`x[i]` tapes nothing (its backward pass writes one entry of the cotangent), `dot` tapes its two
operands, and the `for_all_fast` loop over `0...n` (`forAllInAcc`, `Rules/ForAllIn.lean`) tapes
its steps in a `TapeStack τ n S`, the step's tape written at the loop index (`finOfMem i h`), the
backward pass the same loop over `0...n` at the reversed index reading `get`. The loop rule is the
`Fin.foldl` rule (`AD/Tape/Stack.lean`) through `forAllInAcc_zero_range_eq_fin_foldl`: the native
loop over `0...n` is `Fin.foldl n` (NumLean's `rcoNativeEntries_nat_map_val`, the enumeration of a
`Nat` range is `List.range'`), and `Fin.foldl_rev` turns the reversed forward loop into the
`Fin.foldr` of the rule.
-/

@[expose] public section

-- The proofs put `rclikeOfOps R` in scope with `letI`, as the statements do.
set_option linter.style.haveILetI false

universe u v

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType RcoNativeStep rcoNativeEntries rcoNativeEntries_nat_map_val
  foldRcoNativeLoop foldRcoNativeLoop_eq_foldl)

/-! ### `getElem` and `dot` -/

section Tensor

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]

/-- `x[i]` tapes nothing: its backward pass is the one-hot at `i`. -/
theorem GetElem.getElem.arg_xs.HasRevFDerivTape_simple_rule (i : I) :
    letI := rclikeOfOps R
    HasRevFDerivTape R (fun x : Tensor R I => x[i]) Unit (fun x => (x[i], ()))
      (fun _ dr => (0 : Tensor R I).set i dr) := by
  letI := rclikeOfOps R
  exact GetElem.getElem.arg_xs.HasRevFDeriv_simple_rule i

/-- `x[i]` tapes nothing: its backward pass writes one entry of the cotangent. -/
theorem GetElem.getElem.arg_xs.HasRevFDerivTapeUpdate_simple_rule (i : I) :
    letI := rclikeOfOps R
    HasRevFDerivTapeUpdate R (fun x : Tensor R I => x[i]) Unit (fun x => (x[i], ()))
      (fun _ dr dx => dx.set i (dx[i] + dr)) := by
  letI := rclikeOfOps R
  exact GetElem.getElem.arg_xs.HasRevFDerivUpdate_simple_rule i

variable {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
/-- `dot`: the backward pass reads both operands, so the tape holds them beside the operands'
tapes. -/
theorem Tensor.dot.arg_a0a1.HasRevFDerivTape_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f g : X → Tensor R I) {τf τg : Type*}
      {fP fB gP gB} (hf : HasRevFDerivTapeUpdate R f τf fP fB) (hg : HasRevFDerivTape R g τg gP gB),
    HasRevFDerivTape R (fun x => (f x).dot (g x)) ((Tensor R I × Tensor R I) × (τf × τg))
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y.dot z, ((y, z), (tf, tg))))
      (fun t dr =>
        let' (yz, tt) := t
        let' (y, z) := yz
        let' (tf, tg) := tt
        let dz := dr • y
        let dy := dr • z
        let dx := gB tg dz
        let dx := fB tf dy dx
        dx) := by
  letI := rclikeOfOps R
  intro _ _ _ f g τf τg fP fB gP gB hf hg
  exact Tensor.dot.arg_a0a1.HasRevFDeriv_rule f g hf.toHasRevFDerivUpdate hg.toHasRevFDeriv

set_option linter.unusedVariables false in
/-- The accumulating form of the `dot` rule. -/
theorem Tensor.dot.arg_a0a1.HasRevFDerivTapeUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f g : X → Tensor R I) {τf τg : Type*}
      {fP fB gP gB} (hf : HasRevFDerivTapeUpdate R f τf fP fB)
      (hg : HasRevFDerivTapeUpdate R g τg gP gB),
    HasRevFDerivTapeUpdate R (fun x => (f x).dot (g x)) ((Tensor R I × Tensor R I) × (τf × τg))
      (fun x =>
        let' (y, tf) := fP x
        let' (z, tg) := gP x
        (y.dot z, ((y, z), (tf, tg))))
      (fun t dr dx =>
        let' (yz, tt) := t
        let' (y, z) := yz
        let' (tf, tg) := tt
        let dz := dr • y
        let dy := dr • z
        let dx := gB tg dz dx
        let dx := fB tf dy dx
        dx) := by
  letI := rclikeOfOps R
  intro _ _ _ f g τf τg fP fB gP gB hf hg
  exact Tensor.dot.arg_a0a1.HasRevFDerivUpdate_rule f g hf.toHasRevFDerivUpdate
    hg.toHasRevFDerivUpdate

end Tensor

/-! ### The loop over `0...n` as `Fin.foldl n` -/

/-- The membership of a `Fin n` index in the range `0...n`, the inverse of `finOfMem`. -/
theorem memOfFin {n : ℕ} (i : Fin n) : i.1 ∈ (0...n : Std.Rco ℕ) :=
  Std.Rco.mem_iff.2 ⟨Nat.zero_le _, i.2⟩

/-- `finOfMem` of the index of a `Fin n` is that `Fin n`. -/
@[simp, ops_simp]
theorem finOfMem_val_memOfFin {n : ℕ} (i : Fin n) : finOfMem i.1 (memOfFin i) = i := rfl

/-- A left fold of `List.range n` is `Fin.foldl n` over the indices. -/
theorem _root_.List.foldl_range_eq_fin_foldl {A : Type*} (G : A → ℕ → A) :
    ∀ (n : ℕ) (init : A), (List.range n).foldl G init = Fin.foldl n (fun acc i => G acc i.1) init
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_range_eq_fin_foldl G n init, Fin.foldl_succ_last]
    rfl

/-- The native loop of `for_all_fast` over `0...n` is `Fin.foldl n`. -/
theorem forAllInAcc_zero_range_eq_fin_foldl {A : Type*} (n : ℕ) (init : A)
    (f : A → (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → A) :
    forAllInAcc (0...n) init f = Fin.foldl n (fun acc i => f acc i.1 (memOfFin i)) init := by
  let G : A → ℕ → A := fun acc k => if h : k ∈ (0...n : Std.Rco ℕ) then f acc k h else acc
  have hG : ∀ (acc : A) (a : {i : ℕ // i ∈ (0...n : Std.Rco ℕ)}), f acc a.1 a.2 = G acc a.1 :=
    fun acc a => (dite_eq_left a.2).symm
  have hG' : ∀ (acc : A) (i : Fin n), f acc i.1 (memOfFin i) = G acc i.1 :=
    fun acc i => (dite_eq_left (memOfFin i)).symm
  change foldRcoNativeLoop (0...n) (0...n : Std.Rco ℕ).upper rfl (0...n : Std.Rco ℕ).lower
    (RcoNativeStep.le_refl _) init (fun i h acc => f acc i h) = _
  rw [foldRcoNativeLoop_eq_foldl]
  simp only [hG, hG']
  rw [← List.foldl_map, ← List.foldl_range_eq_fin_foldl]
  change List.foldl G init ((rcoNativeEntries (0...n : Std.Rco ℕ)).map Subtype.val) = _
  rw [rcoNativeEntries_nat_map_val, ← List.range_eq_range']
  rfl

/-! ### The loop rule -/

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]

set_option linter.unusedVariables false in
/-- The accumulating tape rule of a `for_all_fast` loop over `0...n`: the steps' tapes in a
`TapeStack τ n S`, written at the loop index; the backward pass is the loop over `0...n` at the
reversed index, reading the stack. -/
theorem forAllInAcc.arg_initf.HasRevFDerivTapeUpdate_rule (n : ℕ)
    {τ₀ : Type*} (init : X → A) {initP : X → A × τ₀} {initB : τ₀ → A → X → X}
    (hinit : HasRevFDerivTapeUpdate K init τ₀ initP initB)
    {τ S : Type u} [TapeStack τ n S]
    (f : X → A → (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → A)
    (fP : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → X × A → A × τ)
    (fB : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → τ → A → X × A → X × A)
    (hf : ∀ i h, HasRevFDerivTapeUpdate K (fun xa : X × A => f xa.1 xa.2 i h) τ (fP i h) (fB i h)) :
    HasRevFDerivTapeUpdate K (fun x => forAllInAcc (0...n) (init x) (fun acc i h => f x acc i h))
      (τ₀ × S)
      (fun x =>
        let' (a₀, t₀) := initP x
        let' (a, s) := forAllInAcc (0...n) (a₀, TapeStack.empty τ n) (fun (as : A × S) i h =>
          let' (a, s) := as
          let' (b, t) := fP i h (x, a)
          (b, TapeStack.set s (finOfMem i h) t))
        (a, (t₀, s)))
      (fun t da dx =>
        let' (t₀, s) := t
        let' (dx, da) := forAllInAcc (0...n) (dx, da) (fun (dxda : X × A) k h =>
          let i := (finOfMem k h).rev
          let' (dx, da) := dxda
          let' (dx, da) := fB i.1 (memOfFin i) (TapeStack.get s i) da (dx, 0)
          (dx, da))
        initB t₀ da dx) := by
  have key := Fin.foldl.arg_initf.HasRevFDerivTapeUpdate_rule init hinit
    (fun x acc i => f x acc i.1 (memOfFin i)) (fP := fun i => fP i.1 (memOfFin i))
    (fB := fun i => fB i.1 (memOfFin i)) (fun i => hf i.1 (memOfFin i))
  simp only [← Fin.foldl_rev] at key
  simp only [forAllInAcc_zero_range_eq_fin_foldl, finOfMem_val_memOfFin]
  exact key

set_option linter.unusedVariables false in
/-- The tape rule of a `for_all_fast` loop over `0...n`: the accumulating rule from the
cotangent `0`. -/
theorem forAllInAcc.arg_initf.HasRevFDerivTape_rule (n : ℕ)
    {τ₀ : Type*} (init : X → A) {initP : X → A × τ₀} {initB : τ₀ → A → X → X}
    (hinit : HasRevFDerivTapeUpdate K init τ₀ initP initB)
    {τ S : Type u} [TapeStack τ n S]
    (f : X → A → (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → A)
    (fP : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → X × A → A × τ)
    (fB : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → τ → A → X × A → X × A)
    (hf : ∀ i h, HasRevFDerivTapeUpdate K (fun xa : X × A => f xa.1 xa.2 i h) τ (fP i h) (fB i h)) :
    HasRevFDerivTape K (fun x => forAllInAcc (0...n) (init x) (fun acc i h => f x acc i h))
      (τ₀ × S)
      (fun x =>
        let' (a₀, t₀) := initP x
        let' (a, s) := forAllInAcc (0...n) (a₀, TapeStack.empty τ n) (fun (as : A × S) i h =>
          let' (a, s) := as
          let' (b, t) := fP i h (x, a)
          (b, TapeStack.set s (finOfMem i h) t))
        (a, (t₀, s)))
      (fun t da =>
        let' (t₀, s) := t
        let' (dx, da) := forAllInAcc (0...n) ((0 : X), da) (fun (dxda : X × A) k h =>
          let i := (finOfMem k h).rev
          let' (dx, da) := dxda
          let' (dx, da) := fB i.1 (memOfFin i) (TapeStack.get s i) da (dx, 0)
          (dx, da))
        initB t₀ da dx) :=
  (forAllInAcc.arg_initf.HasRevFDerivTapeUpdate_rule n init hinit f fP fB hf).toTape

set_option linter.unusedVariables false in
/-- The stack rule of a `for_all_fast` loop over `0...n`: the closure relation with one closure per
call (`Fin.foldl.arg_initf.HasRevFDerivUpdate_stack_rule`), both loops over the two-variable state
(`forAllInAcc₂`), which they do not allocate per step. Not a default rule; a program opts in. -/
theorem forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule {X A : Type v}
    [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A] (n : ℕ)
    (init : X → A) {init' : X → A × (A → X → X)} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → A)
    {f' : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → X × A → A × (A → X × A → X × A)}
    (hf : ∀ i h, HasRevFDerivUpdate K (fun xa : X × A => f xa.1 xa.2 i h) (f' i h))
    {τ S : Type v} [TapeStack τ n S]
    {fP : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → X × A → A × τ}
    {fB : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → X → τ → A → X × A → X × A}
    (hs : ∀ i h, TapeSplit (f' i h) Prod.fst (fP i h) (fB i h)) :
    HasRevFDerivUpdate K (fun x => forAllInAcc (0...n) (init x) (fun acc i h => f x acc i h))
      (fun x =>
        let' (a₀, dinit) := init' x
        let as := forAllInAcc₂ (0...n) (⟨a₀, TapeStack.empty τ n⟩ : MProd A S) (fun as i h =>
          let' (b, t) := fP i h (x, as.1)
          ⟨b, TapeStack.set as.2 (finOfMem i h) t⟩)
        let a := as.1
        let s := as.2
        (a, fun da dx =>
          let dxda := forAllInAcc₂ (0...n) (⟨dx, da⟩ : MProd X A) (fun dxda k h =>
            let' (dx, da) := fB (finOfMem k h).rev.1 (memOfFin (finOfMem k h).rev) x
              (TapeStack.get s (finOfMem k h).rev) dxda.2 (dxda.1, 0)
            ⟨dx, da⟩)
          let dx := dinit dxda.2 dxda.1
          dx)) := by
  have key := Fin.foldl.hasRevFDerivUpdate_stack_aux (τ₀ := A → X → X) init (initP := init')
    (initB := fun t da dx => t da dx) hinit (fun x acc i => f x acc i.1 (memOfFin i))
    (fP := fun i => fP i.1 (memOfFin i)) (fB := fun i => fB i.1 (memOfFin i))
    (fun i => (hf i.1 (memOfFin i)).ofSplit (hs i.1 (memOfFin i))) n le_rfl
  simp only [Fin.castLE_rfl, id] at key
  simp only [← Fin.foldl_rev] at key
  simp only [forAllInAcc₂_eq_prod, forAllInAcc_zero_range_eq_fin_foldl, finOfMem_val_memOfFin]
  exact key

end NumLeanAD
