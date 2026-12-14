/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.Tape.OfFn
public import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# Choosing the tape form at one site

The stack rules are opt-in. A file opts in for all its folds and `ofFn`s with `attribute [local
data_synth 1200] …`; `Tensor.ofFnStacked` and `forAllInAccStacked` choose it at one site, in the
primal itself: they *are* `Tensor.ofFn` and `forAllInAcc`, and their reverse rule is the stack rule,
so the choice between a closure, a recomputation and a tape is the program's, and the engine knows
nothing of it. A step whose tape has no `TapeStack` (it holds a closure) is an error at such a site,
naming the missing instance, since the program asked for the stack; it does not fall back.
-/

@[expose] public section

set_option linter.style.haveILetI false

universe v

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType RcoNativeStep)

/-- `Tensor.ofFn`, differentiated in reverse mode by the stack rule. -/
@[inline] def Tensor.ofFnStacked {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {I : Type}
    {nI : ℕ} [IndexType I nI] (f : I → R) : Tensor R I := Tensor.ofFn f

/-- `forAllInAcc` over `0...n`, differentiated in reverse mode by the stack rule. -/
@[inline] def forAllInAccStacked {A : Type v} (n : ℕ) (init : A)
    (f : A → (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → A) : A := forAllInAcc (0...n) init f

section OfFn

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]
  {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
/-- The forward rule of `Tensor.ofFnStacked`: `Tensor.ofFn`'s. -/
@[data_synth]
theorem Tensor.ofFnStacked.arg_f.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → I → R) {f' : I → X → X → R × R}
      (hf : ∀ i, HasFwdFDeriv R (fun x => f x i) (f' i)),
    HasFwdFDeriv R (fun x => Tensor.ofFnStacked (fun i => f x i))
      (fun x dx =>
        (Tensor.ofFn (fun i => (f' i x dx).1), Tensor.ofFn (fun i => (f' i x dx).2))) := by
  letI := rclikeOfOps R
  intro _ f f' hf
  exact Tensor.ofFn.arg_f.HasFwdFDeriv_index_rule f hf

set_option linter.unusedVariables false in
/-- The reverse rule of `Tensor.ofFnStacked`: the stack rule of `Tensor.ofFn`. -/
@[data_synth]
theorem Tensor.ofFnStacked.arg_f.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → I → R)
      {f' : I → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i))
      {τ S : Type} [TapeStack τ nI S]
      {fP : I → X → R × τ} {fB : I → X → τ → R → X → X}
      (hs : ∀ i, TapeSplit (f' i) (fun x => x) (fP i) (fB i)),
    HasRevFDerivUpdate R (fun x => Tensor.ofFnStacked (fun i => f x i))
      (fun x =>
        let as := forAllInAcc₂ (0...nI) (⟨0, TapeStack.empty τ nI⟩ : MProd (Tensor R I) S)
          (fun as k h =>
            let j := finOfMem k h
            let i : I := IndexType.fromFin j
            let' (y, t) := fP i x
            ⟨as.1.set i y, TapeStack.set as.2 j t⟩)
        let y := as.1
        let s := as.2
        (y, fun dy dx =>
          Fin.foldl nI (fun dx j =>
            let i : I := IndexType.fromFin j
            let dyi := dy[i]
            fB i x (TapeStack.get s j) dyi dx) dx)) := by
  letI := rclikeOfOps R
  intro _ _ _ f f' hf τ S _ fP fB hs
  exact Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule f hf hs

end OfFn

section Loop

variable {K : Type*} [RCLike K]

set_option linter.unusedVariables false in
/-- The forward rule of `forAllInAccStacked`: `forAllInAcc`'s. -/
@[data_synth]
theorem forAllInAccStacked.arg_initf.HasFwdFDeriv_rule {X : Type*} {A : Type v}
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup A] [NormedSpace K A] (n : ℕ)
    (init : X → A) {init'} (hinit : HasFwdFDeriv K init init')
    (f : X → A → (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → A)
    {f' : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → X × A → X × A → A × A}
    (hf : ∀ i h, HasFwdFDeriv K (fun xa : X × A => f xa.1 xa.2 i h) (f' i h)) :
    HasFwdFDeriv K (fun x => forAllInAccStacked n (init x) (fun acc i h => f x acc i h))
      (fun x dx =>
        let' (a₀, da₀) := init' x dx;
        let' (a, da) := forAllInAcc (0...n) (a₀, da₀) (fun ada i h =>
          let' (a, da) := ada;
          f' i h (x, a) (dx, da));
        (a, da)) :=
  forAllInAcc.arg_initf.HasFwdFDeriv_rule (0...n) init hinit f hf

set_option linter.unusedVariables false in
/-- The reverse rule of `forAllInAccStacked`: the stack rule of `forAllInAcc`. -/
@[data_synth]
theorem forAllInAccStacked.arg_initf.HasRevFDerivUpdate_rule {X A : Type v}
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
    HasRevFDerivUpdate K (fun x => forAllInAccStacked n (init x) (fun acc i h => f x acc i h))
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
          dx)) :=
  forAllInAcc.arg_initf.HasRevFDerivUpdate_stack_rule n init hinit f hf hs

end Loop

end NumLeanAD
