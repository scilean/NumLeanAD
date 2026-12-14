/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.Rules.NumLean.OfFn
public import NumLeanAD.Rules.NumLean.Tape.Rules
public import NumLeanAD.Meta.Tactic.DataSynth.Attr

/-!
# The stack rule of `Tensor.ofFn`

`fun x => Tensor.ofFn fun i => f x i` with the entries in tape form: one forward pass per entry, which
writes the value into the tensor and the tape into a `TapeStack`, and a backward pass that reads
the tapes, so nothing is recomputed and no closure is stored per entry (the default rule recomputes
each entry in the pullback, the stored rules allocate a closure per entry, E15). The engine supplies
the split of the entry (`TapeSplit`), and the storage is `TapeStack`'s instance search. Not a default
rule: a program opts in, as for the fold's stack rule.

The proof reads the loop as a stack of `(value, tape)`, the values `Tensor R I` as the stack
`ofFnValues` over `Fin nI` (`IndexType.fromFin`), and reduces to the recomputing rule.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace NumLeanAD

open NumLean (AdjointSpace)

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps IndexType)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {I : Type} {nI : ℕ} [IndexType I nI]
  {X : Type*} [NormedAddCommGroup X]

/-- `Tensor R I` as the stack of its entries over the positions of `I`. -/
@[reducible] def ofFnValues : TapeStack R nI (Tensor R I) where
  empty := 0
  set s j y := s.set (IndexType.fromFin j) y
  get s j := s[(IndexType.fromFin j : I)]
  get_set_same s j y := Tensor.Lemmas.getElem_set_eq s _ y trivial
  get_set_other s i j y h := Tensor.Lemmas.getElem_set_ne s _ _ y trivial trivial
    fun e => h (by simpa only [IndexType.toFin_fromFin] using congrArg (IndexType.toFin (I := I)) e)

set_option linter.unusedVariables false in
/-- The stack rule of `Tensor.ofFn`: the entries' values and tapes written in one loop, the pullback
reading the tapes. -/
theorem Tensor.ofFn.arg_f.HasRevFDerivUpdate_stack_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [Inner R X] [AdjointSpace R X] (f : X → I → R)
      {f' : I → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i))
      {τ S : Type} [TapeStack τ nI S]
      {fP : I → X → R × τ} {fB : I → X → τ → R → X → X}
      (hs : ∀ i, TapeSplit (f' i) (fun x => x) (fP i) (fB i)),
    HasRevFDerivUpdate R (fun x => Tensor.ofFn (fun i => f x i))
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
  have h := Tensor.ofFn.arg_f.HasRevFDerivUpdate_index_rule (R := R) (Rs := Rs) f hf
  convert h using 1
  funext x
  letI vs : TapeStack R nI (Tensor R I) := ofFnValues
  let t : Fin nI → R × τ := fun j => fP (IndexType.fromFin j) x
  have hl : (forAllInAcc₂ (0...nI) (⟨0, TapeStack.empty τ nI⟩ : MProd (Tensor R I) S)
      (fun as k h =>
        let j := finOfMem k h
        let i : I := IndexType.fromFin j
        let' (y, t) := fP i x
        ⟨as.1.set i y, TapeStack.set as.2 j t⟩)) =
      MProd.ofProd (Fin.foldl nI (fun s j => TapeStack.set s j (t j))
        (TapeStack.empty (R × τ) nI)) := by
    rw [forAllInAcc₂_eq_prod, forAllInAcc_zero_range_eq_fin_foldl]
    rfl
  have hg : ∀ j, TapeStack.get (Fin.foldl nI (fun s j => TapeStack.set s j (t j))
      (TapeStack.empty (R × τ) nI)) j = t j := TapeStack.get_foldl_set t
  have hv : ∀ i, f' i x = (let' (y, t) := fP i x; (y, fB i x t)) := fun i => hs i x
  simp only [hl]
  generalize hF : Fin.foldl nI (fun s j => TapeStack.set s j (t j))
    (TapeStack.empty (R × τ) nI) = F at hg
  refine Prod.ext ?_ ?_
  · apply Tensor.Lemmas.ext
    intro i
    rw [Tensor.Lemmas.getElem_ofFn, hv i]
    have e := congrArg Prod.fst (hg (IndexType.toFin i))
    simp only [t, IndexType.fromFin_toFin] at e
    change F.1[i] = (fP i x).1
    rw [← e]
    change _ = F.1[(IndexType.fromFin (IndexType.toFin i) : I)]
    rw [IndexType.fromFin_toFin]
  · funext dy dx
    change Fin.foldl nI _ dx = Fin.foldl nI _ dx
    congr 1
    funext dx j
    simp only [hv]
    exact congrArg (fun z => fB _ x z _ dx) (congrArg Prod.snd (hg j))

end NumLeanAD
