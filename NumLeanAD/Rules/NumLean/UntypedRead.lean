/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Basic
public meta import Lean
public meta import NumLeanAD.Meta.Tactic.DataSynth.Preprocess

/-!
# A read at an untyped index in a differentiated function

`x[i, 0]` on `R^[n, 3]` is a read at an index of raw components (`NumLean.UntypedIndex`: here `Fin n × ℕ`, with
the proof that `0 < 3`), through the `GetElem` instance of `Tensor` for untyped indices. It is, by definition,
the read at the index of the tensor that the raw one names, `x[(i, ⟨0, _⟩)]`, and the rules of `x[i]`
(`Rules/NumLean/GetElem.lean`) are stated for that one: the pattern of a rule cannot see the class
`UntypedIndex`, which occurs only in instances and proofs.

So the preprocessor `untypedReads` rewrites every read at an untyped index of the function of a goal to the read
at the typed index (`Tensor.Lemmas.getElem_untyped`), and brings the index to its components
(`UntypedIndex.Lemmas.ofRaw_prod`, `ofRaw_refl`, `ofRaw_fin_nat`). It runs after the preprocessors of the kernel
sites (priority `50`), which uncover the reads of the function of a site.
-/

@[expose] public section

namespace NumLean

universe u v w

/-- **A read at an untyped index is the read at the index it names.** -/
theorem Tensor.Lemmas.getElem_untyped {X : Type u} {I : Type v} {Ks K nX nI} [HasDefaultFlatRepr X Ks]
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] {I' : Type w} {dom : I' → Prop} [UntypedIndex I I' dom]
    (xs : Tensor X I) (i : I') (h : dom i) : xs[i]'h = xs[UntypedIndex.ofRaw (idx := I) i h] := rfl

/-- The index that a pair of raw indices names: the pair of the indices that its components name. -/
theorem UntypedIndex.Lemmas.ofRaw_prod {I J I' J' : Type _} {idom : I' → Prop} {jdom : J' → Prop}
    [UntypedIndex I I' idom] [UntypedIndex J J' jdom] (i : I') (j : J') (h : idom (i, j).1 ∧ jdom (i, j).2) :
    UntypedIndex.ofRaw (idx := I × J) (i, j) h = (UntypedIndex.ofRaw i h.1, UntypedIndex.ofRaw j h.2) := rfl

/-- An index names itself. -/
theorem UntypedIndex.Lemmas.ofRaw_refl {I : Type _} (i : I) (h : True) :
    UntypedIndex.ofRaw (idx := I) i h = i := rfl

/-- The index of `Fin n` that a number below `n` names. -/
theorem UntypedIndex.Lemmas.ofRaw_fin_nat {n : Nat} (i : Nat) (h : i < n) :
    UntypedIndex.ofRaw (idx := Fin n) i h = ⟨i, h⟩ := rfl

end NumLean

end

public meta section

namespace NumLeanAD

open Lean Meta

/-- **The reads at untyped indices as reads at the indices they name**: every `xs[i]` of the function of a goal
through the instance of `Tensor` for untyped indices becomes the read at `UntypedIndex.ofRaw i _`, with the
index brought to its components. -/
@[data_synth_preprocess 50]
def untypedReads : DataSynth.Preprocessor := fun pre => do
  let f := pre.appArg!
  let isRead (e : Expr) : Bool :=
    e.isAppOfArity ``getElem 8 && (e.getArg! 4).isAppOf ``NumLean.Tensor.instGetElemOfUntypedIndex
  unless (f.find? isRead).isSome do return none
  let mut thms : SimpTheorems := {}
  for n in [``NumLean.UntypedIndex.Lemmas.ofRaw_prod, ``NumLean.UntypedIndex.Lemmas.ofRaw_refl,
      ``NumLean.UntypedIndex.Lemmas.ofRaw_fin_nat] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := { zeta := false, proj := false, iota := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let read : Simp.Simproc := fun e => do
    unless isRead e do return .continue
    let args := e.getAppArgs
    -- the arguments of the instance are those of the theorem: the tensor type, the raw index type, the class
    let h ← mkAppOptM ``NumLean.Tensor.Lemmas.getElem_untyped
      ((args[4]!.getAppArgs ++ #[args[5]!, args[6]!, args[7]!]).map some)
    let some (_, _, rhs) := (← inferType h).eq? | return .continue
    return .visit { expr := rhs, proof? := some h }
  let (r, _) ← Simp.main f ctx (methods := { pre := read, post := Simp.postDefault #[] })
  if r.expr == f then return none
  return some (r.expr, ← r.getProof)

end NumLeanAD
