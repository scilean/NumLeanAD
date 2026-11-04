module

public import NumLeanAD.NumLean.Basic
public import NumLeanAD.AD.HasFwdFDeriv
public import NumLeanAD.AD.HasRevFDeriv
meta import NumLeanAD.Tactic.DataSynth.Attr

/-!
# The derivative rules of `Tensor.ofFn`

`Tensor.ofFn : (Fin n → R) → R^[n]` is `R`-linear (`Tensor.linearEquivFun.symm`) and its adjoint
reads the entries back, `dy ↦ fun i => dy[i]`; so `fun x => Tensor.ofFn (fun i => f x i)` has the
derivative of `fun x i => f x i` (the `pi_rule`, whose premise is per entry) read into a tensor.
The rules are stated in the `pi_rule`'s shape, with a premise `∀ i, HasRevFDerivUpdate R
(fun x => f x i) (f' i)`, and the pullback accumulates the entries' pullbacks in a fold, as the
`pi_rule` does.

The proofs are the one `sorry` of the `ode` eval (`benchmarks/GRADBENCH.md`): the missing fact is
`Tensor.ofFn` as a continuous linear map `(Fin n → R) →L[R] R^[n]` with the adjoint
`dy ↦ fun i => dy[i]` for NumLeanAD's `AdjointSpace R (Fin n → R)`, composed with the `pi_rule`
(itself `sorry` in `NumLeanAD/AD/HasRevFDeriv.lean`).
-/

@[expose] public section

namespace NumLeanAD

open NumLean (Tensor ArrayType HasDefaultFlatRepr ROps ToReal LawfulROps TensorRingOps
  LawfulTensorRingOps)

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {n : ℕ}
  {X : Type*} [NormedAddCommGroup X]

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.ofFn.arg_f.HasFwdFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] (f : X → Fin n → R) {f' : Fin n → X → X → R × R}
      (hf : ∀ i, HasFwdFDeriv R (fun x => f x i) (f' i)),
    HasFwdFDeriv R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x dx =>
        (Tensor.ofFn (fun i => (f' i x dx).1), Tensor.ofFn (fun i => (f' i x dx).2))) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.ofFn.arg_f.HasRevFDeriv_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → Fin n → R)
      {f' : Fin n → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDeriv R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x =>
        (Tensor.ofFn (fun i => (f' i x).1), fun dy =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy[i]
            let dx := df' dyi dx
            dx) (0 : X))) := by
  sorry

set_option linter.unusedVariables false in
@[data_synth]
theorem Tensor.ofFn.arg_f.HasRevFDerivUpdate_rule :
    letI := rclikeOfOps R
    ∀ [NormedSpace R X] [_root_.AdjointSpace R X] (f : X → Fin n → R)
      {f' : Fin n → X → R × (R → X → X)}
      (hf : ∀ i, HasRevFDerivUpdate R (fun x => f x i) (f' i)),
    HasRevFDerivUpdate R (fun x => Tensor.ofFn (fun i => f x i))
      (fun x =>
        (Tensor.ofFn (fun i => (f' i x).1), fun dy dx =>
          Fin.foldl n (fun dx i =>
            let' (y, df') := f' i x
            let dyi := dy[i]
            let dx := df' dyi dx
            dx) dx)) := by
  sorry

end NumLeanAD
