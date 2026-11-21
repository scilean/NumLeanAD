import NumLeanADKernel.Fwd.Rules

/-!
# Forward mode on tensors

The theorem of forward mode read on NumLean tensors over `ℝ`, as a Fréchet derivative of a tensor-valued
function: the form NumLeanAD works with.

* `WKernel.evalTensorAt k params ins gdims j init`: the output number `j` of a launch, as a tensor (the reference
  semantics; `WKernel.evalTensor` of NumLeanKernel is the output number `0`, and has no other).
* `WKernel.Lemmas.hasFDerivAt_evalTensorAt`: along a family of inputs, and with the inputs of `k.fwd` given for
  every direction, the output `b` of `k` has a Fréchet derivative at the point, and its value in a direction is the
  tangent output of `k.fwd` for that direction.
* `VMap.BufsRel.tensor`: an input tensor that is differentiated, its tensor at the point and the tensor of its
  tangents, as the buffers of `k` and `k.fwd`.

`Fwd/Examples.lean` has `axpy` in this form (`axpy_hasFwdFDeriv`).
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ : P}

/-- The contents of a tensor, by position (zero beyond it). -/
noncomputable def initOf {m : Nat} (t : ℝ^[m]) : Nat → ℝ := fun i => if h : i < m then t[(⟨i, h⟩ : Fin m)] else 0

/-- **The output number `j` of a launch on tensors**: the stores of the launch to that output, from the contents
`init`. The reference semantics. -/
noncomputable def WKernel.evalTensorAt (k : WKernel) (params : Env ℝ k.sig.params) (ins : Ins ℝ k.sig.bufs)
    (gdims : List Nat) (j : Nat) {m : Nat} (init : ℝ^[m]) : ℝ^[m] :=
  Tensor.ofFn fun i : Fin m =>
    Stores.run m (k.outStores params (Ins.views k.sig.bufs ins) gdims j) (initOf init) i.val

theorem Lemmas.ofFn_getElem {m : Nat} (t : ℝ^[m]) : Tensor.ofFn (fun i : Fin m => t[i]) = t :=
  Tensor.Lemmas.ext fun i => Tensor.Lemmas.getElem_ofFn _ i

/-- The stores into an output of `m` elements, read inside it, see the contents only inside it. -/
theorem Stores.run_congr {α : Type} (m : Nat) (ws : List (Int × α)) :
    ∀ {f g : Nat → α}, (∀ i, i < m → f i = g i) → ∀ i, i < m → Stores.run m ws f i = Stores.run m ws g i := by
  induction ws with
  | nil => exact fun h i hi => h i hi
  | cons w ws ih =>
    intro f g h i hi
    rw [Stores.run_cons, Stores.run_cons]
    refine ih (fun i hi => ?_) i hi
    unfold Stores.store
    split
    · simp only [Function.update_apply]
      split
      · rfl
      · exact h i hi
    · exact h i hi

/-- **The output number `0` is NumLeanKernel's launch on tensors.** -/
theorem WKernel.Lemmas.evalTensorAt_zero (k : WKernel) (params : Env ℝ k.sig.params) (ins : Ins ℝ k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : ℝ^[m]) :
    k.evalTensorAt params ins gdims 0 init = k.evalTensor params ins gdims init := by
  unfold WKernel.evalTensorAt WKernel.evalTensor
  congr 1
  funext j
  rw [Stores.Lemmas.runArray_getD]
  have hsz : (Array.ofFn fun j : Fin m => init[j]).size = m := Array.size_ofFn
  rw [hsz]
  refine Stores.run_congr m _ (fun i hi => ?_) j.val j.isLt
  simp [initOf, hi, Array.getD]

/-- A function with a tangent in every direction has its Fréchet derivative, and the tangents are its values. -/
theorem HasTan.fderiv_eq {f : P → ℝ} {d : P → ℝ} (h : ∀ dp, HasTan p₀ dp f (d dp)) :
    HasFDerivAt f (fderiv ℝ f p₀) p₀ ∧ ∀ dp, fderiv ℝ f p₀ dp = d dp := by
  obtain ⟨f0, hf0, -⟩ := h 0
  refine ⟨hf0.differentiableAt.hasFDerivAt, fun dp => ?_⟩
  obtain ⟨f', hf', e⟩ := h dp
  rw [hf'.fderiv]
  exact e

/-- **A tensor-valued function whose entries have tangents in every direction** has a Fréchet derivative, and
its value in a direction is the tensor of the tangents. -/
theorem Lemmas.hasFDerivAt_tensor {m : Nat} {F : P → ℝ^[m]} {D : P → ℝ^[m]}
    (h : ∀ dp (i : Fin m), HasTan p₀ dp (fun q => (F q)[i]) ((D dp)[i])) :
    ∃ F' : P →L[ℝ] ℝ^[m], HasFDerivAt F F' p₀ ∧ ∀ dp, F' dp = D dp := by
  have hi := fun i : Fin m => HasTan.fderiv_eq (fun dp => h dp i)
  have hpi : HasFDerivAt (fun q (i : Fin m) => (F q)[i])
      (ContinuousLinearMap.pi fun i : Fin m => fderiv ℝ (fun q => (F q)[i]) p₀) p₀ :=
    hasFDerivAt_pi.mpr fun i => (hi i).1
  have hof := ((NumLeanAD.Tensor.ofFnCLM (R := ℝ) (I := Fin m)).hasFDerivAt (x := fun i : Fin m => (F p₀)[i])).comp
    p₀ hpi
  refine ⟨(NumLeanAD.Tensor.ofFnCLM (R := ℝ) (I := Fin m)).comp
    (ContinuousLinearMap.pi fun i : Fin m => fderiv ℝ (fun q => (F q)[i]) p₀), ?_, fun dp => ?_⟩
  · refine hof.congr_of_eventuallyEq (.of_forall fun q => ?_)
    show F q = Tensor.ofFn fun i : Fin m => (F q)[i]
    exact (Lemmas.ofFn_getElem (F q)).symm
  · show Tensor.ofFn (fun i : Fin m => fderiv ℝ (fun q => (F q)[i]) p₀ dp) = D dp
    rw [show (fun i : Fin m => fderiv ℝ (fun q => (F q)[i]) p₀ dp) = fun i : Fin m => (D dp)[i] from
      funext fun i => (hi i).2 dp]
    exact Lemmas.ofFn_getElem (D dp)

/-! ### The launch -/

theorem Lemmas.hasTan_initOf {m : Nat} {init : P → ℝ^[m]} {dinit : ℝ^[m]} {dp : P}
    (h : ∀ i : Fin m, HasTan p₀ dp (fun q => (init q)[i]) (dinit[i])) (j : Nat) :
    HasTan p₀ dp (fun q => initOf (init q) j) (initOf dinit j) := by
  unfold initOf
  by_cases hj : j < m
  · simpa only [hj, dite_true] using h ⟨j, hj⟩
  · simpa only [hj, dite_false] using HasTan.const (p₀ := p₀) (dp := dp) 0

namespace WKernel.Lemmas

variable (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
  {params : P → Env ℝ k.sig.params} {bufs : P → Bufs ℝ k.sig.bufs}
  {params' : P → Env ℝ (k.fwd pa ba rules acts).sig.params} {bufs' : P → Bufs ℝ (k.fwd pa ba rules acts).sig.bufs}

/-- **The output of a launch, as a tensor-valued function of the point, has a Fréchet derivative, and its value
in a direction is the tangent output of the derivative program.** The inputs of `k.fwd` are given for every
direction `dp` (`params' dp`, `bufs' dp`): the inputs at `p₀` and their tangents in that direction. -/
theorem hasFDerivAt_outputs (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    (hp : ∀ dp, (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params (params' dp))
    (hb : ∀ dp, (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs (bufs' dp)) (gdims : List Nat)
    (hs : k.Smooth (params p₀) (bufs p₀) gdims pa ba rules acts) (b : Var k.sig.outs .real)
    (db : Var (k.fwd pa ba rules acts).sig.outs .real) (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db)
    {m : Nat} (init dinit : P → ℝ^[m]) (hinit : ∀ dp (i : Fin m), HasTan p₀ dp (fun q => (init q)[i]) ((dinit dp)[i])) :
    ∃ F' : P →L[ℝ] ℝ^[m],
      HasFDerivAt (fun q => (Tensor.ofFn fun i : Fin m =>
        Stores.run m (k.outStores (params q) (bufs q) gdims b.idx) (initOf (init q)) i.val : ℝ^[m])) F' p₀ ∧
      ∀ dp, F' dp = Tensor.ofFn fun i : Fin m =>
        Stores.run m ((k.fwd pa ba rules acts).outStores (params' dp) (bufs' dp) gdims db.idx) (initOf (dinit dp))
          i.val := by
  refine Lemmas.hasFDerivAt_tensor fun dp i => ?_
  have := (fwd_run k pa ba rules acts hr hcl (hp dp) (hb dp) gdims hs b db hdb m (fun q => initOf (init q))
    (initOf (dinit dp)) (fun j => Lemmas.hasTan_initOf (hinit dp) j) i.val).2
  simpa only [Tensor.Lemmas.getElem_ofFn] using this

end WKernel.Lemmas

/-- **An input tensor that is differentiated**, before the other buffers: the family of tensors `x`, the tensor
at the point and the tensor `dx` of the tangents of its entries. -/
theorem VMap.BufsRel.tensor {Γ Γ' : List Ty} {m : VMap Γ Γ'} {B : P → Bufs ℝ Γ} {B' : Bufs ℝ Γ'} {dp : P}
    (h : m.BufsRel p₀ dp B B') {n : Nat} {x : P → ℝ^[n]} {dx : ℝ^[n]}
    (hx : ∀ i : Fin n, HasTan p₀ dp (fun q => (x q)[i]) (dx[i])) :
    (m.dual .real).BufsRel p₀ dp (fun q => ((AnyBuf.ofTensor (x q)).view, B q))
      ((AnyBuf.ofTensor (x p₀)).view, (AnyBuf.ofTensor dx).view, B') :=
  h.dual (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) (fun _ _ => rfl) rfl fun j hj => by
    have e : ∀ t : ℝ^[n], (AnyBuf.ofTensor t).view.get j = t[(⟨j, hj⟩ : Fin n)] :=
      fun t => AnyBuf.Lemmas.view_ofTensor_get t ⟨j, hj⟩
    show HasTan p₀ dp (fun q => (AnyBuf.ofTensor (x q)).view.get j) ((AnyBuf.ofTensor dx).view.get j)
    simp only [e]
    exact hx ⟨j, hj⟩

end KernelLang
