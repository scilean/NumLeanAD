import NumLeanADKernel.Fwd.Rules

/-!
# Forward mode on tensors

The theorem of forward mode read on NumLean tensors over a scalar `R` with the lawful classes (`ROps R`,
`ToReal R`, `LawfulROps R`), as a Fréchet derivative of a tensor-valued function under `rclikeOfOps R`: the form
NumLeanAD's rules have.

* `WKernel.evalTensorAt k params ins gdims j init`: the output number `j` of a launch, as a tensor (the reference
  semantics; `WKernel.evalTensor` of NumLeanKernel is the output number `0`, and has no other).
* `WKernel.Lemmas.hasFDerivAt_evalTensorAt`: along a family of inputs, and with the inputs of `k.fwd` given for
  every direction, the output `b` of `k` has a Fréchet derivative at the point, and its value in a direction is the
  tangent output of `k.fwd` for that direction.
* `VMap.BufsRel.tensor`: an input tensor that is differentiated, its tensor at the point and the tensor of its
  tangents, as the buffers of `k` and `k.fwd`.

* `WKernel.Lemmas.hasFwdFDeriv_evalTensorAt`: the same as `HasFwdFDeriv R` of the launch as a function of a
  variable, the inputs being functions of it: the form of a rule of NumLeanAD. `HasTan.of_hasFwdFDeriv` and
  `HasTan.of_hasFwdFDeriv_tensor` turn the premise of an input into its tangents.

`Fwd/Examples.lean` has `axpy` in this form (`axpyT`, a `data_synth` rule).
-/

open Filter Topology

namespace KernelLang

open NumLean NumLean.Tensor

attribute [local instance] nnfOfOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace R P] {p₀ : P}

/-- The contents of a tensor, by position (zero beyond it). -/
def initOf {m : Nat} (t : R^[m]) : Nat → R := fun i => if h : i < m then t[(⟨i, h⟩ : Fin m)] else 0

/-- **The output number `j` of a launch on tensors**: the stores of the launch to that output, from the contents
`init`. The reference semantics. -/
def WKernel.evalTensorAt (k : WKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Nat) {m : Nat} (init : R^[m]) : R^[m] :=
  Tensor.ofFn fun i : Fin m =>
    Stores.run m (k.outStores params (Ins.views k.sig.bufs ins) gdims j) (initOf init) i.val

omit [ROps R] [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem Lemmas.ofFn_getElem {m : Nat} (t : R^[m]) : Tensor.ofFn (fun i : Fin m => t[i]) = t :=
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

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- **The output number `0` is NumLeanKernel's launch on tensors.** -/
theorem WKernel.Lemmas.evalTensorAt_zero (k : WKernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : R^[m]) :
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
theorem HasTan.fderiv_eq {f : P → R} {d : P → R} (h : ∀ dp, HasTan p₀ dp f (d dp)) :
    HasFDerivAt f (fderiv R f p₀) p₀ ∧ ∀ dp, fderiv R f p₀ dp = d dp := by
  obtain ⟨f0, hf0, -⟩ := h 0
  refine ⟨hf0.differentiableAt.hasFDerivAt, fun dp => ?_⟩
  obtain ⟨f', hf', e⟩ := h dp
  rw [hf'.fderiv]
  exact e

/-- **A tensor-valued function whose entries have tangents in every direction** has a Fréchet derivative, and
its value in a direction is the tensor of the tangents. -/
theorem Lemmas.hasFDerivAt_tensor {m : Nat} {F : P → R^[m]} {D : P → R^[m]}
    (h : ∀ dp (i : Fin m), HasTan p₀ dp (fun q => (F q)[i]) ((D dp)[i])) :
    letI := NumLeanAD.rclikeOfOps R
    ∃ F' : P →L[R] R^[m], HasFDerivAt F F' p₀ ∧ ∀ dp, F' dp = D dp := by
  let := NumLeanAD.rclikeOfOps R
  have hi := fun i : Fin m => HasTan.fderiv_eq (fun dp => h dp i)
  have hpi : HasFDerivAt (fun q (i : Fin m) => (F q)[i])
      (ContinuousLinearMap.pi fun i : Fin m => fderiv R (fun q => (F q)[i]) p₀) p₀ :=
    hasFDerivAt_pi.mpr fun i => (hi i).1
  have hof := ((NumLeanAD.Tensor.ofFnCLM (R := R) (I := Fin m)).hasFDerivAt (x := fun i : Fin m => (F p₀)[i])).comp
    p₀ hpi
  refine ⟨(NumLeanAD.Tensor.ofFnCLM (R := R) (I := Fin m)).comp
    (ContinuousLinearMap.pi fun i : Fin m => fderiv R (fun q => (F q)[i]) p₀), ?_, fun dp => ?_⟩
  · refine hof.congr_of_eventuallyEq (.of_forall fun q => ?_)
    show F q = Tensor.ofFn fun i : Fin m => (F q)[i]
    exact (Lemmas.ofFn_getElem (F q)).symm
  · show Tensor.ofFn (fun i : Fin m => fderiv R (fun q => (F q)[i]) p₀ dp) = D dp
    rw [show (fun i : Fin m => fderiv R (fun q => (F q)[i]) p₀ dp) = fun i : Fin m => (D dp)[i] from
      funext fun i => (hi i).2 dp]
    exact Lemmas.ofFn_getElem (D dp)

/-! ### The launch -/

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
theorem Lemmas.hasTan_initOf {m : Nat} {init : P → R^[m]} {dinit : R^[m]} {dp : P}
    (h : ∀ i : Fin m, HasTan p₀ dp (fun q => (init q)[i]) (dinit[i])) (j : Nat) :
    HasTan p₀ dp (fun q => initOf (init q) j) (initOf dinit j) := by
  unfold initOf
  by_cases hj : j < m
  · simpa only [hj, dite_true] using h ⟨j, hj⟩
  · simpa only [hj, dite_false] using HasTan.const (p₀ := p₀) (dp := dp) 0

namespace WKernel.Lemmas

variable (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
  {params : P → Env R k.sig.params} {bufs : P → Bufs R k.sig.bufs}
  {params' : P → Env R (k.fwd pa ba rules acts).sig.params} {bufs' : P → Bufs R (k.fwd pa ba rules acts).sig.bufs}

/-- **The output of a launch, as a tensor-valued function of the point, has a Fréchet derivative, and its value
in a direction is the tangent output of the derivative program.** The inputs of `k.fwd` are given for every
direction `dp` (`params' dp`, `bufs' dp`): the inputs at `p₀` and their tangents in that direction. -/
theorem hasFDerivAt_outputs (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    (hp : ∀ dp, (VMap.ofMask (maskOf pa) k.sig.params).Rel p₀ dp params (params' dp))
    (hb : ∀ dp, (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel p₀ dp bufs (bufs' dp)) (gdims : List Nat)
    (hs : k.Smooth (params p₀) (bufs p₀) gdims pa ba rules acts) (b : Var k.sig.outs .real)
    (db : Var (k.fwd pa ba rules acts).sig.outs .real) (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db)
    {m : Nat} (init dinit : P → R^[m]) (hinit : ∀ dp (i : Fin m), HasTan p₀ dp (fun q => (init q)[i]) ((dinit dp)[i])) :
    letI := NumLeanAD.rclikeOfOps R
    ∃ F' : P →L[R] R^[m],
      HasFDerivAt (fun q => (Tensor.ofFn fun i : Fin m =>
        Stores.run m (k.outStores (params q) (bufs q) gdims b.idx) (initOf (init q)) i.val : R^[m])) F' p₀ ∧
      ∀ dp, F' dp = Tensor.ofFn fun i : Fin m =>
        Stores.run m ((k.fwd pa ba rules acts).outStores (params' dp) (bufs' dp) gdims db.idx) (initOf (dinit dp))
          i.val := by
  refine Lemmas.hasFDerivAt_tensor fun dp i => ?_
  have := (fwd_run k pa ba rules acts hr hcl (hp dp) (hb dp) gdims hs b db hdb m (fun q => initOf (init q))
    (initOf (dinit dp)) (fun j => Lemmas.hasTan_initOf (hinit dp) j) i.val).2
  simpa only [Tensor.Lemmas.getElem_ofFn] using this

end WKernel.Lemmas

omit [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- **An input tensor that is differentiated**, before the other buffers: the family of tensors `x`, the tensor
at the point and the tensor `dx` of the tangents of its entries. -/
theorem VMap.BufsRel.tensor {Γ Γ' : List Ty} {m : VMap Γ Γ'} {B : P → Bufs R Γ} {B' : Bufs R Γ'} {dp : P}
    (h : m.BufsRel p₀ dp B B') {n : Nat} {x : P → R^[n]} {dx : R^[n]}
    (hx : ∀ i : Fin n, HasTan p₀ dp (fun q => (x q)[i]) (dx[i])) :
    (m.dual .real).BufsRel p₀ dp (fun q => ((AnyBuf.ofTensor (x q)).view, B q))
      ((AnyBuf.ofTensor (x p₀)).view, (AnyBuf.ofTensor dx).view, B') :=
  h.dual (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) (fun _ _ => rfl) rfl fun j hj => by
    have e : ∀ t : R^[n], (AnyBuf.ofTensor t).view.get j = t[(⟨j, hj⟩ : Fin n)] :=
      fun t => AnyBuf.Lemmas.view_ofTensor_get t ⟨j, hj⟩
    show HasTan p₀ dp (fun q => (AnyBuf.ofTensor (x q)).view.get j) ((AnyBuf.ofTensor dx).view.get j)
    simp only [e]
    exact hx ⟨j, hj⟩

/-! ### In the form of a rule of NumLeanAD

The inputs of a launch are functions of a variable `x : X`, each with its forward derivative (`HasFwdFDeriv`), as
the premises of a `data_synth` rule are. -/

section Rule

open NumLeanAD

variable {X : Type} [NormedAddCommGroup X] [NormedSpace R X]

/-- The value and the tangent of a scalar input from its forward derivative. -/
theorem HasTan.of_hasFwdFDeriv {a : X → R} {a' : X → X → R × R}
    (h : letI := rclikeOfOps R; HasFwdFDeriv R a a') (x dx : X) :
    (a' x dx).1 = a x ∧ HasTan x dx a (a' x dx).2 := by
  let := rclikeOfOps R
  obtain ⟨hv, df, hd, hd'⟩ := h
  exact ⟨hv x dx, df x, hd x, hd' x dx⟩

/-- The value and the tangents of the entries of a tensor input from its forward derivative. -/
theorem HasTan.of_hasFwdFDeriv_tensor {n : Nat} {t : X → R^[n]} {t' : X → X → R^[n] × R^[n]}
    (h : letI := rclikeOfOps R; HasFwdFDeriv R t t') (x dx : X) :
    (t' x dx).1 = t x ∧ ∀ i : Fin n, HasTan x dx (fun q => (t q)[i]) ((t' x dx).2[i]) := by
  let := rclikeOfOps R
  obtain ⟨hv, df, hd, hd'⟩ := h
  refine ⟨hv x dx, fun i => ⟨(NumLeanAD.Tensor.getElemCLM (R := R) i).comp (df x),
    (NumLeanAD.Tensor.hasFDerivAt_getElem i (t x)).comp x (hd x), ?_⟩⟩
  show NumLeanAD.Tensor.getElemCLM (R := R) i (df x dx) = _
  rw [NumLeanAD.Tensor.getElemCLM_apply, hd' x dx]

namespace WKernel.Lemmas

variable (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)

/-- **The launch as a function of a variable has the forward derivative given by the derivative program.** The
inputs are functions of `x`; the inputs of `k.fwd` are functions of `x` and the direction `dx`, and follow them
(`hp`, `hb`); the launch is smooth at every `x`. The form of a rule of NumLeanAD: `HasFwdFDeriv R`. -/
theorem hasFwdFDeriv_evalTensorAt (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    {params : X → Env R k.sig.params} {ins : X → Ins R k.sig.bufs}
    {params' : X → X → Env R (k.fwd pa ba rules acts).sig.params}
    {ins' : X → X → Ins R (k.fwd pa ba rules acts).sig.bufs}
    (hp : ∀ x dx, (VMap.ofMask (maskOf pa) k.sig.params).Rel x dx params (params' x dx))
    (hb : ∀ x dx, (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel x dx (fun q => Ins.views _ (ins q))
      (Ins.views _ (ins' x dx)))
    (gdims : List Nat) (hs : ∀ x, k.Smooth (params x) (Ins.views _ (ins x)) gdims pa ba rules acts)
    (b : Var k.sig.outs .real) (db : Var (k.fwd pa ba rules acts).sig.outs .real)
    (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db) {m : Nat} {init : X → R^[m]}
    {init' : X → X → R^[m] × R^[m]} (hinit : letI := rclikeOfOps R; HasFwdFDeriv R init init') :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x => k.evalTensorAt (params x) (ins x) gdims b.idx (init x))
      (fun x dx =>
        (k.evalTensorAt (params x) (ins x) gdims b.idx (init x),
          (k.fwd pa ba rules acts).evalTensorAt (params' x dx) (ins' x dx) gdims db.idx (init' x dx).2)) := by
  let := rclikeOfOps R
  have key := fun x : X => hasFDerivAt_outputs (p₀ := x) k pa ba rules acts hr hcl (hp x) (hb x) gdims (hs x) b db
    hdb init (fun dx => (init' x dx).2) (fun dx i => (HasTan.of_hasFwdFDeriv_tensor hinit x dx).2 i)
  exact hasFwdFDeriv_from_hasFDerivAt (df := fun x => Classical.choose (key x))
    (fun x => (Classical.choose_spec (key x)).1) fun x dx => by
      rw [(Classical.choose_spec (key x)).2 dx]
      rfl

end WKernel.Lemmas

end Rule

end KernelLang
