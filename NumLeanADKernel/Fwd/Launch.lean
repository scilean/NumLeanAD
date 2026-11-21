import NumLeanADKernel.Fwd.Tensor
import NumLeanADKernel.Fwd.Independent

/-!
# Forward mode of a launch

The theorem of forward mode on `WKernel.run`, the launch of every backend (`[WKernelOps R]`: the interpreter, a
device, compiled code): the launch of a program as a function of a variable has the forward derivative whose
tangent is **the launch of the program of the tangent**, `WKernel.fwdTan`.

* `WKernel.fwdTan k pa ba rules acts db`: the derivative program with the tangent output `db` as its only
  output, a single-output program for `WKernel.run`;
* `WKernel.Lemmas.fwd_independent` (`Fwd/Independent.lean`): its launch is independent when the launch of `k`
  is, the proof that `WKernel.run` asks for; in every model and for every input, so the tangent launch is a
  function of its inputs;
* `WKernel.Lemmas.hasFwdFDeriv_run`: `HasFwdFDeriv R` of `fun x => k.run …`.

A forward pass is two launches: `k` for the value and `k.fwdTan` for the tangent (which computes the values it
needs again). With a launch that returns several outputs it would be one launch of `k.fwd`.
-/

namespace KernelLang

open NumLean NumLean.Tensor NumLeanAD

attribute [local instance] nnfOfOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]
variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The program of a tangent**: the derivative program of `k` with the tangent output `db` as its only
output. -/
def WKernel.fwdTan (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)
    (db : Var (k.fwd pa ba rules acts).sig.outs .real) : WKernel :=
  (k.fwd pa ba rules acts).selectOut db

namespace WKernel.Lemmas

omit [ToReal R] [LawfulROps R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] in
/-- The launch of the program of the output `j` is the output number `j` of the launch. -/
theorem evalTensor_selectOut (k : WKernel) (j : Var k.sig.outs .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : R^[m]) :
    (k.selectOut j).evalTensor params ins gdims init = k.evalTensorAt params ins gdims j.idx init := by
  refine (evalTensorAt_zero (k.selectOut j) params ins gdims init).symm.trans ?_
  refine (evalTensorAt_eq (k.selectOut j) params ins gdims 0 init).trans (Eq.trans ?_
    (evalTensorAt_eq k params ins gdims j.idx init).symm)
  exact congrArg (fun l => (Tensor.ofFn fun i : Fin m => Stores.run m l (initFn init) i.val : R^[m]))
    (outStores_selectOut k j params (Ins.views k.sig.bufs ins) gdims)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace R X] [WKernelOps R]
variable (k : WKernel) (pa ba : List Bool) (rules : List PrimRule) (acts : Nat → Bool)

/-- **The launch of a program as a function of a variable has the forward derivative whose tangent is the launch
of the program of the tangent.** `b` is the output of the launch (the first one), `db` its tangent output. The
launches take their proofs of independence; for the tangent it is `fwd_independent`. -/
theorem hasFwdFDeriv_run (hr : ∀ r ∈ rules, r.Correct) (hcl : k.Closed pa ba rules acts = true)
    {params : X → Env R k.sig.params} {ins : X → Ins R k.sig.bufs}
    {params' : X → X → Env R (k.fwd pa ba rules acts).sig.params}
    {ins' : X → X → Ins R (k.fwd pa ba rules acts).sig.bufs}
    (hp : ∀ x dx, (VMap.ofMask (maskOf pa) k.sig.params).Rel x dx params (params' x dx))
    (hb : ∀ x dx, (VMap.ofMask (maskOf ba) k.sig.bufs).BufsRel x dx (fun q => Ins.views _ (ins q))
      (Ins.views _ (ins' x dx)))
    (gdims : List Nat) (hs : ∀ x, k.Smooth (params x) (Ins.views _ (ins x)) gdims pa ba rules acts)
    (b : Var k.sig.outs .real) (hb0 : b.idx = 0) (db : Var (k.fwd pa ba rules acts).sig.outs .real)
    (hdb : (VMap.ofMask allActive k.sig.outs).tan b = some db) {m : Nat} {init : X → R^[m]}
    {init' : X → X → R^[m] × R^[m]} (hinit : letI := rclikeOfOps R; HasFwdFDeriv R init init')
    (hI : ∀ x, k.Independent (params x) (Ins.views _ (ins x)) gdims m)
    (hI' : ∀ x dx, (k.fwdTan pa ba rules acts db).Independent (params' x dx) (Ins.views _ (ins' x dx)) gdims m) :
    letI := rclikeOfOps R
    HasFwdFDeriv R (fun x => k.run (params x) (ins x) gdims (init x) (hI x))
      (fun x dx =>
        (k.run (params x) (ins x) gdims (init x) (hI x),
          (k.fwdTan pa ba rules acts db).run (params' x dx) (ins' x dx) gdims (init' x dx).2 (hI' x dx))) := by
  let := rclikeOfOps R
  have h := hasFwdFDeriv_evalTensorAt k pa ba rules acts hr hcl hp hb gdims hs b db hdb hinit
  have e1 : ∀ x, k.run (params x) (ins x) gdims (init x) (hI x) =
      k.evalTensorAt (params x) (ins x) gdims b.idx (init x) := fun x =>
    (WKernelOps.run_eq k _ _ gdims _ (hI x)).trans (by
      rw [hb0]
      exact (evalTensorAt_zero k _ _ gdims _).symm)
  have e2 : ∀ x dx, (k.fwdTan pa ba rules acts db).run (params' x dx) (ins' x dx) gdims (init' x dx).2 (hI' x dx) =
      (k.fwd pa ba rules acts).evalTensorAt (params' x dx) (ins' x dx) gdims db.idx (init' x dx).2 := fun x dx =>
    (WKernelOps.run_eq (k.fwdTan pa ba rules acts db) _ _ gdims _ (hI' x dx)).trans
      (evalTensor_selectOut (k.fwd pa ba rules acts) db _ _ gdims _)
  simp only [e1, e2]
  exact h

end WKernel.Lemmas

end KernelLang
