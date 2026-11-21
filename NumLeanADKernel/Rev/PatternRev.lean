import NumLeanADKernel.Rev.PatternRun
import NumLeanADKernel.Rev.PatternDeriv
import NumLean.Kernel.Scatter.RelationLemmas
import NumLeanAD

/-!
# Reverse mode of a kernel that reads its input through an access pattern

The theorem of reverse mode for a `PatternKernel` `K` (`Rev/Pattern.lean`): for **every access pattern that
computes a relation with its transpose** (`AccessPattern.Computes`: the identity, the grid shifts, a table, a
pattern of the user), the forward launch `x ↦ K.run params bufs x m` has the reverse derivative whose pullback
is launch A followed by launch B:

* `Lemmas.hasRevFDeriv_run`: `HasRevFDeriv R (fun x => K.run …) (fun x => (K.run …, fun w => K.pullback … x w 0))`;
* `Lemmas.hasRevFDerivUpdate_run`: `HasRevFDerivUpdate`, with the pullback `fun w dx => K.pullback … x w dx`:
  launch B stores into the buffer of `dx`.

The hypotheses are those of forward mode for the local function (`K.closed`, a check; `K.SmoothAt` at the slot
values of every item; the rules of the primitives it calls) and `Computes` of the pattern. Nothing is asked
about races or about the launch in place: launch A is a per-element kernel and launch B stores once per source,
for every pattern.

The proof: the forward launch is the local function of every item after the slot gather, which is linear;
its derivative is the derivative of the local function at the tangents of the slots; the cotangent of a slot is
what launch A stores (`Lemmas.slotCot_evalAt`); and the sum over the slots of the items is the sum over the
backward slots of the sources (`Rel.Lemmas.Transposed.sum_eq`), which is what launch B adds.

`Lemmas.slotVals_getFlat` and `Lemmas.getElem_pullback_bterm` are the two launches against the relation, in
every model.
-/

open Filter Topology

set_option linter.style.haveILetI false

namespace NumLean.KernelLang

open NumLean NumLean.Tensor NumLeanAD
open NumLean.Tensor.Lemmas (getElem_ofFn inner_eq_sum_star)

attribute [local instance] nnfOfOps

namespace PatternKernel

section Model

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] (K : PatternKernel) {n m : Nat}

/-- **The value of the slot `k` of the item `i`**, by the relation: the entry of `x` that the slot reads, zero
where it reads nothing and beyond the slots of the item. -/
def slotTerm (r : KernelLang.Rel (Fin m) (Fin n)) (i : Fin m) (x : R^[n]) (k : Nat) : R :=
  if k < r.fcount i then r.fterm (fun _ _ j => x[j]) i k else 0

namespace Lemmas

/-- **The slot values of an item are the forward terms of the relation**, in every model: for a pattern that
computes `r`. -/
theorem slotVals_getFlat (params : Env R K.params) (B : Bufs R K.bufs) (r : KernelLang.Rel (Fin m) (Fin n))
    (i : Fin m) (od : List Nat) (hC : K.pat.Computes r Fin.val Fin.val (K.bctx params B i.val od)) (x : R^[n])
    (k : Fin (h(K.pat.slots)).numel) :
    (K.slotVals (K.bctx params B i.val od) (AnyBuf.ofTensor x).view).getFlat k = slotTerm r i x k.val := by
  unfold slotVals slotTerm
  rw [SmallTensor.Lemmas.getFlat_ofFlat, hC.eval_fcount (Γ := []) () .gid i rfl]
  by_cases hk : k.val < r.fcount i
  · rw [ite_eq_left hk]
    have hd : Cmp.evalInt .lt ((k.val : Nat) : Int) ((r.fcount i : Nat) : Int) = true := by
      simp only [Cmp.evalInt, decide_eq_true_eq]
      exact_mod_cast hk
    rw [hd]
    refine (AccessPattern.Lemmas.Computes.read_fwd hC (AnyBuf.ofTensor x).view (Γ := []) () .gid
      (.litInt (k.val : Int)) i k.val rfl rfl hk).trans ?_
    unfold Rel.fterm
    cases r.fwd i k.val with
    | none => rfl
    | some j => exact AnyBuf.Lemmas.read_ofTensor x j
  · rw [ite_eq_right hk]
    have hd : Cmp.evalInt .lt ((k.val : Nat) : Int) ((r.fcount i : Nat) : Int) = false := by
      simp only [Cmp.evalInt, decide_eq_false_iff_not]
      exact_mod_cast hk
    rw [hd]
    rfl

variable [KernelOps R]

/-- **An entry of the accumulated pullback is `dx[j]` plus the backward terms of the relation** over the slot
buffer, added in the order of the backward slots; in every model, for a pattern that computes `r`. -/
theorem getElem_pullback_bterm (rules : List PrimRule) (acts : Nat → Bool) (params : Env R K.params)
    (bufs : Ins R K.bufs) (r : KernelLang.Rel (Fin m) (Fin n)) (x : R^[n]) (w : R^[m]) (dx : R^[n]) (j : Fin n)
    (hC : K.pat.Computes r Fin.val Fin.val (K.bctx params (Ins.views K.bufs bufs) j.val [n])) :
    (K.pullback rules acts params bufs x w dx)[j]
      = accSum dx[j]
          (r.bterm (fun i k _ => (AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w)).view.read
            ((i.val * K.pat.slots + k : Nat) : Int)) j)
          (r.bcount j) := by
  rw [getElem_pullback, hC.eval_bcount (Γ := []) () .gid j rfl, Int.toNat_natCast]
  refine NumLean.KernelLang.Lemmas.accSum_congr _ _ fun k' hk' => ?_
  exact AccessPattern.Lemmas.Computes.read_bwd hC _ (Γ := [.int]) ((k' : Int), ()) .gid (.var .here) j k' rfl rfl
    hk'

end Lemmas

end Model

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ROps R] [ToReal R] [LawfulROps R]
  [TensorRingOps Rs R] [LawfulTensorRingOps Rs R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [KernelOps R] (K : PatternKernel) {n m : Nat}

namespace Lemmas

/-- **Reverse mode of a launch that reads its input through an access pattern.** For a pattern that computes a
relation `r` with its transpose, a local function whose choice of active locals is closed and whose run is
smooth at the slot values of every item: the forward launch has the reverse derivative whose pullback is launch
A (the cotangents of the slots) followed by launch B (the transposed gather), started from zero. -/
theorem hasRevFDeriv_run (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (bufs : Ins R K.bufs)
    (r : KernelLang.Rel (Fin m) (Fin n))
    (hC : ∀ (i : Nat) (od : List Nat), K.pat.Computes r Fin.val Fin.val (K.bctx params (Ins.views K.bufs bufs) i od))
    (hS : ∀ (x : R^[n]) (i : Fin m), K.SmoothAt rules acts (K.bctx params (Ins.views K.bufs bufs) i.val [m])
      (K.slotVals (K.bctx params (Ins.views K.bufs bufs) i.val [m]) (AnyBuf.ofTensor x).view)) :
    letI := rclikeOfOps R
    HasRevFDeriv R (fun x : R^[n] => K.run params bufs x m)
      (fun x => (K.run params bufs x m, fun w => K.pullback rules acts params bufs x w 0)) := by
  letI := rclikeOfOps R
  -- the slot gather of an item, a continuous linear map
  let G : Fin m → R^[n] →L[R] (Fin (h(K.pat.slots)).numel → R) := fun i =>
    ContinuousLinearMap.pi fun k =>
      if k.val < r.fcount i then
        (match r.fwd i k.val with
          | some j => NumLeanAD.Tensor.getElemCLM (R := R) j
          | none => 0)
      else 0
  have hG : ∀ (i : Fin m) (x : R^[n]) (k : Fin (h(K.pat.slots)).numel), G i x k = slotTerm r i x k.val := by
    intro i x k
    show (if k.val < r.fcount i then
        (match r.fwd i k.val with
          | some j => NumLeanAD.Tensor.getElemCLM (R := R) j
          | none => 0)
      else (0 : R^[n] →L[R] R)) x = _
    unfold slotTerm Rel.fterm
    split
    · cases r.fwd i k.val with
      | none => rfl
      | some j => exact NumLeanAD.Tensor.getElemCLM_apply j x
    · rfl
  have hslot : ∀ (i : Fin m) (x : R^[n]),
      (fun q => (K.slotVals (K.bctx params (Ins.views K.bufs bufs) i.val [m]) (AnyBuf.ofTensor x).view).getFlat q)
        = G i x :=
    fun i x => funext fun q => (slotVals_getFlat K params _ r i [m] (hC i.val [m]) x q).trans (hG i x q).symm
  -- the derivative of the local function of every item
  choose φ' hφ using fun (x : R^[n]) (i : Fin m) =>
    localFn_hasFDerivAt K rules acts hr hcl (K.bctx params (Ins.views K.bufs bufs) i.val [m]) _ (hS x i)
  have hval : ∀ (x : R^[n]) (i : Fin m),
      (K.run params bufs x m)[i] = K.localFn (K.bctx params (Ins.views K.bufs bufs) i.val [m]) (G i x) := by
    intro x i
    rw [getElem_run, ← hslot]
    unfold localFn
    rw [SmallTensor.Lemmas.ofFlat_getFlat]
  have hF : (fun x : R^[n] => K.run params bufs x m) = fun x =>
      NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs)
        (fun i : Fin m => K.localFn (K.bctx params (Ins.views K.bufs bufs) i.val [m]) (G i x)) := by
    funext x
    refine Tensor.Lemmas.ext fun i => ?_
    rw [NumLeanAD.Tensor.ofFnCLM_apply, getElem_ofFn]
    exact hval x i
  let df : R^[n] → R^[n] →L[R] R^[m] := fun x =>
    (NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs)).comp (ContinuousLinearMap.pi fun i => (φ' x i).comp (G i))
  refine ⟨fun _ => rfl, df, fun x => ?_, fun x => ⟨fun dx w => ?_⟩⟩
  · rw [hF]
    refine (NumLeanAD.Tensor.ofFnCLM (R := R) (Rs := Rs)).hasFDerivAt.comp x (hasFDerivAt_pi.2 fun i => ?_)
    have h := hφ x i
    rw [hslot] at h
    exact h.comp x (G i).hasFDerivAt
  · -- the adjoint identity
    -- the cotangent of the slot `k` of the item `i`
    let A : Fin m → Nat → R := fun i k =>
      if hk : k < (h(K.pat.slots)).numel then φ' x i (fun q => if q = ⟨k, hk⟩ then w[i] else 0) else 0
    have hdf : ∀ i : Fin m, (df x dx)[i] = φ' x i (G i dx) := fun i => by
      show (Tensor.ofFn fun i : Fin m => φ' x i (G i dx))[i] = _
      rw [getElem_ofFn]
    -- launch B
    have hPB : ∀ j : Fin n, (K.pullback rules acts params bufs x w 0)[j]
        = ∑ k' ∈ Finset.range (r.bcount j), r.bterm (fun i k _ => A i k) j k' := by
      intro j
      rw [getElem_pullback_bterm K rules acts params bufs r x w 0 j (hC j.val [n]),
        NumLean.KernelLang.Lemmas.accSum_eq_sum, Tensor.Lemmas.getElem_zero, zero_add]
      refine Finset.sum_congr rfl fun k' hk' => ?_
      unfold Rel.bterm
      cases hb : r.bwd j k' with
      | none => rfl
      | some p =>
        obtain ⟨i, k⟩ := p
        have hk : k < (h(K.pat.slots)).numel :=
          AccessPattern.Lemmas.Computes.slot_lt (hC j.val [n]) (Finset.mem_range.mp hk') hb
        show (AnyBuf.ofTensor (K.slotBuf rules acts params bufs x w)).view.read ((i.val * K.pat.slots + k : Nat) : Int)
          = A i k
        rw [read_slotBuf K rules acts params bufs x w i ⟨k, hk⟩,
          slotCot_evalAt K rules acts hr hcl params _ _ _ i.val [m] (hS x i) (φ' x i) (hφ x i) ⟨k, hk⟩,
          AnyBuf.Lemmas.read_ofTensor w i]
        show _ = (if hk : k < (h(K.pat.slots)).numel then φ' x i (fun q => if q = ⟨k, hk⟩ then w[i] else 0) else 0)
        rw [dite_eq_left hk]
    -- the tangent of an item, slot by slot
    have hRHS : ∀ i : Fin m, w[i] * φ' x i (G i dx)
        = ∑ k ∈ Finset.range (r.fcount i), r.fterm (fun i k j => A i k * dx[j]) i k := by
      intro i
      have e1 : φ' x i (G i dx) = ∑ q : Fin (h(K.pat.slots)).numel,
          G i dx q • φ' x i (fun q' => if q = q' then 1 else 0) :=
        LinearMap.pi_apply_eq_sum_univ (φ' x i).toLinearMap (G i dx)
      have e2 : ∀ q : Fin (h(K.pat.slots)).numel,
          w[i] * (G i dx q • φ' x i (fun q' => if q = q' then 1 else 0)) = slotTerm r i dx q.val * A i q.val := by
        intro q
        have e3 : (fun q' : Fin (h(K.pat.slots)).numel => if q' = q then w[i] else 0)
            = w[i] • (fun q' : Fin (h(K.pat.slots)).numel => if q = q' then (1 : R) else 0) := by
          funext q'
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases hq : q' = q
          · subst hq
            rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · have hq' : ¬ q = q' := fun e => hq e.symm
            rw [ite_eq_right hq, ite_eq_right hq', mul_zero]
        show _ = _ * (if hk : q.val < (h(K.pat.slots)).numel then
          φ' x i (fun q' => if q' = ⟨q.val, hk⟩ then w[i] else 0) else 0)
        rw [dite_eq_left q.isLt, e3, map_smul, hG, smul_eq_mul, smul_eq_mul]
        ring
      rw [e1, Finset.mul_sum, Finset.sum_congr rfl fun q _ => e2 q,
        Fin.sum_univ_eq_sum_range (fun k => slotTerm r i dx k * A i k) (h(K.pat.slots)).numel]
      have hle : r.fcount i ≤ (h(K.pat.slots)).numel := (hC i.val [m]).fcount_le i
      rw [← Finset.sum_subset (Finset.range_subset_range.2 hle) fun k _ hk => by
        have : ¬ k < r.fcount i := fun h => hk (Finset.mem_range.mpr h)
        simp only [slotTerm, this, ↓reduceIte, zero_mul]]
      refine Finset.sum_congr rfl fun k hk => ?_
      unfold slotTerm Rel.fterm
      rw [ite_eq_left (Finset.mem_range.mp hk)]
      cases r.fwd i k with
      | none => exact zero_mul _
      | some j => exact mul_comm _ _
    rw [inner_eq_sum_star, inner_eq_sum_star]
    simp only [LawfulROps.star_eq, hdf, hPB, hRHS, Finset.sum_mul]
    rw [Rel.Lemmas.Transposed.sum_eq (hC 0 []).transposed fun i k j => A i k * dx[j]]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => ?_
    unfold Rel.bterm
    cases r.bwd j k' with
    | none => exact zero_mul _
    | some p => rfl

/-- **Reverse mode with the pullback accumulated in place**: the same launch, with the pullback
`fun w dx => K.pullback … x w dx`, where launch B stores into the buffer of the cotangent `dx`. -/
theorem hasRevFDerivUpdate_run (rules : List PrimRule) (acts : Nat → Bool) (hr : ∀ r ∈ rules, r.Correct)
    (hcl : K.closed rules acts = true) (params : Env R K.params) (bufs : Ins R K.bufs)
    (r : KernelLang.Rel (Fin m) (Fin n))
    (hC : ∀ (i : Nat) (od : List Nat), K.pat.Computes r Fin.val Fin.val (K.bctx params (Ins.views K.bufs bufs) i od))
    (hS : ∀ (x : R^[n]) (i : Fin m), K.SmoothAt rules acts (K.bctx params (Ins.views K.bufs bufs) i.val [m])
      (K.slotVals (K.bctx params (Ins.views K.bufs bufs) i.val [m]) (AnyBuf.ofTensor x).view)) :
    letI := rclikeOfOps R
    HasRevFDerivUpdate R (fun x : R^[n] => K.run params bufs x m)
      (fun x => (K.run params bufs x m, fun w dx => K.pullback rules acts params bufs x w dx)) := by
  letI := rclikeOfOps R
  refine hasRevFDerivUpdate_from_hasRevFDerivUpdate
    (hasRevFDeriv_run K rules acts hr hcl params bufs r hC hS).toHasRevFDerivUpdate ?_
  funext x
  refine Prod.ext rfl (funext fun w => funext fun dx => Tensor.Lemmas.ext fun j => ?_)
  show (K.pullback rules acts params bufs x w dx)[j] = (dx + K.pullback rules acts params bufs x w 0)[j]
  rw [Tensor.Lemmas.getElem_add, getElem_pullback_bterm K rules acts params bufs r x w dx j (hC j.val [n]),
    getElem_pullback_bterm K rules acts params bufs r x w 0 j (hC j.val [n]),
    NumLean.KernelLang.Lemmas.accSum_eq_sum, NumLean.KernelLang.Lemmas.accSum_eq_sum, Tensor.Lemmas.getElem_zero,
    zero_add]

end Lemmas

end PatternKernel

end NumLean.KernelLang
