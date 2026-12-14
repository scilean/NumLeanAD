/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.Tape.Basic

/-!
# Tape stacks and the tape rule of `Fin.foldl`

A fold of `n` steps whose step tapes `τ` stores them in a `TapeStack τ n S`: `S` is the storage,
determined by `τ` and `n` (an `outParam`), with `set`, `get` and `empty` and the two laws the fold
rule's proof needs. `Unit` is stored as `Unit` (a fold of tapeless steps tapes nothing) and a
product as a product of stacks (structure of arrays); the dense layouts `R ↦ R^[n]` and
`Tensor R I ↦ Tensor (Tensor R I) (Fin n)` are NumLean's and live in
`NumLeanAD/Rules/NumLean/Tape/Stack.lean`.

`Fin.foldl.arg_initf.HasRevFDerivTapeUpdate_rule`: the forward pass runs the fold with the state
`(a, s)`, writing step `i`'s tape at `i`; the backward pass is `Fin.foldr`, step `n - 1` first,
reading `get s i` and threading `(dx, da)`. Proved by induction on the length `k ≤ n` of a prefix
of the fold (`Fin.castLE`), the stack type fixed; the induction step is the composition of the
prefix with the last step, read through the witnesses' fields (`val`, `deriv`), the last step's
tape found by `get_set_same`, the earlier ones untouched by `get_set_other`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (AdjointSpace HasAdjoint hasAdjoint_id)

universe u

/-- Storage `S` for `n` tapes of type `τ`: `set s i t` writes step `i`'s tape, `get s i` reads it,
`empty` is the storage before the forward pass. -/
class TapeStack (τ : Type u) (n : ℕ) (S : outParam (Type u)) where
  /-- The storage before any write. -/
  empty : S
  /-- Write the tape of step `i`. -/
  set : S → Fin n → τ → S
  /-- Read the tape of step `i`. -/
  get : S → Fin n → τ
  /-- A read after the write of the same step. -/
  get_set_same : ∀ (s : S) (i : Fin n) (t : τ), get (set s i t) i = t
  /-- A write to another step leaves a read unchanged. -/
  get_set_other : ∀ (s : S) (i j : Fin n) (t : τ), i ≠ j → get (set s i t) j = get s j

namespace TapeStack

/-- Tapeless steps are stored nowhere. -/
instance instUnit {n : ℕ} : TapeStack PUnit.{u + 1} n PUnit.{u + 1} where
  empty := ⟨⟩
  set _ _ _ := ⟨⟩
  get _ _ := ⟨⟩
  get_set_same _ _ _ := rfl
  get_set_other _ _ _ _ _ := rfl

/-- A pair of tapes is stored as a pair of stacks (structure of arrays). -/
instance instProd {α β : Type u} {n : ℕ} {Sα Sβ : Type u} [TapeStack α n Sα] [TapeStack β n Sβ] :
    TapeStack (α × β) n (Sα × Sβ) where
  empty := (empty α n, empty β n)
  set s i t := (set s.1 i t.1, set s.2 i t.2)
  get s i := (get s.1 i, get s.2 i)
  get_set_same s i t := Prod.ext (get_set_same s.1 i t.1) (get_set_same s.2 i t.2)
  get_set_other s i j t h :=
    Prod.ext (get_set_other s.1 i j t.1 h) (get_set_other s.2 i j t.2 h)

end TapeStack

variable
  {K : Type*} [RCLike K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]

/-- `castLE` of a `castSucc` is the `castLE` from the shorter bound. -/
theorem Fin.castLE_castSucc_eq {k n : ℕ} (hk : k + 1 ≤ n) (i : Fin k) :
    Fin.castLE hk i.castSucc = Fin.castLE (Nat.le_of_succ_le hk) i := rfl

/-- `castLE` of `castSucc i` differs from `castLE` of `last`. -/
theorem Fin.castLE_castSucc_ne_castLE_last {k n : ℕ} (hk : k + 1 ≤ n) (i : Fin k) :
    Fin.castLE hk (Fin.last k) ≠ Fin.castLE hk i.castSucc := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castLE, Fin.val_last, Fin.val_castSucc] at this
  exact absurd this (Nat.ne_of_gt i.isLt)

/-- A read of the stack written by the first `k` steps, at a step among them. -/
theorem TapeStack.get_foldl_set_aux {τ S : Type u} {n : ℕ} [TapeStack τ n S] (t : Fin n → τ)
    (k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j.1 < k) :
    TapeStack.get (Fin.foldl k (fun s i => TapeStack.set s (Fin.castLE hk i) (t (Fin.castLE hk i)))
      (TapeStack.empty τ n)) j = t j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    by_cases h : j.1 = k
    · have e : j = Fin.castLE hk (Fin.last k) := Fin.ext h
      subst e
      exact TapeStack.get_set_same _ _ _
    · have e : Fin.castLE hk (Fin.last k) ≠ j := fun e => h (by rw [← e]; rfl)
      rw [TapeStack.get_set_other _ _ _ _ e]
      exact ih (Nat.le_of_succ_le hk) (by omega)

/-- A read of the stack written by all the steps. -/
theorem TapeStack.get_foldl_set {τ S : Type u} {n : ℕ} [TapeStack τ n S] (t : Fin n → τ)
    (j : Fin n) :
    TapeStack.get (Fin.foldl n (fun s i => TapeStack.set s i (t i)) (TapeStack.empty τ n)) j = t j :=
  TapeStack.get_foldl_set_aux t n (Nat.le_refl n) j j.2

set_option linter.unusedVariables false in
/-- The tape rule of the first `k ≤ n` steps of the fold (`Fin.castLE`), the generalization the
induction needs: the stack type is that of all `n` steps. -/
theorem Fin.foldl.hasRevFDerivUpdate_stack_aux {n : ℕ}
    {τ₀ : Type*} (init : X → A) {initP : X → A × τ₀} {initB : τ₀ → A → X → X}
    (hinit : HasRevFDerivTapeUpdate K init τ₀ initP initB)
    {τ S : Type u} [TapeStack τ n S]
    (f : X → A → Fin n → A) {fP : Fin n → X × A → A × τ} {fB : Fin n → X → τ → A → X × A → X × A}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X × A => f xa.1 xa.2 i)
      (fun xa => let' (y, t) := fP i xa; (y, fB i xa.1 t)))
    (k : ℕ) (hk : k ≤ n) :
    HasRevFDerivUpdate K (fun x => Fin.foldl k (fun a i => f x a (Fin.castLE hk i)) (init x))
      (fun x =>
        let' (a₀, t₀) := initP x
        let' (a, s) := Fin.foldl k (fun (as : A × S) i =>
          let' (a, s) := as
          let' (b, t) := fP (Fin.castLE hk i) (x, a)
          (b, TapeStack.set s (Fin.castLE hk i) t)) (a₀, TapeStack.empty τ n)
        (a, fun da dx =>
          let' (dx, da) := Fin.foldr k (fun i (dxda : X × A) =>
            let' (dx, da) := dxda
            let' (dx, da) := fB (Fin.castLE hk i) x (TapeStack.get s (Fin.castLE hk i)) da (dx, 0)
            (dx, da)) (dx, da)
          initB t₀ da dx)) := by
  induction k with
  | zero =>
    simp only [Fin.foldl_zero, Fin.foldr_zero]
    exact hinit
  | succ k ih =>
    obtain ⟨hPv, dP, hPd, dP', hPa, hPu⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hFv, dF, hFd, dF', hFa, hFu⟩ := hf (Fin.castLE hk (Fin.last k))
    simp only [] at hPv hPu hFv hFu
    have hFu' := fun (x : X) (a : A) => hFu (x, a)
    simp only [] at hFu'
    have hget : ∀ (s : S) (t : τ) (i : Fin k),
        TapeStack.get (TapeStack.set s (Fin.castLE hk (Fin.last k)) t)
          (Fin.castLE (Nat.le_of_succ_le hk) i) =
          TapeStack.get s (Fin.castLE (Nat.le_of_succ_le hk) i) :=
      fun s t i => TapeStack.get_set_other _ _ _ _ (Fin.castLE_castSucc_ne_castLE_last hk i)
    simp only [Fin.foldl_succ_last, Fin.foldr_succ_last, Fin.castLE_castSucc_eq]
    refine ⟨fun x => ?_,
      fun x => (dF (x, Fin.foldl k (fun a i => f x a (Fin.castLE (Nat.le_of_succ_le hk) i))
        (init x))).comp ((ContinuousLinearMap.id K X).prod (dP x)),
      fun x => ?_,
      fun x => (ContinuousLinearMap.fst K X A).comp (dF' (x, Fin.foldl k
          (fun a i => f x a (Fin.castLE (Nat.le_of_succ_le hk) i)) (init x)))
        + (dP' x).comp ((ContinuousLinearMap.snd K X A).comp (dF' (x, Fin.foldl k
          (fun a i => f x a (Fin.castLE (Nat.le_of_succ_le hk) i)) (init x)))),
      fun x => ?_, fun x da dx => ?_⟩
    · simp only [hPv, hFv]
    · exact (hFd (x, _)).comp (f := fun x => (x, _)) x ((hasFDerivAt_id x).prodMk (hPd x))
    · have e : (fun dx => ((dF (x, Fin.foldl k
            (fun a i => f x a (Fin.castLE (Nat.le_of_succ_le hk) i)) (init x))).comp
            ((ContinuousLinearMap.id K X).prod (dP x))) dx) =
          fun dx => dF (x, Fin.foldl k (fun a i => f x a (Fin.castLE (Nat.le_of_succ_le hk) i))
            (init x)) (dx, dP x dx) := rfl
      refine HasAdjoint.congr_adj _ _ _
        (e ▸ HasAdjoint.comp (hFa (x, _)) (HasAdjoint.prodMk hasAdjoint_id (hPa x))) ?_
      funext da
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
    · simp only [hget, TapeStack.get_set_same, hPv, hFu', Prod.fst_add, Prod.snd_add,
        zero_add, hPu, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_assoc]

set_option linter.unusedVariables false in
/-- The accumulating tape rule of `Fin.foldl`: the tape is the initial value's beside a stack of
the steps' (`τ₀ × S`); the forward pass writes step `i`'s tape at `i`, the backward pass is
`Fin.foldr` reading them, step `n - 1` first. -/
theorem Fin.foldl.arg_initf.HasRevFDerivTapeUpdate_rule {n : ℕ}
    {τ₀ : Type*} (init : X → A) {initP : X → A × τ₀} {initB : τ₀ → A → X → X}
    (hinit : HasRevFDerivTapeUpdate K init τ₀ initP initB)
    {τ S : Type u} [TapeStack τ n S]
    (f : X → A → Fin n → A) {fP : Fin n → X × A → A × τ} {fB : Fin n → τ → A → X × A → X × A}
    (hf : ∀ i, HasRevFDerivTapeUpdate K (fun xa : X × A => f xa.1 xa.2 i) τ (fP i) (fB i)) :
    HasRevFDerivTapeUpdate K (fun x => Fin.foldl n (f x) (init x)) (τ₀ × S)
      (fun x =>
        let' (a₀, t₀) := initP x
        let' (a, s) := Fin.foldl n (fun (as : A × S) i =>
          let' (a, s) := as
          let' (b, t) := fP i (x, a)
          (b, TapeStack.set s i t)) (a₀, TapeStack.empty τ n)
        (a, (t₀, s)))
      (fun t da dx =>
        let' (t₀, s) := t
        let' (dx, da) := Fin.foldr n (fun i (dxda : X × A) =>
          let' (dx, da) := dxda
          let' (dx, da) := fB i (TapeStack.get s i) da (dx, 0)
          (dx, da)) (dx, da)
        initB t₀ da dx) :=
  Fin.foldl.hasRevFDerivUpdate_stack_aux init hinit f (fB := fun i _ => fB i) hf n le_rfl

set_option linter.unusedVariables false in
/-- The tape rule of `Fin.foldl`: the accumulating rule from the cotangent `0`. -/
theorem Fin.foldl.arg_initf.HasRevFDerivTape_rule {n : ℕ}
    {τ₀ : Type*} (init : X → A) {initP : X → A × τ₀} {initB : τ₀ → A → X → X}
    (hinit : HasRevFDerivTapeUpdate K init τ₀ initP initB)
    {τ S : Type u} [TapeStack τ n S]
    (f : X → A → Fin n → A) {fP : Fin n → X × A → A × τ} {fB : Fin n → τ → A → X × A → X × A}
    (hf : ∀ i, HasRevFDerivTapeUpdate K (fun xa : X × A => f xa.1 xa.2 i) τ (fP i) (fB i)) :
    HasRevFDerivTape K (fun x => Fin.foldl n (f x) (init x)) (τ₀ × S)
      (fun x =>
        let' (a₀, t₀) := initP x
        let' (a, s) := Fin.foldl n (fun (as : A × S) i =>
          let' (a, s) := as
          let' (b, t) := fP i (x, a)
          (b, TapeStack.set s i t)) (a₀, TapeStack.empty τ n)
        (a, (t₀, s)))
      (fun t da =>
        let' (t₀, s) := t
        let' (dx, da) := Fin.foldr n (fun i (dxda : X × A) =>
          let' (dx, da) := dxda
          let' (dx, da) := fB i (TapeStack.get s i) da (dx, 0)
          (dx, da)) (0, da)
        initB t₀ da dx) :=
  (Fin.foldl.arg_initf.HasRevFDerivTapeUpdate_rule init hinit f hf).toTape

set_option linter.unusedVariables false in
/-- The stack rule of `Fin.foldl`: the closure relation with one closure per call, not per step.
The step is an ordinary closure premise with a split (`TapeSplit`), so the forward pass writes the
tapes to a `TapeStack` and the backward pass reads them; `init` stays a closure, since it runs once.
The storage is decided by `TapeStack`'s instance search. Not a default rule: the tape loses on a
step that is one call on small tensors (`docs/design/tape.md`), so a program opts in. -/
theorem Fin.foldl.arg_initf.HasRevFDerivUpdate_stack_rule {n : ℕ} {X A : Type u}
    [NormedAddCommGroup X] [NormedSpace K X] [Inner K X] [AdjointSpace K X]
    [NormedAddCommGroup A] [NormedSpace K A] [Inner K A] [AdjointSpace K A]
    (init : X → A) {init' : X → A × (A → X → X)} (hinit : HasRevFDerivUpdate K init init')
    (f : X → A → Fin n → A) {f' : Fin n → X × A → A × (A → X × A → X × A)}
    (hf : ∀ i, HasRevFDerivUpdate K (fun xa : X × A => f xa.1 xa.2 i) (f' i))
    {τ S : Type u} [TapeStack τ n S]
    {fP : Fin n → X × A → A × τ} {fB : Fin n → X → τ → A → X × A → X × A}
    (hs : ∀ i, TapeSplit (f' i) Prod.fst (fP i) (fB i)) :
    HasRevFDerivUpdate K (fun x => Fin.foldl n (f x) (init x))
      (fun x =>
        let' (a₀, dinit) := init' x
        let' (a, s) := Fin.foldl n (fun (as : A × S) i =>
          let' (a, s) := as
          let' (b, t) := fP i (x, a)
          (b, TapeStack.set s i t)) (a₀, TapeStack.empty τ n)
        (a, fun da dx =>
          let' (dx, da) := Fin.foldr n (fun i (dxda : X × A) =>
            let' (dx, da) := dxda
            let' (dx, da) := fB i x (TapeStack.get s i) da (dx, 0)
            (dx, da)) (dx, da)
          dinit da dx)) :=
  Fin.foldl.hasRevFDerivUpdate_stack_aux (τ₀ := A → X → X) init
    (initP := init') (initB := fun t da dx => t da dx) hinit f
    (fun i => (hf i).ofSplit (hs i)) n le_rfl

end NumLeanAD
