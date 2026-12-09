/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanADKernel.Fwd.SmoothFree

/-!
# Staged loops with a symbolic number of statements

A staged loop (`for% a in [0:d] do …`, `for% e in group [0:n] do …`) is `Stmt.seqOf (List.ofFn …)`: a sequence of
`d` statements, with `d` any Lean number. For a symbolic `d` the checks of forward mode cannot walk or evaluate
it, so here they are for a sequence from its statements:

* `Stmt.Lemmas.smoothFree_seqOf`, `smoothFree_seqOf_ofFn`, `smoothFree_groupFor`;
* `Stmt.Lemmas.closed_seqOf`, `closed_seqOf_ofFn`, `closed_groupFor`.

`kernel_smooth_free` uses the first group, and `kernel_closed` the second.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean NumLean.Tensor

variable {S S' : Sig} {Γ Γ' : List Ty}

theorem Stmt.Lemmas.smoothFree_seqOf (rules : List PrimRule) :
    ∀ l : List (Stmt S Γ), (∀ s ∈ l, s.SmoothFree rules) → (Stmt.seqOf l).SmoothFree rules
  | [], _ => trivial
  | [s], h => h s (List.mem_singleton.mpr rfl)
  | s :: s' :: ss, h =>
    ⟨h s List.mem_cons_self, Stmt.Lemmas.smoothFree_seqOf rules (s' :: ss) fun t ht => h t (List.mem_cons_of_mem s ht)⟩

theorem Stmt.Lemmas.smoothFree_seqOf_ofFn (rules : List PrimRule) {n : Nat} (f : Fin n → Stmt S Γ)
    (h : ∀ i, (f i).SmoothFree rules) : (Stmt.seqOf (List.ofFn f)).SmoothFree rules :=
  Stmt.Lemmas.smoothFree_seqOf rules _ fun s hs => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact h i

theorem Stmt.Lemmas.smoothFree_groupFor (rules : List PrimRule) (lid : Expr S Γ .int) (L n : Nat)
    (body : Stmt S (.int :: Γ)) (hl : lid.SmoothFree rules) (hb : body.SmoothFree rules) :
    (Stmt.groupFor lid L n body).SmoothFree rules :=
  Stmt.Lemmas.smoothFree_seqOf_ofFn rules _ fun _ => ⟨⟨hl, trivial⟩, ⟨trivial, trivial⟩, hb, trivial⟩

theorem Stmt.Lemmas.closed_seqOf (σ : SMap S S') (acts : Nat → Bool) (m : VMap Γ Γ') :
    ∀ l : List (Stmt S Γ), (∀ s ∈ l, s.Closed σ acts m = true) → (Stmt.seqOf l).Closed σ acts m = true
  | [], _ => rfl
  | [s], h => h s (List.mem_singleton.mpr rfl)
  | s :: s' :: ss, h => by
    show (s.Closed σ acts m && (Stmt.seqOf (s' :: ss)).Closed σ acts m) = true
    rw [h s List.mem_cons_self,
      Stmt.Lemmas.closed_seqOf σ acts m (s' :: ss) fun t ht => h t (List.mem_cons_of_mem s ht)]
    rfl

theorem Stmt.Lemmas.closed_seqOf_ofFn (σ : SMap S S') (acts : Nat → Bool) (m : VMap Γ Γ') {n : Nat}
    (f : Fin n → Stmt S Γ) (h : ∀ i, (f i).Closed σ acts m = true) :
    (Stmt.seqOf (List.ofFn f)).Closed σ acts m = true :=
  Stmt.Lemmas.closed_seqOf σ acts m _ fun s hs => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact h i

theorem Stmt.Lemmas.closed_groupFor (σ : SMap S S') (acts : Nat → Bool) (m : VMap Γ Γ') (lid : Expr S Γ .int)
    (L n : Nat) (body : Stmt S (.int :: Γ)) (hb : body.Closed σ acts (m.keep .int) = true) :
    (Stmt.groupFor lid L n body).Closed σ acts m = true :=
  Stmt.Lemmas.closed_seqOf_ofFn σ acts m _ fun _ => by
    show (true && (body.Closed σ acts (m.keep .int) && true)) = true
    rw [hb]
    rfl

/-- `kernel_smooth_free` through staged loops with a symbolic number of statements. -/
macro_rules
  | `(tactic| kernel_smooth_free) =>
    `(tactic| repeat' (first
      | trivial
      | rfl
      | (apply Stmt.Lemmas.smoothFree_groupFor)
      | (apply Stmt.Lemmas.smoothFree_seqOf_ofFn)
      | (refine Fin.cases ?_ ?_)
      | (exact fun i => Fin.elim0 i)
      | (intro _)
      | constructor))

/-- Closes `k.Closed pa ba rules acts = true` by walking the program, through staged loops with a symbolic
number of statements; the parts without them are evaluated. For a program with symbolic sizes `acts` has to be
given (the analysis `Kernel.activity` cannot run on it): `fun _ => true` makes every variable active. -/
macro "kernel_closed" : tactic =>
  `(tactic| repeat' (first
    | rfl
    | (apply Stmt.Lemmas.closed_groupFor)
    | (apply Stmt.Lemmas.closed_seqOf_ofFn)
    | (intro _)
    | (refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩)))

end NumLean.KernelLang
