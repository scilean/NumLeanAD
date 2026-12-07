/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.HasVecFwdFDeriv.Basic

/-!
# Sparse batches of tangents

A batch of tangents of `X` over `n` directions in which most directions vanish: the stored
`(direction, value)` entries, sorted by direction (`SparseRep n X`), denoting the batch
`i ↦ Σ` of the values stored at `i` (`SparseRep.toFun`). Its operations (`BatchOps`): the sum is the
sorted merge, `-` and the scaling a `map` over the stored values; they need only `+`, `-`, `•` of
`X`, so a sparse batch of `Float64` tangents runs. Vectorized forward mode reads a batch only
through its columns (`VecTangent.col`), whose laws hold here; two representations of one batch (a
stored zero, an unmerged entry) are harmless, there is no canonical form. Not `VecTangent.Ext`:
`vecFwdFDeriv` (the function by choice) needs a batch determined by its columns; the relation
`HasVecFwdFDeriv` and `data_synth` do not.

The batch index is `SparseDir n` (a direction), so that `VecTangent K (SparseDir n) X
(SparseRep n X)` holds for every `X` beside the dense batches of `Tensor`. Where it pays: `ht`,
whose bone transforms move only under the parameters of their ancestors (about 5 of 26 directions).
`docs/design/vectorized.md`.
-/

@[expose] public section

namespace NumLeanAD

/-- A direction of a sparse batch: the batch index of `SparseRep n X`. -/
structure SparseDir (n : ℕ) where
  toFin : Fin n
  deriving DecidableEq

/-- A representation of a sparse batch: the stored `(direction, value)` entries. -/
abbrev SparseRep (n : ℕ) (X : Type) := List (Fin n × X)

namespace SparseRep

variable {n : ℕ} {X Y : Type}

section Ops

variable [Add X]

/-- The sum: the merge of two lists sorted by direction, equal directions combined. -/
def merge : SparseRep n X → SparseRep n X → SparseRep n X
  | [], b => b
  | p :: as, [] => p :: as
  | p :: as, q :: bs =>
    if p.1 < q.1 then p :: merge as (q :: bs)
    else if q.1 < p.1 then q :: merge (p :: as) bs
    else (p.1, p.2 + q.2) :: merge as bs
termination_by a b => a.length + b.length

/-- The batch denoted: at `i`, the sum of the values stored at `i`. -/
def toFun [Zero X] (s : SparseRep n X) (i : Fin n) : X :=
  (List.map (fun p : Fin n × X => if p.1 = i then p.2 else 0) s).sum

theorem merge_nil_left (b : SparseRep n X) : merge [] b = b := by simp only [merge]

theorem merge_nil_right (a : SparseRep n X) : merge a [] = a := by
  cases a <;> simp only [merge]

end Ops

/-- A function of the stored values (linear: an additive map). -/
def map (g : X → Y) (s : SparseRep n X) : SparseRep n Y := List.map (fun p => (p.1, g p.2)) s

/-- Every direction stored: the dense batch of the given columns. -/
def ofFn (v : Fin n → X) : SparseRep n X := (List.finRange n).map fun i => (i, v i)

variable [AddCommMonoid X] [AddCommMonoid Y]

@[simp] theorem toFun_nil (i : Fin n) : toFun ([] : SparseRep n X) i = 0 := rfl

@[simp] theorem toFun_cons (p : Fin n × X) (s : SparseRep n X) (i : Fin n) :
    toFun (p :: s) i = (if p.1 = i then p.2 else 0) + toFun s i := by
  simp [toFun]

theorem toFun_merge (a b : SparseRep n X) (i : Fin n) :
    toFun (merge a b) i = toFun a i + toFun b i := by
  fun_induction merge a b with
  | case1 b => simp
  | case2 p as => simp
  | case3 p as q bs h ih => simp only [toFun_cons, ih]; abel
  | case4 p as q bs h1 h2 ih => simp only [toFun_cons] at ih ⊢; rw [ih]; abel
  | case5 p as q bs h1 h2 ih =>
    have e : p.1 = q.1 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    simp only [toFun_cons, ih, e]
    split_ifs <;> abel

theorem toFun_map (g : X →+ Y) (s : SparseRep n X) (i : Fin n) :
    toFun (map g s) i = g (toFun s i) := by
  induction s with
  | nil => simp [map]
  | cons p s ih =>
    simp only [map, List.map_cons, toFun_cons] at ih ⊢
    rw [ih, map_add]
    split_ifs <;> simp

theorem toFun_ofFn (v : Fin n → X) (i : Fin n) : toFun (ofFn v) i = v i := by
  simp only [toFun, ofFn, List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def (fun j => if j = i then v j else 0), Finset.sum_ite_eq']
  simp

/-- A map by an additive function. -/
theorem toFun_map' (g : X → Y) (hg : ∀ a b, g (a + b) = g a + g b) (hg0 : g 0 = 0)
    (s : SparseRep n X) (i : Fin n) : toFun (map g s) i = g (toFun s i) :=
  toFun_map ⟨⟨g, hg0⟩, hg⟩ s i

/-- A direction no entry stores. -/
theorem toFun_eq_zero (s : SparseRep n X) (i : Fin n) (h : ∀ p ∈ s, p.1 ≠ i) : toFun s i = 0 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [toFun_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp [h p List.mem_cons_self]

/-- Distinct directions, each stored once. -/
theorem toFun_map_dirs (dirs : List (Fin n)) (hd : dirs.Nodup) (g : Fin n → X) (i : Fin n) :
    toFun (dirs.map fun d => (d, g d)) i = if i ∈ dirs then g i else 0 := by
  induction dirs with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, toFun_cons, ih (List.nodup_cons.1 hd).2]
    by_cases e : d = i
    · subst e; simp [(List.nodup_cons.1 hd).1]
    · simp [e, Ne.symm e]

/-- Two representations of the same batch. -/
instance setoid : Setoid (SparseRep n X) where
  r a b := toFun a = toFun b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

end SparseRep



/-- A sparse batch of tangents: a representation (`SparseRep`) as the batch type of vectorized
forward mode. A `def`, not an `abbrev`: the engine's rule patterns unfold reducible definitions, the
batch types it synthesizes from `VecTangent` do not, so the batch must not be a reducible name for
`List`. -/
def SparseBatch (n : ℕ) (X : Type) := SparseRep n X

instance {n : ℕ} {X : Type} [Repr X] : Repr (SparseBatch n X) :=
  inferInstanceAs (Repr (List (Fin n × X)))

namespace SparseBatch

open SparseRep

variable {n : ℕ} {X Y : Type}

/-- The batch denoted. -/
def toFun [Add X] [Zero X] (s : SparseBatch n X) (i : Fin n) : X := SparseRep.toFun (n := n) s i

/-- A function of the stored values. -/
def map (g : X → Y) (s : SparseBatch n X) : SparseBatch n Y := SparseRep.map (n := n) g s

/-- Every direction stored. -/
def ofFn (v : Fin n → X) : SparseBatch n X := SparseRep.ofFn v

theorem toFun_map [AddCommGroup X] [AddCommGroup Y] (g : X → Y)
    (hg : ∀ a b, g (a + b) = g a + g b) (s : SparseBatch n X) (i : Fin n) :
    toFun (map g s) i = g (toFun s i) :=
  SparseRep.toFun_map' g hg (by simpa using hg 0 0) s i

/-- The operations of a sparse batch: the merge, `map`s. They take the normed structure of `X`
(not its `Add`, `Neg`): the rules' instances and the engine's (from `vecTangent`'s `outParam`) are
then the same terms; `ops_simp` turns them into `merge`/`map` over `X`'s operations
(`Rules/NumLean/VecFwdSparse.lean`). -/
instance batchOps [NormedAddCommGroup X] : BatchOps (SparseBatch n X) where
  add := merge
  zero := []
  neg := map Neg.neg
  sub a b := merge a (map Neg.neg b)

/-- The scaling: a `map`. -/
instance {K : Type} [NormedField K] [NormedAddCommGroup X] [NormedSpace K X] :
    SMul K (SparseBatch n X) := ⟨fun c => map (c • ·)⟩

theorem toFun_add [NormedAddCommGroup X] (a b : SparseBatch n X) (i : Fin n) :
    toFun (a + b) i = toFun a i + toFun b i :=
  SparseRep.toFun_merge (n := n) a b i

section VecTangent

variable {K : Type} [RCLike K] [NormedAddCommGroup X] [NormedSpace K X]

theorem toFun_neg' (s : SparseBatch n X) (i : Fin n) : toFun (map Neg.neg s) i = -toFun s i :=
  SparseRep.toFun_map (-AddMonoidHom.id X) s i

/-- A sparse batch is a batch of tangents: column `d` is the tangent of direction `d`; the batch of
given columns stores every direction. -/
instance (priority := low) vecTangent : VecTangent K (SparseDir n) X (SparseBatch n X) where
  col s d := toFun s d.toFin
  ofCols v := ofFn fun i => v ⟨i⟩
  col_zero _ := rfl
  col_add a b d := SparseRep.toFun_merge (n := n) a b d.toFin
  col_neg a d := toFun_neg' a d.toFin
  col_sub a b d := (SparseRep.toFun_merge (n := n) a (map Neg.neg b) d.toFin).trans
    ((congrArg (toFun (n := n) a d.toFin + ·) (toFun_neg' b d.toFin)).trans (sub_eq_add_neg _ _).symm)
  col_smul c a d := SparseRep.toFun_map (DistribSMul.toAddMonoidHom X c) a d.toFin
  col_ofCols _ d := SparseRep.toFun_ofFn _ d.toFin

/-- A scalar batch times a vector: the stored scalars scale the vector. -/
instance (priority := low) vecSpread {Y : Type} [NormedAddCommGroup Y] [NormedSpace K Y] :
    VecTangent.VecSpread K (SparseDir n) (SparseBatch n K) Y (SparseBatch n Y) where
  spread a z := map (fun c : K => c • z) a
  col_spread a z d := by
    show SparseRep.toFun (SparseRep.map (fun c : K => c • z) a) d.toFin = _
    exact SparseRep.toFun_map (AddMonoidHom.mk' (fun c : K => c • z) fun a b => add_smul a b z) a d.toFin

end VecTangent

end SparseBatch

end NumLeanAD
