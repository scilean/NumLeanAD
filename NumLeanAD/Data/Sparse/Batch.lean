module

public import NumLeanAD.AD.HasVecFwdFDeriv.Basic

/-!
# Sparse batches of tangents

A batch of tangents of `X` over `n` directions in which most directions vanish: the stored
`(direction, value)` entries, sorted by direction, and the batch they denote, `i ↦ Σ` of the values
stored at `i` (`SparseRep.toFun`). `SparseBatch n X` is the quotient of the representations by the
batch they denote: a lawful vector space (stored zeros and unmerged entries are harmless, there is
no canonical form to maintain), normed by the dense form (`NormedAddCommGroup.induced`). At runtime
a quotient is its representative: the sum is the sorted merge, a scaling or any linear map a `map`
over the stored values.

The batch index is `SparseDir n` (a direction), so that `VecTangent K (SparseDir n) X
(SparseBatch n X)` holds for every `X` beside the dense batches of `Tensor`, and vectorized forward
mode (`HasVecFwdFDeriv`) runs on it unchanged. Where it pays: `ht`, whose bone transforms move only
under the parameters of their ancestors (about 5 of 26 directions). `ai/notes/sparse.md`.
-/

@[expose] public section

namespace NumLeanAD

/-- A direction of a sparse batch: the batch index of `SparseBatch n X`. -/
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

end Ops

/-- A function of the stored values (linear: an additive map). -/
def map (g : X → Y) (s : SparseRep n X) : SparseRep n Y := List.map (fun p => (p.1, g p.2)) s

/-- Every direction stored: the dense batch of the given columns. -/
def ofFn (v : Fin n → X) : SparseRep n X := (List.finRange n).map fun i => (i, v i)

variable [AddCommMonoid X] [AddCommMonoid Y]

/-- The batch denoted: at `i`, the sum of the values stored at `i`. -/
def toFun (s : SparseRep n X) (i : Fin n) : X := (List.map (fun p : Fin n × X => if p.1 = i then p.2 else 0) s).sum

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

/-- Two representations of the same batch. -/
instance setoid : Setoid (SparseRep n X) where
  r a b := toFun a = toFun b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

end SparseRep

/-- A sparse batch of tangents of `X` over `n` directions: the representations up to the batch
they denote. -/
def SparseBatch (n : ℕ) (X : Type) [AddCommGroup X] := Quotient (SparseRep.setoid (n := n) (X := X))

namespace SparseBatch

open SparseRep

variable {n : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- The batch from a representation. -/
def mk (s : SparseRep n X) : SparseBatch n X := Quotient.mk _ s

/-- The dense form: at `i`, the tangent of direction `i`. -/
def toFun (a : SparseBatch n X) : Fin n → X := Quotient.lift SparseRep.toFun (fun _ _ h => h) a

@[simp] theorem toFun_mk (s : SparseRep n X) : toFun (mk s) = SparseRep.toFun s := rfl

theorem toFun_injective : Function.Injective (toFun : SparseBatch n X → Fin n → X) := by
  intro a b h
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound h

/-- A linear map of the stored values. -/
def map (g : X →+ Y) (a : SparseBatch n X) : SparseBatch n Y :=
  Quotient.map (SparseRep.map g) (fun a b h => by
    show SparseRep.toFun _ = SparseRep.toFun _
    funext i; rw [toFun_map, toFun_map, congrFun h i]) a

@[simp] theorem toFun_map' (g : X →+ Y) (a : SparseBatch n X) (i : Fin n) :
    toFun (map g a) i = g (toFun a i) := by
  induction a using Quotient.ind
  exact SparseRep.toFun_map g _ i

instance : Zero (SparseBatch n X) := ⟨mk []⟩
instance : Add (SparseBatch n X) := ⟨Quotient.map₂ merge (fun a a' ha b b' hb => by
  show SparseRep.toFun _ = SparseRep.toFun _
  funext i; rw [toFun_merge, toFun_merge, congrFun ha i, congrFun hb i])⟩
instance : Neg (SparseBatch n X) := ⟨map (-AddMonoidHom.id X)⟩
instance : Sub (SparseBatch n X) := ⟨fun a b => a + -b⟩
instance : SMul ℕ (SparseBatch n X) := ⟨fun k => map (DistribSMul.toAddMonoidHom X k)⟩
instance : SMul ℤ (SparseBatch n X) := ⟨fun k => map (DistribSMul.toAddMonoidHom X k)⟩

@[simp] theorem toFun_zero : toFun (0 : SparseBatch n X) = 0 := rfl

@[simp] theorem toFun_add (a b : SparseBatch n X) : toFun (a + b) = toFun a + toFun b := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  funext i
  exact toFun_merge _ _ i

@[simp] theorem toFun_neg (a : SparseBatch n X) : toFun (-a) = -toFun a := by
  funext i; exact toFun_map' _ a i

@[simp] theorem toFun_sub (a b : SparseBatch n X) : toFun (a - b) = toFun a - toFun b := by
  show toFun (a + -b) = _
  rw [toFun_add, toFun_neg, sub_eq_add_neg]

@[simp] theorem toFun_nsmul (k : ℕ) (a : SparseBatch n X) : toFun (k • a) = k • toFun a := by
  funext i; exact toFun_map' _ a i

@[simp] theorem toFun_zsmul (k : ℤ) (a : SparseBatch n X) : toFun (k • a) = k • toFun a := by
  funext i; exact toFun_map' _ a i

instance : AddCommGroup (SparseBatch n X) :=
  toFun_injective.addCommGroup _ toFun_zero toFun_add toFun_neg toFun_sub
    (fun a k => toFun_nsmul k a) (fun a k => toFun_zsmul k a)

/-- The dense form as an additive map. -/
def toFunHom : SparseBatch n X →+ (Fin n → X) where
  toFun := toFun
  map_zero' := toFun_zero
  map_add' := toFun_add

section Module

variable {K : Type} [Semiring K] [Module K X]

instance : SMul K (SparseBatch n X) := ⟨fun c => map (DistribSMul.toAddMonoidHom X c)⟩

@[simp] theorem toFun_smul (c : K) (a : SparseBatch n X) : toFun (c • a) = c • toFun a := by
  funext i; exact toFun_map' _ a i

instance : Module K (SparseBatch n X) :=
  toFun_injective.module K toFunHom toFun_smul

/-- The dense form as a linear map. -/
def toFunLin : SparseBatch n X →ₗ[K] (Fin n → X) where
  toFun := toFun
  map_add' := toFun_add
  map_smul' := toFun_smul

end Module

end SparseBatch

/-! ### The norm, from the dense form -/

namespace SparseBatch

variable {K : Type} [RCLike K] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace K X]

noncomputable instance : NormedAddCommGroup (SparseBatch n X) :=
  NormedAddCommGroup.induced (SparseBatch n X) (Fin n → X) (toFunHom (n := n) (X := X))
    toFun_injective

noncomputable instance : NormedSpace K (SparseBatch n X) :=
  NormedSpace.induced K (SparseBatch n X) (Fin n → X) (toFunLin (K := K) (n := n) (X := X))

/-! ### A batch of tangents -/

/-- A sparse batch is a batch of tangents: column `d` is the tangent of direction `d`; the batch of
given columns stores every direction. -/
instance (priority := low) vecTangent : VecTangent K (SparseDir n) X (SparseBatch n X) where
  col a d := toFun a d.toFin
  ofCols v := mk (SparseRep.ofFn fun i => v ⟨i⟩)
  col_add a b d := by rw [toFun_add]; rfl
  col_smul c a d := by rw [toFun_smul]; rfl
  col_ofCols v d := SparseRep.toFun_ofFn _ d.toFin
  ext a b h := toFun_injective (funext fun i => h ⟨i⟩)

/-- A scalar batch times a vector: the stored scalars scale the vector. -/
instance (priority := low) vecSpread {Y : Type} [NormedAddCommGroup Y] [NormedSpace K Y] :
    VecTangent.VecSpread K (SparseDir n) (SparseBatch n K) Y (SparseBatch n Y) where
  spread a z := map (AddMonoidHom.mk' (fun c : K => c • z) fun a b => add_smul a b z) a
  col_spread a _ d := toFun_map' _ a d.toFin

end SparseBatch

end NumLeanAD
