/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLeanAD.AD.Tape.Stack

/-!
# Tape stacks by reference

`TapeStack.vector`: the `n` tapes of a fold kept in a `Vector τ n`, each slot a reference to the
step's tape as the forward pass built it, no copy. The dense stacks (`Tensor τ (Fin n)`,
`NumLeanAD/Rules/NumLean/Tape/Stack.lean`) copy a tensor tape into the slab at `set` and out of it at
`get`; when a step's tape is a large tensor the two copies can cost more than the step, and this
storage keeps the pointer instead (`Vector.set`, `Vector.get`, a boxed array of `n` references).
The laws are `Vector.getElem_set_self`/`Vector.getElem_set_ne`.

It is a definition, not a global instance: with `S` an output of the class, an instance search
through a product of tapes takes the first answer that completes, and a low-priority fallback was
seen to win over `TapeStack.instProd` deep inside a product (the stack of a product of ten tensors
came out as six slabs and one `Vector`), so a program selects it with
`letI : TapeStack τ n (Vector τ n) := TapeStack.vector`.
-/

@[expose] public section

namespace NumLeanAD

universe u

/-- The vector of zeros, the `empty` of a by-reference stack. -/
instance Vector.instZero {τ : Type u} [Zero τ] {n : ℕ} : Zero (Vector τ n) :=
  ⟨Vector.replicate n 0⟩

/-- `n` tapes of `τ` by reference, `empty` the vector of zeros; selected with `letI`. -/
@[instance_reducible] def TapeStack.vector {τ : Type u} [Zero τ] {n : ℕ} :
    TapeStack τ n (Vector τ n) where
  empty := 0
  set s i t := s.set i.1 t i.2
  get s i := s[i.1]
  get_set_same _ i _ := Vector.getElem_set_self i.2
  get_set_other _ i j _ h := Vector.getElem_set_ne i.2 j.2 (fun e => h (Fin.ext e))

end NumLeanAD
