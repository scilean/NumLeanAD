module

public import NumLeanAD.AD.Tape.Stack

/-!
# Tape stacks by reference

`TapeStack.instVector`: the `n` tapes of a fold kept in a `Vector τ n`, each slot a reference to
the step's tape as the forward pass built it, no copy. The dense stacks (`Tensor τ (Fin n)`,
`NumLeanAD/NumLean/Tape/Stack.lean`) copy a tensor tape into the slab at `set` and out of it at
`get`; when a step's tape is a large tensor the two copies can cost more than the step, and this
instance stores the pointer instead (`Vector.set`, `Vector.get`, a boxed array of `n` references).
The laws are `Vector.getElem_set_self`/`Vector.getElem_set_ne`. The priority is below the dense
instance's (`low`): it is the fallback for a tape type with no flat representation, and a program
selects it for a tensor tape with `letI`.
-/

@[expose] public section

namespace NumLeanAD

universe u

/-- `n` tapes of `τ` by reference, `empty` the vector of zeros. -/
instance (priority := 50) TapeStack.instVector {τ : Type u} [Zero τ] {n : ℕ} :
    TapeStack τ n (Vector τ n) where
  empty := Vector.replicate n 0
  set s i t := s.set i.1 t i.2
  get s i := s[i.1]
  get_set_same _ i _ := Vector.getElem_set_self i.2
  get_set_other _ i j _ h := Vector.getElem_set_ne i.2 j.2 (fun e => h (Fin.ext e))

end NumLeanAD
