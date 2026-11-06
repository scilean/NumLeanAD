module

public import Lean

/-!
# Kernel check of a synthesized proof

`kernelCheck v` adds the theorem `v` synchronously, so that a kernel error is thrown at the call,
and drops it. A proof with `lcProof` in it (a test that closes the side conditions it is not about,
`lcProofSides`) goes in as an `unsafe` definition: the kernel type-checks its value all the same,
and the build reports no `sorry`.
-/

public section

namespace NumLeanADTests

open Lean

/-- Kernel-checks `v` without keeping it: a theorem, or an `unsafe` definition when its value uses
`lcProof`. -/
def kernelCheck (v : TheoremVal) : CoreM Unit :=
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <|
    if (v.value.find? (·.isConstOf ``lcProof)).isSome then
      .defnDecl { v with hints := .opaque, safety := .unsafe }
    else .thmDecl v

end NumLeanADTests
