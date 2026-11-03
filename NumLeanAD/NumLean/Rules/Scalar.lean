module

public import NumLeanAD.NumLean.Basic
public import NumLeanAD.NumLean.SimpAttr

/-!
# Scalar normalization of a synthesized derivative

The engine's scalar rules (`HMul.hMul.arg_a0a1.*`, …) are stated over `[RCLike K]` and write
`conj y • dy` for the pullback through a product. At a NumLean real scalar `R` with
`letI := rclikeOfRCOps R`, `conj` is the identity (`LawfulROps.star_eq`) and `•` on `R` is `*`, and
neither `starRingEnd` nor `Mul.toSMul` has an operations-tier counterpart, so `assuming` could not
free the result of the lawful assumptions (`starRingEnd R` needs `CommSemiring R`). The `ops_simp`
set rewrites them away inside `rewrite_by`: `simp only [revFDeriv_simproc, ops_simp]`. It also
drops the `0 + dx` of the first update of an accumulator and the `x * 1` of the seed `dy = 1`.
-/

@[expose] public section

namespace NumLeanAD

open NumLean (ROps ToReal LawfulROps rclikeOfRCOps)

variable {R : Type} [ROps R] [ToReal R] [LawfulROps R]

/-- Conjugation is the identity on a NumLean real scalar. -/
@[ops_simp]
theorem conj_eq_self (c : R) : letI := rclikeOfRCOps R; (starRingEnd R) c = c :=
  LawfulROps.star_eq c

attribute [ops_simp] smul_eq_mul mul_one one_mul zero_add add_zero

end NumLeanAD
