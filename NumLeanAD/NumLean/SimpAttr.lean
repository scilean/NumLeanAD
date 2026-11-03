module

public meta import Lean

/-!
# `@[ops_simp]`: the attribute

The simp set that brings a synthesized derivative at a lawful real scalar `R` (`letI :=
rclikeOfRCOps R`) to its operations-tier form: `conj x = x`, `a • b = a * b` on scalars, and the
units `x * 1`, `1 * x` the engine leaves at the seed `dy = 1`. Registered apart from
`Rules/Scalar.lean` because an attribute declared by `initialize` is available only to the modules
that import this one; the lemmas are tagged there.
-/

public meta section

register_simp_attr ops_simp
