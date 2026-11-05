module

public meta import Lean

/-!
# `@[ops_simp]`, `@[for_all_simp]` and `@[ad_inline]`: the attributes

`ops_simp` is the simp set that brings a synthesized derivative at a lawful real scalar `R`
(`letI := rclikeOfRCOps R`) to its operations-tier form: `conj x = x`, `a • b = a * b` on scalars,
and the units `x * 1`, `1 * x` the engine leaves at the seed `dy = 1`.

`for_all_simp` is the simp set that brings a `for_all_fast` loop (`Rules/ForAllIn.lean`) to the
shape the engine's `forAllInAcc` rules match: the `Id` wrappers of the `do` block
(`Id.run`, `bind`, `pure`), `ForAllIn'.forAllIn'` as `forAllInAcc` (the accumulator first) and a
`Nat`-indexed read `x[i]` on `R^[n]` as the `Fin n` read it is.

`ad_inline` is the simp set of the small helpers a program is written with, which `autodiff`
unfolds into the primitive that calls them rather than differentiating them apart: `@[ad_inline] def
sigmoid …`. A helper with an expensive body or several callers is an `@[autodiff]` primitive instead.

Registered apart from the rules because an attribute declared by `initialize` is available only to
the modules that import this one; the lemmas are tagged where they are proved.
-/

public meta section

register_simp_attr ops_simp

register_simp_attr for_all_simp

register_simp_attr ad_inline
