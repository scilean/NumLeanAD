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

/-- `@[ops_simp]`: lemmas that bring a computed derivative to the plain arithmetic of the scalar.

Derivatives are computed in Mathlib's language (`RCLike R`: complex conjugation, scalar actions);
at a real scalar these are trivial and only obscure the program. `ops_simp` rewrites them away:
`conj x = x`, `a • b = a * b` on scalars, `x * 1`, `1 * x` (the seed `1` of a gradient). Run it
after the derivative: `simp only [revFDeriv_simproc, ops_simp]`; `@[autodiff]` does. -/
register_simp_attr ops_simp

/-- `@[for_all_simp]`: lemmas that bring a `for_all_fast` loop to the form the AD rules of loops
match.

A NumLean loop `Id.run do let mut s := s₀; for_all_fast h : i in 0...n do s := f s i; return s`
elaborates to a `do` block with `Id` wrappers and NumLean's `ForAllIn'.forAllIn'`. `for_all_simp`
removes the wrappers, states the loop as `forAllInAcc` (the accumulator first, the shape of the
loop rules), and turns a `Nat`-indexed read `x[i]` with `i < n` into the `Fin n` read. Run it
before differentiating a program with loops; `@[autodiff]` does. -/
register_simp_attr for_all_simp

/-- `@[ad_inline]`: unfold this helper when a function that uses it is differentiated.

`@[autodiff]` differentiates the body of the function it is put on, and by default it does not
look inside other definitions (each would need rules). Tag small helpers with `@[ad_inline]` and
`@[autodiff]` unfolds them first, then differentiates the result as one program:

```
@[ad_inline] def sigmoid (x : R) : R := 1 / (1 + ROps.exp (-x))

@[autodiff W]
def cell (W : R^[n]) (x : R^[n]) : R := sigmoid (W.dot x)   -- differentiated as `1 / (1 + exp …)`
```

The alternative is to make the helper a primitive of its own, `@[autodiff x] def sigmoid …`: its
derivative is then computed once and called. Prefer that for a helper with an expensive body or
many call sites, and `@[ad_inline]` for one-liners. -/
register_simp_attr ad_inline
