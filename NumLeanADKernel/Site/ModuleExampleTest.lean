/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanADKernel.Site.ModuleExample
meta import NumLeanADKernel.Site.ModuleExample
meta import NumLean

/-!
# The derivatives of `Site/ModuleExample.lean`, run from a module that imports it

The values of the pullbacks at `Float64`: the launches that the preprocessor generated in the imported module are
visible here and compiled.
-/

open NumLean NumLeanADKernel.Site.ModuleExample

-- `∂/∂x_{i0} = 2 yᵢ x_{i0} wᵢ`, `∂/∂x_{i1} = yᵢ wᵢ`: at the rows `(1, 2)`, `(3, 4)`, `y = (2, 5)`, `w = (1, 10)`
/--
info: [4.000000,2.000000]
[300.000000,50.000000]
-/
#guard_msgs in
#eval
  let x : Float64^[2, 2] := ⊞ ij => (ij.1.val.toFloat * 2 + ij.2.val.toFloat + 1 : Float)
  (weighted.revDeriv (⊞[2.0, 5.0] : Float64^[2]) x).2 ⊞[1.0, 10.0]

-- `(2 xᵢ + 2 cos xᵢ) wᵢ`
/-- info: [2.000000,30.806046,316.770633] -/
#guard_msgs in
#eval (smooth.revDeriv (⊞[0.0, 1.0, 2.0] : Float64^[3])).2 ⊞[1.0, 10.0, 100.0]

-- `scaled` is not run here: its first site stays a launch of the compiled kernel of the site, which this library
-- does not link for the interpreter. `stages` in `Benchmarks/NumLeanADSiteBench.lean` runs such a program
-- compiled, against its specification.
