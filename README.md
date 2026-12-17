# NumLeanAD

NumLeanAD is a Lean 4 library of automatic differentiation for programs written with NumLean's arrays (`Tensor`,
written `R^[n]`, `R^[m, n]`). A derivative is computed by a tactic, `data_synth`, which returns the derivative as a
program together with a proof that it is the derivative. As with NumLean, a program is written once, generic in the
scalar `R`: its derivative is proved correct at `R := ℝ` and runs at `R := Float64`.

```lean
variable {R Rs : Type} [RealModelOps R Rs]
set_default_scalar R

-- The gradient of x ↦ ⟪x, A x⟫, computed as a program generic in the scalar.
def gradQuad {n : ℕ} (A : R^[n, n]) (x : R^[n]) : R^[n] := ∇! (x' := x), x'.dot (A *ᵥ x')

-- At a lawful real scalar it is the gradient.
theorem gradQuad_spec [ToReal R] [LawfulRealModelOps R] {n : ℕ} (A : R^[n, n]) (x : R^[n]) :
    gradQuad A x = ∇ (x' := x), x'.dot (A *ᵥ x') := by
  unfold gradQuad
  conv => rhs; autodiff

#eval gradQuad (⊞ (ij : Fin 2 × Fin 2) => (ij.1.val * 2 + ij.2.val + 1 : Float64)) ⊞[1.0, 1.0]
-- [7.000000,13.000000]
```

The example is from `Tests/NumLeanADNumLeanTests/NotationTest.lean`, which also has the `open`s it needs.

## Features

- `data_synth`: forward mode (`HasFwdFDeriv`) and reverse mode (`HasRevFDeriv`, `HasRevFDerivUpdate`). The output
  keeps the sharing of the input program, and the kernel checks its proof in time about linear in the size of the
  program.
- Derivative rules for NumLean's `Tensor`: products, `dot`, reads and writes, `ofFn`, `for` loops, `exp`, `log`,
  `logSumExp`, small tensors, and others. Every rule is proved: the library has no `sorry`, `axiom` or
  `native_decide`, and a side condition that cannot be discharged fails instead of being assumed.
- `autodiff foo in x y`: a function of the user becomes a primitive with its own derivative programs and rules.
  `derive_ad_structure S` does the same for a structure.
- The notation `∂`, `∂>`, `<∂`, `∇`, and the forms `∂!`, `∂>!`, `<∂!`, `∇!` that compute the derivative.
- Experimental: vectorized forward mode and sparse tangents, reverse mode with an explicit tape, derivatives of
  monadic programs, and derivatives of the kernels of NumLean's kernel language (library `NumLeanADKernel`).
- The twelve [GradBench](https://github.com/gradbench/gradbench) benchmarks written over `Tensor`, and a GradBench
  tool that runs them.

## References

- [User manual](https://scilean.github.io/manual/Part-II___-Differentiation-_LPAR_NumLeanAD_RPAR_/)
- [Reference documentation](https://scilean.github.io/reference/NumLeanAD.html)
- [Announcement blog post](https://scilean.github.io/blog/001)
- [Performance comparisons](https://scilean.github.io/benchmarks/ad/) (GradBench, against hand-written C++)
- Related projects: [NumLean](https://github.com/scilean/NumLean), [NumLeanOpenCL](https://github.com/scilean/NumLeanOpenCL), [SciLean](https://github.com/scilean/SciLean) (where `data_synth` started)

## Usage

The easiest way to start is to fork the [example project](https://github.com/scilean/SciLeanExample). To add NumLeanAD to a Lake
project of your own, also set the compiler flags that NumLean needs:

```lean
-- lakefile.lean
package «my_pkg» where
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require NumLeanAD from git "https://github.com/scilean/NumLeanAD" @ "v4.37.0-rc2"
```

To build the library on its own:

```sh
git clone https://github.com/scilean/NumLeanAD
cd NumLeanAD
lake exe cache get
lake build
```

`lake build` builds the library, `NumLeanADKernel` and the two test libraries. The GradBench benchmarks are
`lake build NumLeanADGradBench NumLeanADGradBenchTests gradbench`.

## More information

This README is short on purpose: nobody reads them anyway. The rest is in `docs/`, starting with `docs/README.md`
(the design documents are in `docs/design/`); your AI already knows, because `AGENTS.md` points there.

## License

Copyright 2026 NumLeanAD contributors. Licensed under the Apache License, Version 2.0; see `LICENSE`.
