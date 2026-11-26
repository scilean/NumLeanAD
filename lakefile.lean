import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

-- NumLean's `kernel-port` at 914bfce7 (the fourth pass of the device kernels), which holds the kernel language
-- (`NumLean/Kernel/`).
require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "fb851c2f766b6be0f00774a761266f769cd6fc18"

/-- The library: the AD engine, the rules for NumLean's `Tensor`, `autodiff`, `derive_ad_structure`
and the derivative notation. -/
@[default_target] lean_lib «NumLeanAD» where
  roots := #[`NumLeanAD]
  globs := #[Glob.one `NumLeanAD]

/-- Forward and reverse AD of the kernels of NumLean's kernel language (`NumLean/Kernel/`, the namespace
`NumLean.KernelLang`; it was the repository NumLeanKernel). Imports `NumLeanAD` and the kernel language. -/
@[default_target] lean_lib «NumLeanADKernel» where
  roots := #[`NumLeanADKernel]
  globs := #[Glob.andSubmodules `NumLeanADKernel]

/-- The derivative launches on an OpenCL device against the host (`Tests/NumLeanADKernelDevice.lean`). Not a default
target, and **it does not build on the branch `kernel-port`**: it needs the OpenCL backend of the kernel language
(NumLeanOpenCL and the old `NumLeanKernelOpenCL`), which is not ported to NumLean's `kernel-port` yet. The source
is kept (renamed to the new kernel language, the import of the backend as it was) and builds again when the
backend is a dependency. -/
lean_lib «NumLeanADKernelDevice» where
  srcDir := "Tests"

@[default_target] lean_lib «NumLeanADTests» where
  srcDir := "Tests"
  roots := #[`NumLeanADTests]
  globs := #[Glob.one `NumLeanADTests]

@[default_target] lean_lib «NumLeanADNumLeanTests» where
  srcDir := "Tests"
  roots := #[`NumLeanADNumLeanTests]
  globs := #[Glob.one `NumLeanADNumLeanTests]

/-- GradBench primals over NumLean's `Tensor`: `hello`, `llsq`, `lse`, `ode`, `det`, `kmeans`, `gmm`,
`lstm`, `ba`, `ht`, `particle`, `saddle`; see `Benchmarks/GRADBENCH.md`. -/
lean_lib «NumLeanADGradBench» where
  srcDir := "Benchmarks"
  -- the `Float64` fast paths launch kernels compiled by `@[kernel_extern]` inside the C of their
  -- modules; `#eval` in the reference tests calls them through the library's shared library
  precompileLibrary := true
  roots := #[`NumLeanADGradBench]
  globs := #[Glob.one `NumLeanADGradBench]

/-- Reference checks of the twelve GradBench primals at `Float64` against
`Benchmarks/gradbench/reference`, pinned with `#guard_msgs`; not a default target
(`lake build NumLeanADGradBenchTests`). -/
lean_lib «NumLeanADGradBenchTests» where
  srcDir := "Tests"
  roots := #[`NumLeanADGradBenchTests]
  globs := #[Glob.one `NumLeanADGradBenchTests]

/-- The GradBench tool `scilean` (JSON-lines protocol on stdin/stdout); see
`Benchmarks/NumLeanADGradBenchTool.lean` and `Benchmarks/scripts/gradbench_run.py`. -/
lean_exe «gradbench» where
  srcDir := "Benchmarks"
  root := `NumLeanADGradBenchTool
  -- NumLean's native kernels are a shared library; find it from the binary's own location
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- Compiled timing of the primals on the reference inputs; see `Benchmarks/NumLeanADGradBenchTime.lean`. -/
lean_exe «gradbench-time» where
  srcDir := "Benchmarks"
  root := `NumLeanADGradBenchTime
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- Per-element cost of `Tensor.ofFn`, `getElem` and `dot` on `Float64` against raw `FloatArray`
loops; imports `NumLean` only. See `Benchmarks/NumLeanADMicroBench.lean`. -/
lean_exe «microbench» where
  srcDir := "Benchmarks"
  root := `NumLeanADMicroBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- The hand-written tape-form gradients against the closure form on the `llsq` and `ode` reference
inputs; see `Benchmarks/NumLeanADTapeBench.lean`. -/
lean_exe «tapebench» where
  srcDir := "Benchmarks"
  root := `NumLeanADTapeBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- NumLean's index paths (`Fin`, `Nat`, `Idx64` loops and reads, `ofFn` over a product, `setElem`)
against raw `USize` loops; imports `NumLean` only. See `Benchmarks/FinIndexBench.lean`. -/
lean_exe «finindexbench» where
  srcDir := "Benchmarks"
  root := `FinIndexBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]
