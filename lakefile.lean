import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "fd77f9cb93a0daec4689c08a7b2b1d2896dd0ab0"

-- Experiment (branch `exp/kernel-ad`): NumLeanKernel `main`. It pins NumLeanOpenCL, which pins the same NumLean.
require NumLeanKernel from git
  "git@github.com:scilean/NumLeanKernel.git" @ "e1a7af5cfccf8c42d7381178bffeb1868e6878c7"

/-- The library: the AD engine, the rules for NumLean's `Tensor`, `autodiff`, `derive_ad_structure`
and the derivative notation. -/
@[default_target] lean_lib «NumLeanAD» where
  roots := #[`NumLeanAD]
  globs := #[Glob.one `NumLeanAD]

/-- Experiment: forward and reverse AD of NumLeanKernel kernels. Imports `NumLeanAD` and `NumLeanKernel` (the
core, not the OpenCL backend). -/
@[default_target] lean_lib «NumLeanADKernel» where
  roots := #[`NumLeanADKernel]
  globs := #[Glob.andSubmodules `NumLeanADKernel]

/-- Experiment: the derivative launches on an OpenCL device against the host (`lake build NumLeanADKernelDevice`
runs them: it needs a device). Not a default target. -/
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
