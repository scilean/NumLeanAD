import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

-- NumLean's `kernel-port` at 247b9bed (562e1e6d with `device-tuning` merged, the tuning tables fixed at build time
-- and a launch without compiled code stopping the program unless `NUMLEAN_ALLOW_SEMANTICS=1`), which holds the
-- kernel language (`NumLean/Kernel/`).
require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "247b9bed6d20400a868d8e8a86dfb314e18ebca4"

-- NumLeanOpenCL's `kernel-port` at 5088965 (pins the same NumLean): the OpenCL backend of the kernel language
-- (`KernelOps (CL Float32)`, `KernelOps (CL Float64)`), used only by `NumLeanADKernelDevice` and
-- `kernelDeviceBench`. Lake has no per-target `require`: the package is fetched with the others, but nothing of
-- it is built unless a target that imports it is (no default target does; its native library is linked only into
-- its own precompiled modules and the executables that import them).
require NumLeanOpenCL from git
  "git@github.com:scilean/NumLeanOpenCL.git" @ "5088965b0332a1113866a204a8985821a3b37082"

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

/-- The derivative launches on an OpenCL device against the host (`Tests/NumLeanADKernelDevice.lean` and
`Tests/NumLeanADKernelDevice/`), checked at build time: not a default target, it needs an OpenCL device with
`cl_khr_fp64` (`lake build NumLeanADKernelDevice`). Imports NumLeanOpenCL. -/
lean_lib «NumLeanADKernelDevice» where
  srcDir := "Tests"
  roots := #[`NumLeanADKernelDevice]
  globs := #[Glob.andSubmodules `NumLeanADKernelDevice]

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

/-- The five-point nonlinear stencil `flux2` and its derivatives (the tangent, the pullback by the tape, by
forward runs per slot and by the one launch) on an OpenCL device (`CL Float64`, `CL Float32`, through
NumLeanOpenCL) against the host `Float64`; see `Benchmarks/KernelDeviceBench.lean`. Not a default target. -/
lean_exe «kernelDeviceBench» where
  srcDir := "Benchmarks"
  root := `KernelDeviceBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib",
    "-Wl,-rpath,$ORIGIN/../../packages/NumLeanOpenCL/.lake/build/lib"]

/-- NumLean's index paths (`Fin`, `Nat`, `Idx64` loops and reads, `ofFn` over a product, `setElem`)
against raw `USize` loops; imports `NumLean` only. See `Benchmarks/FinIndexBench.lean`. -/
lean_exe «finindexbench» where
  srcDir := "Benchmarks"
  root := `FinIndexBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]
