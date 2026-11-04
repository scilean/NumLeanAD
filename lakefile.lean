import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

require NumLean from git
  "git@github.com:scilean/NumLean.git" @ "v4.35.0"

@[default_target] lean_lib «NumLeanAD» where
  roots := #[`NumLeanAD]
  globs := #[Glob.one `NumLeanAD]

@[default_target] lean_lib «NumLeanADTests» where
  roots := #[`NumLeanADTests]
  globs := #[Glob.one `NumLeanADTests]

/-- The AD rules for NumLean's `Tensor`: the one library that imports NumLean. `Glob.one` on the
root, so that `lake build NumLeanAD` never compiles NumLean. -/
lean_lib «NumLeanADNumLean» where
  roots := #[`NumLeanADNumLean]
  globs := #[Glob.one `NumLeanADNumLean]

lean_lib «NumLeanADNumLeanTests» where
  roots := #[`NumLeanADNumLeanTests]
  globs := #[Glob.one `NumLeanADNumLeanTests]

/-- GradBench primals over NumLean's `Tensor`: `hello`, `llsq`, `lse`, `ode`, `det`, `kmeans`, `gmm`,
`lstm`, `ba`, `ht`, `particle`, `saddle`; see `benchmarks/GRADBENCH.md`. -/
lean_lib «NumLeanADGradBench» where
  roots := #[`NumLeanADGradBench]
  globs := #[Glob.one `NumLeanADGradBench]

/-- Reference checks of the twelve GradBench primals at `Float64` against
`benchmarks/gradbench/reference`, pinned with `#guard_msgs`; not a default target
(`lake build NumLeanADGradBenchTests`). -/
lean_lib «NumLeanADGradBenchTests» where
  roots := #[`NumLeanADGradBenchTests]
  globs := #[Glob.one `NumLeanADGradBenchTests]

/-- The GradBench tool `numlean` (JSON-lines protocol on stdin/stdout); see
`NumLeanADGradBenchTool.lean` and `scripts/gradbench_run.py`. -/
lean_exe «gradbench» where
  root := `NumLeanADGradBenchTool
  -- NumLean's native kernels are a shared library; find it from the binary's own location
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- Compiled timing of the primals on the reference inputs; see `NumLeanADGradBenchTime.lean`. -/
lean_exe «gradbench-time» where
  root := `NumLeanADGradBenchTime
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- Per-element cost of `Tensor.ofFn`, `getElem` and `dot` on `Float64` against raw `FloatArray`
loops; imports `NumLean` only. See `NumLeanADMicroBench.lean`. -/
lean_exe «microbench» where
  root := `NumLeanADMicroBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]

/-- The hand-written tape-form gradients against the closure form on the `llsq` and `ode` reference
inputs; see `NumLeanADTapeBench.lean`. -/
lean_exe «tapebench» where
  root := `NumLeanADTapeBench
  moreLinkArgs := #["-Wl,-rpath,$ORIGIN/../../packages/NumLean/.lake/build/lib"]
