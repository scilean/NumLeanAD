import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-march=native"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.34.1"

require NumLean from "../NumLean"

@[default_target] lean_lib «NumLeanAD» where
  roots := #[`NumLeanAD]
  globs := #[Glob.one `NumLeanAD]

@[default_target] lean_lib «NumLeanADTests» where
  roots := #[`Tests]
  globs := #[Glob.one `Tests]
