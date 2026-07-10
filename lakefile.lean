import Lake
open Lake DSL System

package «NumLeanAD» where
  version := v!"0.1.0"
  moreLeancArgs := #["-march=native"]

require "lecopivo" / NumLean from git "https://github.com/lecopivo/NumLean"

lean_lib «NumLeanAD»

lean_exe «numleanad» where
  root := `Main
