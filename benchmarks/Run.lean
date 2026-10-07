module

import NumLeanAD
import NumLeanADTests.Bench.Synthesizers
meta import NumLeanADTests.Bench.Harness

open Lean NumLeanADTests.Bench

meta section

/-- The words of an environment variable, split at `sep`. -/
def envWords (var : String) (sep : String) : IO (Option (List String)) := do
  let some v ← IO.getEnv var | return none
  let ws := (v.splitOn sep).map (·.trimAscii.toString) |>.filter (· ≠ "")
  return if ws.isEmpty then none else some ws

#eval show MetaM Unit from do
  let names := (← envWords "BENCH_SYNTH" " ").getD ["fast"]
  let sizesEnv := (← envWords "BENCH_SIZES" " ").map fun ws => (ws.filterMap String.toNat?).toArray
  let modes := (← envWords "BENCH_MODES" " ").getD ["forward", "reverse"]
  let fams ← envWords "BENCH_FAMILIES" ","
  for mode in modes do
    unless ["forward", "reverse"].contains mode do
      throwError "BENCH_MODES: unknown mode {mode} (forward, reverse)"
  let runBudget ← getRunBudget
  let budget := if (← IO.getEnv "BENCH_HEARTBEATS").isSome then
    s!", {runBudget},000 heartbeats per run" else ""
  let mut sections := #[]
  for name in names do
    let some synth := findSynthesizer? name
      | throwError "BENCH_SYNTH: unknown synthesizer {name} ({synthesizers.map (·.name)})"
    let sizes := sizesEnv.getD synth.defaultSizes
    let table ← runAll synth sizes modes fams
    -- the modes the synthesizer supports among the requested ones
    let ran := modes.filter fun m => (m == "forward" && synth.forward) || (m == "reverse" && synth.reverse)
    sections := sections.push s!"## {name}\n\nLean {Lean.versionString}, sizes {sizes}, \
      modes {", ".intercalate ran}, families {", ".intercalate (fams.getD ["all"])}{budget}. \
      {columnsNote}.\n\n{table}"
  IO.println ("\n\n".intercalate sections.toList)

end
