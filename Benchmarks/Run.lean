/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
  -- the load average at the start and at the end, so a reader can judge the absolute numbers
  let loadAvg : IO String := (do
    let s ← IO.FS.readFile "/proc/loadavg"
    let ws := s.splitOn " " |>.take 3
    return if ws.length == 3 then ", ".intercalate ws else "–") <|> pure "–"
  let load ← loadAvg
  let governor ← (do
    let s ← IO.FS.readFile "/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor"
    return if s.trimAscii.isEmpty then "–" else s.trimAscii.toString) <|> pure "–"
  let envText (var : String) : IO (Option String) := do
    return (← IO.getEnv var).map (·.trimAscii.toString) |>.filter (· ≠ "")
  let pinned := (← envText "BENCH_TASKSET").elim "" (s!", pinned to CPUs {·}")
  let reps ← getReps
  let repsNote := if reps == 3 then "" else s!", BENCH_REPS = {reps}"
  let deepMax ← getDeepMax
  let sectionName ← envText "BENCH_SECTION"
  let mut sections := #[]
  for name in names do
    let some synth := findSynthesizer? name
      | throwError "BENCH_SYNTH: unknown synthesizer {name} ({synthesizers.map (·.name)})"
    let sizes := sizesEnv.getD synth.defaultSizes
    let table ← runAll synth sizes modes fams
    let loadEnd ← loadAvg
    -- the modes the synthesizer supports among the requested ones
    let ran := modes.filter fun m => (m == "forward" && synth.forward) || (m == "reverse" && synth.reverse)
    -- `BENCH_SECTION` names the section of a run of one synthesizer
    let title := if names.length == 1 then sectionName.getD name else name
    sections := sections.push s!"## {title}\n\nLean {Lean.versionString}, sizes {sizes}, \
      modes {", ".intercalate ran}, families {", ".intercalate (fams.getD ["all"])}{budget}, \
      load average at start {load}, at end {loadEnd}, governor {governor}{pinned}, \
      BENCH_DEEP_MAX = {deepMax}{repsNote}. {columnsNote}.\n\n{table}"
  IO.println ("\n\n".intercalate sections.toList)

end
