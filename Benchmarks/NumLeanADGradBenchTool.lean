/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLeanADGradBench
import NumLeanADGradBench.Json

/-!
# The GradBench tool `scilean`

Speaks GradBench's JSON-lines protocol (`CONTRIBUTING.md`, "Protocol") on stdin/stdout, as
`tools/scilean/Main.lean` does: `start` → `{id, tool}`, `define` → `{id, success}` for the modules of
`NumLeanADGradBench.registry`, `evaluate` → the primal (`NumLeanADGradBench.prepare`) run `min_runs`
times and until `min_seconds`, one `{"name": "evaluate", "nanoseconds"}` timing per run, the output
of the first run; functions without an implementation answer `{id, success: false, error: "not
implemented"}`; every other message is acknowledged with `{id}`.
-/

open Lean NumLeanADGradBench

/-- `min_runs`/`min_seconds` of an input object (defaults `1`/`0` when absent). -/
def runsOf (input : Json) : Nat × Float :=
  let r := (input.getObjVal? "min_runs" >>= Json.getNat?).toOption.getD 1
  let s := (input.getObjVal? "min_seconds" >>= getFloat).toOption.getD 0
  (r, s)

/-- Run the prepared primal `min_runs` times and until `min_seconds`, timing the computation alone;
the first run's output, encoded after the loop, and the timings. -/
def timed (p : Prepared) (minRuns : Nat) (minSeconds : Float) : IO (Json × Array Json) := do
  let mut runs := 0
  let mut totalNs : Nat := 0
  let mut timings : Array Json := #[]
  let mut result : Thunk Json := Thunk.pure Json.null
  while runs < minRuns || totalNs.toFloat < 1e9 * minSeconds do
    let t0 ← IO.monoNanosNow
    let y ← call p
    let t1 ← IO.monoNanosNow
    if runs = 0 then result := y
    let ns := t1 - t0
    totalNs := totalNs + ns
    runs := runs + 1
    timings := timings.push (Json.mkObj [("name", "evaluate"), ("nanoseconds", toJson ns)])
  return (result.get, timings)

/-- A string field of a message, `""` if absent. -/
def str (j : Json) (field : String) : String := (j.getObjVal? field >>= Json.getStr?).toOption.getD ""

/-- The response to one message. -/
def respond (msg : Json) : IO Json := do
  let id := (msg.getObjVal? "id").toOption.getD Json.null
  match str msg "kind" with
  | "start" => return Json.mkObj [("id", id), ("tool", "scilean")]
  | "define" =>
    let module := str msg "module"
    return Json.mkObj [("id", id), ("success", toJson (isModule module))]
  | "evaluate" =>
    let module := str msg "module"
    let function := str msg "function"
    let input := (msg.getObjVal? "input").toOption.getD Json.null
    try
      match ← prepare module function input with
      | none =>
        return Json.mkObj [("id", id), ("success", false), ("error", "not implemented")]
      | some p =>
        let (minRuns, minSeconds) := runsOf input
        let (result, timings) ← timed p minRuns minSeconds
        return Json.mkObj
          [("id", id), ("success", true), ("output", result), ("timings", Json.arr timings)]
    catch e =>
      return Json.mkObj [("id", id), ("success", false), ("error", toString e)]
  | _ => return Json.mkObj [("id", id)]

/-- Answer messages line by line until stdin ends. -/
partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let response ← match Json.parse line with
    | .ok msg => respond msg
    | .error e => pure (Json.mkObj [("id", Json.null), ("success", false), ("error", e)])
  stdout.putStrLn response.compress
  stdout.flush
  loop stdin stdout

/-- The tool: the protocol loop on stdin/stdout. -/
def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
