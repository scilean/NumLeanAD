/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

/-!
# Where the time of one cell goes: synthesis, the kernel check of the proof, the statement

`lake env lean Benchmarks/Profile.lean`. Per family and size, one row: one synthesis with the
engine's `Stats` (its ms, the emitter's ms, nodes, templates, rewrites, emitter visits, `isDefEq`
fallbacks, instance syntheses), the output bindings of `f'` (`countLets`), the sizes of `f'` and of
the proof (`Expr.numObjs`: distinct `Expr` objects by pointer), the kernel check of `pre f' :=
proof` (the minimum of `PROF_REPS` checks in ms, with the thousands of heartbeats it allocates, which
are deterministic) and the kernel check of the statement `pre f'` alone (a declaration without a proof, the same way),
and the three shares of synthesis, kernel check and statement check in their sum. After a family's
cells comes a row of the exponents `log (b/a) / log (n₂/n₁)` between its last two completed sizes,
per numeric column. Stdout holds the header paragraph and the one Markdown table (pasteable into `Benchmarks/RESULTS.md`); a cell that times out
or fails says so in the row, and a failure's first line goes to stderr. Progress lines stamped with
`IO.monoMsNow` go to the process's stderr too (`phase=input|synthesis|size|kernel|statement|done`), so a
sampling profiler run alongside can cut its samples at the phase boundaries. Environment:
`PROF_MODE` (`forward` or `reverse`, default `reverse`), `PROF_FAMILIES` (comma-separated, default
`let chain,diamond` in reverse mode and `let chain,wide projections` in forward mode), `PROF_SIZES`
(default `512 1024`), `PROF_REPS` (default 3), `PROF_WARN_SORRY` (`0`: the checks run with
`warn.sorry` off, so that `addDecl`'s scan of the proof for a `sorry` to report is excluded; default
on, as the consumer of the result pays it) and the harness's `BENCH_HEARTBEATS` (a run over it is a
`timeout`). On a hybrid CPU, `taskset` to one performance core keeps the ms comparable; the
header line records the CPUs the process may run on.
-/

open Lean Meta NumLeanADTests NumLeanADTests.Bench

meta section

/-- The words of an environment variable, split at `sep`. -/
def envWords (var : String) (sep : String) : IO (Option (List String)) := do
  let some v ← IO.getEnv var | return none
  let ws := (v.splitOn sep).map (·.trimAscii.toString) |>.filter (· ≠ "")
  return if ws.isEmpty then none else some ws

/-- The first three fields of `/proc/loadavg`. -/
def loadAvg : IO String :=
  (do
    let ws := (← IO.FS.readFile "/proc/loadavg").splitOn " " |>.take 3
    return if ws.length == 3 then " ".intercalate ws else "–") <|> pure "–"

/-- The CPUs the process may run on: `Cpus_allowed_list` of `/proc/self/status`. -/
def cpusAllowed : IO String :=
  (do
    let ls := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
    match ls.find? (·.startsWith "Cpus_allowed_list:") with
    | some l => return (l.splitOn "\t").getLast!.trimAscii.toString
    | none => return "–") <|> pure "–"

/-- The scaling governor of CPU 0. -/
def governor : IO String :=
  (do
    let s ← IO.FS.readFile "/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor"
    return if s.trimAscii.isEmpty then "–" else s.trimAscii.toString) <|> pure "–"

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- A progress line on the process's stderr, stamped with `IO.monoMsNow`. -/
def progress (phase : String) (label : String) : IO Unit := do
  eprintlnProcess s!"[{← IO.monoMsNow}] phase={phase} {label}"

/-- `fmt` with a sign. -/
def fmtS (x : Float) (digits : Nat := 1) : String :=
  if x < 0 then "-" ++ fmt (-x) digits else fmt x digits

/-- The exponent between two sizes, `–` unless both values are positive. -/
def expo (n₁ n₂ : Nat) (t₁ t₂ : Option Float) : String :=
  match t₁, t₂ with
  | some a, some b =>
    if a > 0 && b > 0 then fmtS (Float.log (b / a) / Float.log (n₂.toFloat / n₁.toFloat)) 2 else "–"
  | _, _ => "–"

/-- A check's result: ms and thousands of heartbeats, or why there are none. -/
inductive Check where
  | ok (ms hb : Float)
  | timeout
  | error

def Check.ms? : Check → Option Float
  | .ok ms _ => some ms
  | _ => none

def Check.hb? : Check → Option Float
  | .ok _ hb => some hb
  | _ => none

def Check.str (c : Check) (f : Check → Option Float) (digits : Nat := 1) : String :=
  match c with
  | .ok .. => (f c).elim "–" (fmt · digits)
  | .timeout => "timeout"
  | .error => "error"

/-- One kernel check of `decl` under the harness budget: its ms and the heartbeats it allocated
(thousands), as `addDecl` does it for the consumer of the result: with `warn.sorry` on, the check
includes `addDecl`'s scan of the proof for a `sorry` to report (`Declaration.forEachSorryM`, a
`MetaM` traversal entering every binder); `PROF_WARN_SORRY=0` turns the option off, which leaves the
kernel alone. A failure that is not the budget is an `error` whose first line goes to stderr; the
`declaration uses sorry` message is dropped. -/
def check (what : String) (decl : Declaration) : MetaM Check := do
  let msgs := (← getThe Core.State).messages
  let warnSorry := ((← IO.getEnv "PROF_WARN_SORRY").map (·.trimAscii.toString)).getD "1" != "0"
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let r ← catchCell <| withoutModifyingEnv <|
    withOptions (fun o => warn.sorry.set (Elab.async.set o false) warnSorry) <| addDecl decl
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  modifyThe Core.State fun s => { s with messages := msgs }
  match r with
  | .ok (some _) => return .ok ((t1 - t0).toFloat / 1e6) ((h1 - h0).toFloat / 1e3)
  | .ok none => return .timeout
  | .error msg => eprintlnProcess s!"{what}: error: {msg}"; return .error

/-- The kernel check of the theorem `pre f' := proof`. -/
def kernelCheck (what : String) (pre f' proof : Expr) : MetaM Check :=
  check what <| .thmDecl
    { name := `NumLeanADTests.Profile.thm, levelParams := [], type := mkApp pre f', value := proof }

/-- The kernel check of the statement `pre f'` alone, as a declaration without a proof. -/
def statementCheck (what : String) (pre f' : Expr) : MetaM Check :=
  check what <| .axiomDecl
    { name := `NumLeanADTests.Profile.stmt, levelParams := [], type := mkApp pre f', isUnsafe := false }

/-- The best of `reps` checks: the minimum ms with its heartbeats; a timeout or an error ends the
cell. -/
def bestOf (reps : Nat) (phase label : String) (run : MetaM Check) : MetaM Check := do
  let mut best : Option Check := none
  for i in [0:reps] do
    progress phase s!"{label} {i + 1}/{reps}"
    match ← run with
    | .ok ms hb => best := some <| match best with
      | some (.ok m h) => if ms < m then .ok ms hb else .ok m h
      | _ => .ok ms hb
    | c => return c
  return best.getD .error

/-- The numeric columns of a row after `n`, in order; `none` where the cell has no value. -/
def columns : Array String := #["synthesis ms", "emit ms", "nodes", "templates", "rewrites",
  "emit visits", "isDefEq fallbacks", "inst. syntheses", "output bindings", "f' objs", "proof objs",
  "kernel ms", "kernel kHb", "statement ms", "statement kHb"]

/-- The share of each of three quantities in their sum, in percent. -/
def shares (a b c : Option Float) : String :=
  match a, b, c with
  | some a, some b, some c =>
    let s := a + b + c
    let pct := fun (x : Float) => (100 * x / s).round.toUInt64
    if s > 0 then s!"{pct a} / {pct b} / {pct c} %" else "–"
  | _, _, _ => "–"

#eval show MetaM Unit from do
  let mode := ((← IO.getEnv "PROF_MODE").map (·.trimAscii.toString)).getD "reverse"
  let forward ← match mode with
    | "forward" => pure true
    | "reverse" => pure false
    | _ => throwError "PROF_MODE: {mode} (forward, reverse)"
  let fams := (← envWords "PROF_FAMILIES" ",").getD
    (if forward then ["let chain", "wide projections"] else ["let chain", "diamond"])
  let sizes := (((← envWords "PROF_SIZES" " ").getD ["512", "1024"]).filterMap String.toNat?).toArray
  let reps := max 1 (((← IO.getEnv "PROF_REPS").bind (·.trimAscii.toString.toNat?)).getD 3)
  let rel := if forward then ``NumLeanAD.HasFwdFDeriv else ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  let warnSorry := ((← IO.getEnv "PROF_WARN_SORRY").map (·.trimAscii.toString)).getD "1" != "0"
  say s!"Profile: {mode}, families {", ".intercalate fams}, sizes {sizes}, {reps} checks per cell \
    (minimum){if warnSorry then "" else ", warn.sorry off"}, {← getRunBudget},000 heartbeats per run, \
    Lean {Lean.versionString}, load average at \
    start {← loadAvg}, governor {← governor}, CPUs {← cpusAllowed}. Columns: synthesis ms, the \
    emitter's ms and the engine's counters of one synthesis; output bindings = distinct `let` nodes \
    of `f'`; f' objs, proof objs = distinct `Expr` objects by pointer (`Expr.numObjs`); kernel ms, \
    kHb = the kernel check of `pre f' := proof`, minimum of {reps} in ms with its thousands of \
    heartbeats; statement ms, kHb = the check of `pre f'` alone, the same way; share = synthesis / \
    kernel / statement in percent of their sum; an `exp n₁→n₂` row = the exponents between the \
    family's last two completed sizes.\n"
  say s!"| mode | family | n | {" | ".intercalate columns.toList} | share synthesis / kernel / statement |"
  say s!"|---|---|---:|{"".intercalate (columns.toList.map fun _ => "---:|")}---|"
  let failRow (famName : String) (n : Nat) (reason : String) : IO Unit :=
    say s!"| {mode} | {famName} | {n} | {reason} |{"".intercalate ((List.range (columns.size - 1)).map fun _ => " – |")} – |"
  for famName in fams do
    let some fam := families.find? (·.name == famName)
      | throwError "PROF_FAMILIES: unknown family {famName}"
    -- the completed cells of the family: the size and the numeric columns, for the exponent row
    let mut done : Array (Nat × Array (Option Float)) := #[]
    for n in sizes do
      let label := s!"{mode} {famName} n={n}"
      progress "input" label
      let pre? ← catchCell do
        let f ← fam.gen n
        return (f, ← mkPre rel K f)
      let (_, pre) ← match pre? with
        | .ok (some r) => pure r
        | .ok none => failRow famName n "timeout (input)"; continue
        | .error msg =>
          eprintlnProcess s!"{label}: input: error: {msg}"
          failRow famName n "error (input)"; continue
      progress "synthesis" label
      let t0 ← IO.monoNanosNow
      let r? ← catchCell (if forward then NumLeanAD.DataSynth.synthFwd pre else NumLeanAD.DataSynth.synthRev pre)
      let t1 ← IO.monoNanosNow
      let r ← match r? with
        | .ok (some r) => pure r
        | .ok none => failRow famName n "timeout (synthesis)"; continue
        | .error msg =>
          eprintlnProcess s!"{label}: synthesis: error: {msg}"
          failRow famName n "error (synthesis)"; continue
      let synthMs := (t1 - t0).toFloat / 1e6
      let st := r.stats
      progress "size" label
      let bindings := countLets r.out
      let outObjs ← r.out.numObjs
      let proofObjs ← r.proof.numObjs
      let kc ← bestOf reps "kernel" label (kernelCheck s!"{label}: kernel check" pre r.out r.proof)
      let sc ← bestOf reps "statement" label (statementCheck s!"{label}: statement check" pre r.out)
      progress "done" label
      let nat := fun (k : Nat) => some k.toFloat
      let vals : Array (Option Float) := #[some synthMs, some (st.emitNanos.toFloat / 1e6),
        nat st.nodes, nat st.templates, nat st.rewrites, nat st.emitVisits, nat st.isDefEqFallbacks,
        nat st.instSyntheses, nat bindings, nat outObjs, nat proofObjs, kc.ms?, kc.hb?, sc.ms?, sc.hb?]
      done := done.push (n, vals)
      say s!"| {mode} | {famName} | {n} | {fmt synthMs} | {fmt (st.emitNanos.toFloat / 1e6)} | \
        {st.nodes} | {st.templates} | {st.rewrites} | {st.emitVisits} | {st.isDefEqFallbacks} | \
        {st.instSyntheses} | {bindings} | {outObjs} | {proofObjs} | {kc.str (·.ms?)} | \
        {kc.str (·.hb?) 0} | {sc.str (·.ms?)} | {sc.str (·.hb?) 0} | {shares (some synthMs) kc.ms? sc.ms?} |"
    if done.size ≥ 2 then
      let (n₁, a) := done[done.size - 2]!
      let (n₂, b) := done[done.size - 1]!
      let es := (Array.range columns.size).map fun i => expo n₁ n₂ a[i]! b[i]!
      say s!"| {mode} | {famName} | exp {n₁}→{n₂} | {" | ".intercalate es.toList} | – |"
  say s!"\nload average at end {← loadAvg}"

end
