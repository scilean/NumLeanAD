/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import NumLeanAD
public import NumLeanADTests.Naive
public import NumLeanADTests.Bench.Generators
import NumLean.Scalar.Float64

/-!
# Timing harness

Times a synthesizer on the generated inputs. One measurement is the synthesis plus one synchronous
kernel check of `rel ℝ f f' := proof`, in wall-clock time, median of `BENCH_REPS` runs (default 3). Two
quantities are measured outside the timed region, per size, median of `BENCH_REPS`: the kernel check of the statement
`rel ℝ f f'` alone, as a declaration without a proof (`statement check`: the cost of the statement's own instances, which
for a product of depth n grows about 4.5× per doubling independent of the synthesizer), and the
synthesizer call alone (`synthesis`). The gate quantity of a row, on which the fitted exponent and
the time per binding are computed, is the time minus the statement check, except for the families
in `synthesisGated`, where it is the synthesis time. Every run has its own finite heartbeat budget;
a run that exhausts it is a `timeout`, one that fails otherwise (including the kernel's deep recursion
and `maxRecDepth`) is an `error`, whose first message line goes to stderr; larger sizes of such a row are
skipped. The families in `synthesisGated` above `BENCH_DEEP_MAX` are measured synthesis-only.
-/

@[expose] public section

namespace NumLeanADTests.Bench

open Lean Meta

/-- Counters a synthesizer may report. -/
structure SynthStats where
  isDefEqFallbacks : Option Nat := none
  instSyntheses : Option Nat := none
  /-- Milliseconds the synthesizer spent normalizing (let normalization on emit), if it reports it. -/
  normalizeMs : Option Float := none

/-- A synthesizer. `run rel K f pre` returns `f'`, a proof of `pre f'` and its counters, where
`pre` is the relation applied to all its arguments except the last one (the output), i.e.
`@rel K _ X _ _ Y _ _ f` with the instances synthesized. -/
structure Synthesizer where
  name : String
  defaultSizes : Array Nat
  /-- Whether the synthesizer supports forward mode (`HasFwdFDeriv`). -/
  forward : Bool := true
  /-- Whether the synthesizer supports reverse mode (`HasRevFDeriv`). -/
  reverse : Bool := true
  /-- The families it supports by name; `none` is all seven. -/
  families : Option (List String) := none
  run : (rel : Name) → (K f pre : Expr) → MetaM (Expr × Expr × SynthStats)

/-- The naive reference synthesizer; it ignores `pre`. -/
def naive : Synthesizer where
  name := "naive"
  defaultSizes := #[8, 16, 32, 64]
  run rel K f _ := do
    let (f', proof) ← Naive.synth rel K f
    return (f', proof, {})

/-- Default heartbeat budget of one run, in thousands of heartbeats (the unit of `maxHeartbeats`). -/
def runBudget : Nat := 2000000

/-- The heartbeat budget of one run: `BENCH_HEARTBEATS` (thousands) if set, else `runBudget`. -/
def getRunBudget : IO Nat := do
  return ((← IO.getEnv "BENCH_HEARTBEATS").bind (·.trimAscii.toString.toNat?)).getD runBudget

/-- Runs per cell, `BENCH_REPS` if set (at least 1), else 3: all medians are over it. -/
def getReps : IO Nat := do
  return max 1 (((← IO.getEnv "BENCH_REPS").bind (·.trimAscii.toString.toNat?)).getD 3)

/-- The size above which the families in `synthesisGated` are measured synthesis-only,
`BENCH_DEEP_MAX` if set, else 512. -/
def getDeepMax : IO Nat := do
  return ((← IO.getEnv "BENCH_DEEP_MAX").bind (·.trimAscii.toString.toNat?)).getD 512

/-- Number of distinct `let` nodes (up to structural equality) in `e`. -/
partial def countLets (e : Expr) : Nat :=
  (go e |>.run ({}, 0)).2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × Nat) Unit := do
    if (← get).1.contains e then return
    modify fun (s, n) => (s.insert e, if e.isLet then n + 1 else n)
    match e with
    | .letE _ t v b _ => go t; go v; go b
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- Number of distinct `let` nodes of `e` whose value is an atom (`NumLeanAD.DataSynth.isAtom`): a
variable, a literal or a numeral, so a zero counts. -/
meta partial def countTrivialLets (e : Expr) : Nat :=
  (go e |>.run ({}, 0)).2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × Nat) Unit := do
    if (← get).1.contains e then return
    modify fun (s, n) =>
      (s.insert e, match e with
        | .letE _ _ v _ _ => if NumLeanAD.DataSynth.isAtom v then n + 1 else n
        | _ => n)
    match e with
    | .letE _ t v b _ => go t; go v; go b
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- Runs `x` under the harness options and its own finite heartbeat budget. The recursion limit is
raised to 4096 too, in both places: `Core.Context.maxRecDepth` (which `withOptions` does not reach),
because the term of `sum chain` at n = 512 nests operations more than 512 levels deep, which
`Sym.shareCommon` refuses at the default, and the option `maxRecDepth`, which `addDecl` passes to the
kernel as its own recursion limit (default 512): the reverse proof at n = 1024 nests deeper than that
and is rejected as `(kernel) deep recursion detected` at the default (Phase 6 record), as a user's
`data_synth` call would be without `set_option maxRecDepth`. -/
def withBudget (x : MetaM α) : MetaM α := do
  let budget ← getRunBudget
  -- the statement of a theorem over a wide product needs instances beyond the default size
  withOptions (fun o => maxRecDepth.set (maxHeartbeats.set (synthInstance.maxSize.set o 4096) budget) 4096) do
    Core.withCurrHeartbeats <|
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := budget * 1000, maxRecDepth := 4096 }) x

/-- `none` if `x` exhausts the heartbeat budget. -/
def catchBudget (x : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx (some <$> withBudget x) fun ex => do
    -- instance synthesis and the kernel report the budget as an ordinary error
    let msg ← ex.toMessageData.toString
    if ex.isMaxHeartbeat || (msg.contains "deterministic" && msg.contains "timeout") then
      return none
    throw ex

/-- `.ok none` if `x` exhausts the heartbeat budget, `.error msg` (the first line of the message) if it
fails otherwise, runtime exceptions (`maxRecDepth`, the kernel's `deep recursion`) included. -/
def catchCell (x : MetaM α) : MetaM (Except String (Option α)) :=
  tryCatchRuntimeEx (return .ok (← catchBudget x)) fun ex => do
    let msg ← ex.toMessageData.toString
    return .error (msg.splitOn "\n").head!

/-- `rel` applied to all its arguments except the last one (the output), with the instances
synthesized: `@rel K _ X _ _ Y _ _ f`. -/
def mkPre (rel : Name) (K f : Expr) : MetaM Expr := do
  let n := (← getConstInfo rel).type.getNumHeadForalls
  let args : Array (Option Expr) := (Array.replicate (n - 1) none).set! 0 (some K)
    |>.set! (n - 2) (some f)
  mkAppOptM rel args

/-- One run: milliseconds of the timed region and of the synthesizer call alone, `f'`, output
bindings and counters. The timed region is the synthesizer call, `mkApp pre f'` and the kernel check
of the theorem. It has no budget of its own: see `runOnce`, `catchCell`. -/
def runOnceCore (synth : Synthesizer) (rel : Name) (K f pre : Expr) :
    MetaM (Float × Float × Expr × Nat × SynthStats) := do
  let t0 ← IO.monoNanosNow
  let (f', proof, stats) ← synth.run rel K f pre
  let t1 ← IO.monoNanosNow
  let type := mkApp pre f'
  withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
    { name := `NumLeanADTests.Bench.thm, levelParams := [], type, value := proof }
  let t2 ← IO.monoNanosNow
  return ((t2 - t0).toFloat / 1e6, (t1 - t0).toFloat / 1e6, f', countLets f', stats)

/-- `runOnceCore` under the heartbeat budget: `none` if it runs out. -/
def runOnce (synth : Synthesizer) (rel : Name) (K f pre : Expr) :
    MetaM (Option (Float × Float × Expr × Nat × SynthStats)) :=
  catchBudget (runOnceCore synth rel K f pre)

/-- Milliseconds of the synthesizer call alone, `f'`, its output bindings and counters (the
synthesis-only cells: no `mkApp pre f'`, no kernel check). -/
def synthOnce (synth : Synthesizer) (rel : Name) (K f pre : Expr) :
    MetaM (Float × Expr × SynthStats) := do
  let t0 ← IO.monoNanosNow
  let (f', _, stats) ← synth.run rel K f pre
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / 1e6, f', stats)

/-- Milliseconds of the kernel check of the statement `pre f'` alone, as a declaration without a proof; `.ok none` if it
exhausts the heartbeat budget. -/
def statementCheck (pre f' : Expr) : MetaM (Except String (Option Float)) := do
  let t0 ← IO.monoNanosNow
  let r ← catchCell <| withoutModifyingEnv <| withOptions (Elab.async.set · false) <|
    addDecl <| .axiomDecl
      { name := `NumLeanADTests.Bench.stmt, levelParams := [], type := mkApp pre f', isUnsafe := false }
  let t1 ← IO.monoNanosNow
  return r.map fun r => r.map fun _ => (t1 - t0).toFloat / 1e6

/-- The result of one table cell: the time of the timed region, the kernel check of the statement
alone (`stmt`, `none` on a timeout), the synthesizer's own time (`synth`), the median of its
reported normalization time (`normalize`, `none` if it reports none), output bindings and counters.
`synthOnly` is a cell above `BENCH_DEEP_MAX` of a `synthesisGated` family: the synthesizer's time
alone, no kernel check. `error` is a failure that is not the budget, `skipped` a size after a
`timeout` or an `error`. -/
inductive Cell where
  | ok (ms : Float) (stmt : Option Float) (synth : Float) (normalize : Option Float) (bindings : Nat)
    (stats : SynthStats)
  | synthOnly (synth : Float) (normalize : Option Float) (bindings : Nat) (stats : SynthStats)
  | timeout
  | error
  | skipped

def median (xs : Array Float) : Float := (xs.qsort (· < ·))[xs.size / 2]!

/-- The families gated on the synthesizer's own time rather than on the time minus the statement
check: their statement is a product of depth n, whose nested `Prod` instances the kernel compares
again at every rule application of the proof (nearly free only through its caches within the same
declaration), so at n = 512 the difference of the two medians of about 140 s is noise against a
budget under one second. Above `BENCH_DEEP_MAX` they are measured synthesis-only. -/
def synthesisGated : List String := ["left product", "wide projections"]

/-- Writes a line to the process's stderr. `#eval` captures `IO.eprintln` into its message (the driver's
stdout), so the line goes through a handle on `/dev/stderr`. -/
def eprintlnProcess (line : String) : IO Unit := do
  try
    let h ← IO.FS.Handle.mk "/dev/stderr" .append
    h.putStrLn line
    h.flush
  catch _ => IO.eprintln line

/-- The cell of a failure that is not the budget: its message goes to stderr. -/
def errorCell (fam : Family) (n : Nat) (msg : String) : IO Cell := do
  eprintlnProcess s!"{fam.name} n={n}: error: {msg}"
  return .error

/-- Median over `BENCH_REPS` runs of one (family, size); `timeout` as soon as a run times out,
`error` as soon as anything fails otherwise. The input and the statement prefix `pre` are built
once, outside the timed region; afterwards the statement check is timed `BENCH_REPS` times on the
`f'` of the last run. A `synthesisGated` family above `BENCH_DEEP_MAX` is `synthOnly`. -/
def measure (synth : Synthesizer) (rel : Name) (fam : Family) (n : Nat) : MetaM Cell := do
  let K := mkConst `Real
  let reps ← getReps
  let synthOnly := synthesisGated.contains fam.name && n > (← getDeepMax)
  let (f, pre) ← match ← catchCell (do let f ← fam.gen n; return (f, ← mkPre rel K f)) with
    | .error msg => return ← errorCell fam n msg
    | .ok none => return .timeout
    | .ok (some r) => pure r
  let mut times : Array Float := #[]
  let mut synthTimes : Array Float := #[]
  let mut normTimes : Array Float := #[]
  let mut last := (mkConst `Real, 0, ({} : SynthStats))
  for _ in [0:reps] do
    if synthOnly then
      match ← catchCell (synthOnce synth rel K f pre) with
      | .error msg => return ← errorCell fam n msg
      | .ok none => return .timeout
      | .ok (some (synthMs, f', st)) =>
        synthTimes := synthTimes.push synthMs
        if let some t := st.normalizeMs then normTimes := normTimes.push t
        last := (f', 0, st)
    else
      match ← catchCell (runOnceCore synth rel K f pre) with
      | .error msg => return ← errorCell fam n msg
      | .ok none => return .timeout
      | .ok (some (ms, synthMs, f', b, st)) =>
        times := times.push ms
        synthTimes := synthTimes.push synthMs
        if let some t := st.normalizeMs then normTimes := normTimes.push t
        last := (f', b, st)
  let (f', b, st) := last
  let norm? := if normTimes.size == reps then some (median normTimes) else none
  if synthOnly then
    return .synthOnly (median synthTimes) norm? (countLets f') st
  let mut stmts : Array Float := #[]
  for _ in [0:reps] do
    match ← statementCheck pre f' with
    | .error msg => return ← errorCell fam n msg
    | .ok none => break
    | .ok (some t) => stmts := stmts.push t
  return .ok (median times) (if stmts.size == reps then some (median stmts) else none)
    (median synthTimes) norm? b st

def fmt (x : Float) (digits : Nat := 1) : String :=
  let m := (10 : Float) ^ digits.toFloat
  let r := (x * m).round
  let i := (r / m).floor
  let frac := (r - i * m).toUInt64.toNat
  let fs := toString frac
  s!"{i.toUInt64}.{"".pushn '0' (digits - fs.length)}{fs}"

/-- The exponent `log (t₂/t₁) / log (n₂/n₁)` between two cells. -/
def fitExponent (a b : Nat × Float) : Float :=
  Float.log (b.2 / a.2) / Float.log (b.1.toFloat / a.1.toFloat)

/-- Fitted exponent between `(64, 512)` if both completed, else between the two largest completed
sizes. -/
def exponent (cells : Array (Nat × Float)) : Option Float :=
  let find (n : Nat) := cells.find? (·.1 == n)
  if let (some a, some b) := (find 64, find 512) then some (fitExponent a b)
  else if cells.size ≥ 2 then some (fitExponent cells[cells.size - 2]! cells[cells.size - 1]!)
  else none

/-- Fitted exponent between n = 512 and the largest completed size above 512, if both completed. -/
def exponentAbove (cells : Array (Nat × Float)) : Option Float := do
  let a ← cells.find? (·.1 == 512)
  let b ← cells.back?
  guard (b.1 > 512)
  return fitExponent a b

def row (synth : Synthesizer) (mode : String) (rel : Name) (fam : Family) (sizes : Array Nat) :
    MetaM String := do
  let mut cells : Array Cell := #[]
  let mut dead := false
  for n in sizes do
    if dead then cells := cells.push .skipped; continue
    let c ← measure synth rel fam n
    dead := match c with | .timeout | .error => true | _ => false
    cells := cells.push c
  let bySynthesis := synthesisGated.contains fam.name
  -- the completed sizes: statement check, synthesis, gate quantity (if available), the rest
  let done : Array (Nat × Option Float × Float × Option Float × Option Float × Nat × SynthStats) :=
    (sizes.zip cells).filterMap fun (n, c) =>
      match c with
      | .ok ms stmt synth norm b st =>
        let gate := if bySynthesis then some synth else stmt.map (ms - ·)
        some (n, stmt, synth, norm, gate, b, st)
      | .synthOnly synth norm b st => some (n, none, synth, norm, some synth, b, st)
      | _ => none
  let cellStr := cells.map fun
    | .ok ms .. => fmt ms
    | .synthOnly .. => "–"
    | .timeout => "timeout"
    | .error => "error"
    | .skipped => "skipped"
  let optF := fun (o : Option Float) => o.elim "–" fmt
  let stmtStr := " / ".intercalate (done.map fun (_, stmt, _) => optF stmt).toList
  let synthStr := " / ".intercalate (done.map fun (_, _, synth, _) => fmt synth).toList
  let normStr := " / ".intercalate (done.map fun (_, _, _, norm, _) => optF norm).toList
  let gated := done.filterMap fun (n, _, _, _, gate, b, st) => gate.map fun g => (n, g, b, st)
  let gatedNs := gated.map fun (n, g, _) => (n, g)
  let exp := (exponent gatedNs).elim "–" (fmt · 2)
  let expAbove := (exponentAbove gatedNs).elim "–" (fmt · 2)
  let opt := fun (o : Option Nat) => o.elim "–" toString
  let (perBinding, defEq, inst, bindings) := match gated.back? with
    | some (n, g, b, st) =>
      (fmt (g / n.toFloat) 2, opt st.isDefEqFallbacks, opt st.instSyntheses, toString b)
    | none => ("–", "–", "–", "–")
  return s!"| {mode} | {fam.name} | {" | ".intercalate cellStr.toList} | {stmtStr} | {synthStr} | {normStr} | \
    {if bySynthesis then "synthesis" else "net"} | {exp} | {expAbove} | {perBinding} | {defEq} | {inst} | \
    {bindings} |"

/-- The scaling families of the reverse-mode table (an example family runs in both modes when
`BENCH_FAMILIES` names it). -/
def reverseFamilies : List String :=
  ["composition chain", "let chain", "diamond", "repeated squaring", "sum chain"]

/-- What the columns of the table mean, for the section's header line. -/
def columnsNote : String :=
  "ms: the timed region (synthesis plus the kernel check of the theorem), median of `BENCH_REPS` runs \
  (`–`: a synthesis-only cell above `BENCH_DEEP_MAX`, a deep-product family measured by its synthesis alone, \
  with no kernel check; `error`: a failure that is not the budget, its message on stderr); \
  statement check: the kernel check of the statement alone, without a proof, outside the timed region, \
  per completed size, median of `BENCH_REPS`; synthesis: the synthesizer call alone, per completed size, \
  median of `BENCH_REPS`; normalization: the part of it spent in let normalization on emit, as the \
  synthesizer reports it (`–` if it reports none), per completed size, median of `BENCH_REPS`; gate: the \
  quantity the exponents and ms/binding (at the largest completed size) are computed on, `net` = ms minus \
  the statement check, or `synthesis` for the deep-product families (left product, wide projections), where \
  that difference is noise; exponent: fitted between n = 64 and 512 (the two largest completed sizes if \
  either is missing); exponent 512→max: fitted between n = 512 and the largest completed size above 512 \
  (`–` if there is none)"

/-- A Markdown table: for each mode in `modes` (`forward`, `reverse`) the families that the
synthesizer supports and `famFilter` admits (`none` is all of `families`). Forward mode covers all
of `families`, reverse mode `reverseFamilies`. An example family (`exampleFamilies`) is admitted
only when `famFilter` names it, in both modes: its sizes mean something else (coefficients, not
bindings), so it never enters the default table. -/
def runAll (synth : Synthesizer) (sizes : Array Nat) (modes : List String := ["forward", "reverse"])
    (famFilter : Option (List String) := none) : MetaM String := do
  let header := s!"| mode | benchmark | {" | ".intercalate (sizes.map fun n => s!"ms n={n}").toList} \
    | statement check | synthesis | normalization | gate | exponent | exponent 512→max | ms/binding | isDefEq fallbacks | \
    instance syntheses | output bindings |"
  let sep := "|" ++ "".pushn '-' 3 ++ "|---|" ++ "".intercalate (sizes.toList.map fun _ => "---:|")
    ++ "---:|---:|---:|---|---:|---:|---:|---:|---:|---:|"
  let admitted (fam : Family) :=
    (synth.families.all (·.contains fam.name)) && (famFilter.all (·.contains fam.name))
  -- an example runs only on an explicit request, in both modes; with no filter the candidates
  -- are `families`
  let examples := exampleFamilies.filter fun fam => famFilter.any (·.contains fam.name)
  let candidates := families ++ examples
  let reverseAdmitted (fam : Family) :=
    reverseFamilies.contains fam.name || examples.any (·.name == fam.name)
  let mut rows := #[header, sep]
  if synth.forward && modes.contains "forward" then
    for fam in candidates do
      if admitted fam then
        rows := rows.push (← row synth "forward" `NumLeanAD.HasFwdFDeriv fam sizes)
  if synth.reverse && modes.contains "reverse" then
    for fam in candidates do
      if admitted fam && reverseAdmitted fam then
        rows := rows.push (← row synth "reverse" `NumLeanAD.HasRevFDeriv fam sizes)
  return "\n".intercalate rows.toList

end NumLeanADTests.Bench
