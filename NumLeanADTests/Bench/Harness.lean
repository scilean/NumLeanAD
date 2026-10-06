module

public import Lean
public import NumLeanADTests.Naive
public import NumLeanADTests.Bench.Generators

/-!
# Timing harness

Times a synthesizer on the generated inputs. One measurement is the synthesis plus one synchronous
kernel check of `rel ℝ f f' := proof`, in wall-clock time, median of three runs. Every run has its
own finite heartbeat budget; a run that exhausts it is a `timeout`, and larger sizes of that row are
skipped.
-/

@[expose] public section

namespace NumLeanADTests.Bench

open Lean Meta

/-- Counters a synthesizer may report. -/
structure SynthStats where
  isDefEqFallbacks : Option Nat := none
  instSyntheses : Option Nat := none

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

/-- Runs `x` under the harness options and its own finite heartbeat budget. -/
def withBudget (x : MetaM α) : MetaM α := do
  let budget ← getRunBudget
  -- the statement of a theorem over a wide product needs instances beyond the default size
  withOptions (fun o => maxHeartbeats.set (synthInstance.maxSize.set o 4096) budget) do
    Core.withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) x

/-- `none` if `x` exhausts the heartbeat budget. -/
def catchBudget (x : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx (some <$> withBudget x) fun ex => do
    -- instance synthesis and the kernel report the budget as an ordinary error
    let msg ← ex.toMessageData.toString
    if ex.isMaxHeartbeat || (msg.contains "deterministic" && msg.contains "timeout") then
      return none
    throw ex

/-- `rel` applied to all its arguments except the last one (the output), with the instances
synthesized: `@rel K _ X _ _ Y _ _ f`. -/
def mkPre (rel : Name) (K f : Expr) : MetaM Expr := do
  let n := (← getConstInfo rel).type.getNumHeadForalls
  let args : Array (Option Expr) := (Array.replicate (n - 1) none).set! 0 (some K)
    |>.set! (n - 2) (some f)
  mkAppOptM rel args

/-- One run: milliseconds, output bindings and counters, or `none` if the heartbeat budget ran
out. The timed region is the synthesizer call, `mkApp pre f'` and the kernel check. -/
def runOnce (synth : Synthesizer) (rel : Name) (K f pre : Expr) :
    MetaM (Option (Float × Nat × SynthStats)) := do
  let t0 ← IO.monoNanosNow
  let r ← catchBudget do
    let (f', proof, stats) ← synth.run rel K f pre
    let type := mkApp pre f'
    withoutModifyingEnv <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
      { name := `NumLeanADTests.Bench.thm, levelParams := [], type, value := proof }
    return (f', stats)
  let t1 ← IO.monoNanosNow
  return r.map fun (f', st) => ((t1 - t0).toFloat / 1e6, countLets f', st)

/-- The result of one table cell. -/
inductive Cell where
  | ok (ms : Float) (bindings : Nat) (stats : SynthStats)
  | timeout
  | skipped

/-- Median over three runs of one (family, size); `timeout` as soon as a run times out. The input
and the statement prefix `pre` are built once, outside the timed region. -/
def measure (synth : Synthesizer) (rel : Name) (fam : Family) (n : Nat) : MetaM Cell := do
  let K := mkConst `Real
  let some (f, pre) ← catchBudget (do let f ← fam.gen n; return (f, ← mkPre rel K f))
    | return .timeout
  let mut times : Array Float := #[]
  let mut last := (0, ({} : SynthStats))
  for _ in [0:3] do
    let some (ms, b, st) ← runOnce synth rel K f pre | return .timeout
    times := times.push ms
    last := (b, st)
  return .ok (times.qsort (· < ·))[1]! last.1 last.2

def fmt (x : Float) (digits : Nat := 1) : String :=
  let m := (10 : Float) ^ digits.toFloat
  let r := (x * m).round
  let i := (r / m).floor
  let frac := (r - i * m).toUInt64.toNat
  let fs := toString frac
  s!"{i.toUInt64}.{"".pushn '0' (digits - fs.length)}{fs}"

/-- Fitted exponent `log (t₂/t₁) / log (n₂/n₁)` between `(64, 512)` if both completed, else between
the two largest completed sizes. -/
def exponent (cells : Array (Nat × Float)) : Option Float :=
  let find (n : Nat) := cells.find? (·.1 == n)
  let pair? :=
    if let (some a, some b) := (find 64, find 512) then some (a, b)
    else if cells.size ≥ 2 then some (cells[cells.size - 2]!, cells[cells.size - 1]!)
    else none
  pair?.map fun ((n₁, t₁), (n₂, t₂)) => Float.log (t₂ / t₁) / Float.log (n₂.toFloat / n₁.toFloat)

def row (synth : Synthesizer) (mode : String) (rel : Name) (fam : Family) (sizes : Array Nat) :
    MetaM String := do
  let mut cells : Array Cell := #[]
  let mut dead := false
  for n in sizes do
    if dead then cells := cells.push .skipped; continue
    let c ← measure synth rel fam n
    dead := match c with | .timeout => true | _ => false
    cells := cells.push c
  let done : Array (Nat × Float × Nat × SynthStats) := (sizes.zip cells).filterMap fun (n, c) =>
    match c with | .ok ms b st => some (n, ms, b, st) | _ => none
  let cellStr := cells.map fun
    | .ok ms .. => fmt ms
    | .timeout => "timeout"
    | .skipped => "skipped"
  let exp := (exponent (done.map fun (n, ms, _) => (n, ms))).elim "–" (fmt · 2)
  let opt := fun (o : Option Nat) => o.elim "–" toString
  let (perBinding, defEq, inst, bindings) := match done.back? with
    | some (n, ms, b, st) =>
      (fmt (ms / n.toFloat) 2, opt st.isDefEqFallbacks, opt st.instSyntheses, toString b)
    | none => ("–", "–", "–", "–")
  return s!"| {mode} | {fam.name} | {" | ".intercalate cellStr.toList} | {exp} | {perBinding} | \
    {defEq} | {inst} | {bindings} |"

/-- The families of the reverse-mode table. -/
def reverseFamilies : List String :=
  ["composition chain", "let chain", "diamond", "repeated squaring"]

/-- A Markdown table: for each mode in `modes` (`forward`, `reverse`) the families that the
synthesizer supports and `famFilter` admits (`none` is all). Forward mode covers all seven
families, reverse mode `reverseFamilies`. -/
def runAll (synth : Synthesizer) (sizes : Array Nat) (modes : List String := ["forward", "reverse"])
    (famFilter : Option (List String) := none) : MetaM String := do
  let header := s!"| mode | benchmark | {" | ".intercalate (sizes.map fun n => s!"ms n={n}").toList} \
    | exponent | ms/binding | isDefEq fallbacks | instance syntheses | output bindings |"
  let sep := "|" ++ "".pushn '-' 3 ++ "|---|" ++ "".intercalate (sizes.toList.map fun _ => "---:|")
    ++ "---:|---:|---:|---:|---:|"
  let admitted (fam : Family) :=
    (synth.families.all (·.contains fam.name)) && (famFilter.all (·.contains fam.name))
  let mut rows := #[header, sep]
  if synth.forward && modes.contains "forward" then
    for fam in families do
      if admitted fam then
        rows := rows.push (← row synth "forward" `NumLeanAD.HasFwdFDeriv fam sizes)
  if synth.reverse && modes.contains "reverse" then
    for fam in families do
      if admitted fam && reverseFamilies.contains fam.name then
        rows := rows.push (← row synth "reverse" `NumLeanAD.HasRevFDeriv fam sizes)
  return "\n".intercalate rows.toList

end NumLeanADTests.Bench
