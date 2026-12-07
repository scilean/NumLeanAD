/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The GradBench `llsq` example through SciLean's `data_synth` (plan step s7; reference only, not a gate).

This file is elaborated against a read-only, prebuilt SciLean checkout, never built into it:
  lake +leanprover/lean4:v4.28.0-rc1 -d "$SCILEAN_DIR" env lean "$PWD/Benchmarks/scilean/LLSQ.lean"
(Benchmarks/scripts/scilean_llsq.sh). It is a Lean 4.28.0-rc1 file, not part of this project's build.

For each m in `LLSQ_SIZES` it defines `llsq_m`, the same function as the project's `llsq` family
(Tests/NumLeanADTests/Bench/Generators.lean, s6): x the right-nested product of m reals, the polynomial
unrolled left-nested `x₀ + x₁ * t + x₂ * t ^ 2 + …`, the square `d * d`, N = 1024, `Real.sign`,
Mathlib's `∑ i : Fin 1024` (SciLean has `Finset.sum` rules for both relations:
SciLean/AD/HasRevFDeriv.lean `Finset.sum.arg_f.HasRevFDeriv_rule`, needing `IndexType (Fin n) n`
and `Fold (Fin n)`, both in SciLean/Data/IndexType/, and SciLean/AD/HasFwdFDeriv.lean
`Finset.sum.arg_f.HasFwdFDeriv_rule`). The source is generated from m as a string and parsed; the
generated source of m = 4 is printed.

For each m and each of `HasFwdFDeriv ℝ`, `HasRevFDeriv ℝ` it times the `elabCommand` of
  theorem … : ∃ f', R ℝ llsq_m f' := ⟨_, by unfold llsq_m; data_synth⟩
(synthesis plus the declaration's kernel check, the analogue of the project's `ms` column; `unfold`
because `data_synth` works on the lambda, as SciLean's own `def_data_synth` tests do), median of
`LLSQ_REPS` runs, each under `maxHeartbeats` `LLSQ_HEARTBEATS` (thousands) with `Elab.async` off so
the kernel check is inside the timed region, and with `synthInstance.maxSize` and `maxRecDepth` at
4096 as the project's harness runs. A run over the budget is `timeout`, any other failure `error`
(its message on stderr), and the larger sizes of that mode are `skipped`. The bindings of the
witness are counted with a copy of the harness's `countLets` (`letE` nodes; SciLean emits `have`s,
which are non-dependent `letE`s in Lean 4.28) plus any `letFun` applications, reported separately
if there are any.

Environment: LLSQ_SIZES (default "4 8 16 32 64 128"), LLSQ_HEARTBEATS (thousands, default 2000000,
the harness's default), LLSQ_REPS (default 3).
Output: the Markdown table `| m | forward ms | reverse ms | forward bindings | reverse bindings |`
on stdout; every other stdout line starts with `scilean_llsq:` (version, sizes, budget, loads, the
m = 4 source); progress and error messages go to stderr. `#eval` collects stdout, so the table is
printed when the whole run ends; the per-run times are in the progress lines.
-/
import SciLean
import Mathlib.Data.Real.Sign

open Lean Lean.Elab Lean.Elab.Command

namespace LLSQBench

/-! ### Output

`#eval` collects `IO.println` (and, by default, `IO.eprintln`) into one info message, which `lean`
prints verbatim, without a position prefix, when the command ends: that is the table. Progress goes
through a handle on `/dev/stderr`, as the harness does, so it appears as it is produced. (Writing the
table through a handle on `/dev/stdout` would appear earlier but, with stdout redirected to a file,
could be overwritten by `lean`'s own later writes on its fd 1.) -/

def emit (line : String) : IO Unit := IO.println line
def note (s : String) : IO Unit := emit s!"scilean_llsq: {s}"

def progress (s : String) : IO Unit := do
  let line := s!"scilean_llsq: {s}"
  try
    let h ← IO.FS.Handle.mk "/dev/stderr" .append
    h.putStrLn line
    h.flush
  catch _ => IO.eprintln line

/-! ### The function -/

/-- `ℝ × ℝ × … × ℝ`, m factors (right-nested). -/
def prodType (m : Nat) : String := " × ".intercalate (List.replicate m "ℝ")

/-- `x_j`: `x.2.….2.1` (j twos) for j < m-1, `x.2.….2` (m-1 twos) for j = m-1. -/
def proj (m j : Nat) : String :=
  let twos := String.join (List.replicate j ".2")
  if j + 1 < m then s!"x{twos}.1" else s!"x{twos}"

/-- `t_i = -1 + 2 i / (N - 1)`, parenthesized, written in full at every occurrence (no `let`). -/
def tSrc : String := "(-1 + 2 * ((i : ℕ) : ℝ) / (1024 - 1 : ℝ))"

/-- The unrolled polynomial `x₀ + x₁ * t + x₂ * t ^ 2 + … + x_{m-1} * t ^ (m-1)` (left-nested `+`). -/
def polySrc (m : Nat) : String :=
  " + ".intercalate <| (List.range m).map fun j =>
    if j == 0 then proj m 0
    else if j == 1 then s!"{proj m 1} * {tSrc}"
    else s!"{proj m j} * {tSrc} ^ {j}"

/-- `d = sign t - polynomial`. -/
def dSrc (m : Nat) : String := s!"(Real.sign {tSrc} - ({polySrc m}))"

def fnName (m : Nat) : String := s!"llsq_{m}"

/-- The source of `llsq_m`: `noncomputable` because `Real.sign` and `ℝ` are. -/
def defSrc (m : Nat) : String :=
  s!"noncomputable def {fnName m} (x : {prodType m}) : ℝ := \
    ∑ i : Fin 1024, (1/2 : ℝ) * ({dSrc m} * {dSrc m})"

/-- The timed command: the theorem under the budget and the harness's options, with `Elab.async`
off so its proof and kernel check happen inside `elabCommand`. -/
def thmSrc (name : String) (rel : String) (m : Nat) (heartbeats : Nat) : String :=
  s!"set_option maxHeartbeats {heartbeats} in \
    set_option Elab.async false in \
    set_option synthInstance.maxSize 4096 in \
    set_option maxRecDepth 4096 in \
    theorem {name} : ∃ f', SciLean.{rel} ℝ {fnName m} f' := ⟨_, by unfold {fnName m}; data_synth⟩"

/-! ### Counting bindings -/

/-- Number of distinct `let` nodes (up to structural equality) in `e`
(copy of Tests/NumLeanADTests/Bench/Harness.lean `countLets`). -/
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

/-- Number of distinct `letFun` applications in `e` (the other encoding of `have`). -/
partial def countLetFuns (e : Expr) : Nat :=
  (go e |>.run ({}, 0)).2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × Nat) Unit := do
    if (← get).1.contains e then return
    modify fun (s, n) => (s.insert e, if e.isAppOfArity ``letFun 4 then n + 1 else n)
    match e with
    | .letE _ t v b _ => go t; go v; go b
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- The witness of an `Exists.intro` proof term, `none` if the term has another shape. -/
partial def witness? (e : Expr) : Option Expr :=
  match e with
  | .mdata _ e => witness? e
  | .letE _ _ _ b _ => witness? b
  | _ => if e.isAppOfArity ``Exists.intro 4 then some (e.getArg! 2) else none

/-! ### Elaboration under control -/

/-- Parses `src` as one command and elaborates it. Returns the error messages it produced (joined),
or `none`. The messages of the nested command are dropped from the log, so a `timeout` or a failure
does not make `lean` exit non-zero. -/
def elabChecked (src : String) : CommandElabM (Option String) := do
  let stx ← match Parser.runParserCategory (← getEnv) `command src with
    | .ok stx => pure stx
    | .error e => return some s!"parse error: {e}"
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  try
    elabCommand stx
  catch ex =>
    logException ex
  let msgs := (← get).messages
  modify fun s => { s with messages := saved }
  let errs := msgs.toList.filter fun msg => msg.severity matches .error
  if errs.isEmpty then return none
  let strs ← errs.mapM fun msg => msg.data.toString
  return some ("\n".intercalate strs)

def isTimeout (msg : String) : Bool :=
  msg.contains "(deterministic) timeout" || msg.contains "maximum number of heartbeats"

inductive Outcome where
  | ok (ms : Float) (lets : Nat) (letFuns : Nat)
  | timeout
  | error (msg : String)

/-- One timed run: `elabCommand` of the theorem `name`, then the bindings of its witness. -/
def runOnce (name rel : String) (m heartbeats : Nat) : CommandElabM Outcome := do
  let t0 ← IO.monoNanosNow
  let err? ← elabChecked (thmSrc name rel m heartbeats)
  let t1 ← IO.monoNanosNow
  if let some msg := err? then
    return if isTimeout msg then .timeout else .error msg
  let ms := (t1 - t0).toFloat / 1e6
  let some ci := (← getEnv).find? (Name.mkSimple name)
    | return .error s!"{name} is not in the environment after elaboration"
  let some v := ci.value? | return .error s!"{name} has no value"
  let w ← match witness? v with
    | some w => pure w
    | none =>
      progress s!"{name}: the value is not an `Exists.intro`, counting the whole proof term"
      pure v
  return .ok ms (countLets w) (countLetFuns w)

inductive Cell where
  | ok (ms : Float) (lets : Nat) (letFuns : Nat)
  | timeout
  | error
  | skipped
  deriving Inhabited

def median (xs : Array Float) : Float := (xs.qsort (· < ·))[xs.size / 2]!

/-- Copy of the harness's `fmt`: `x` with `digits` decimals. -/
def fmt (x : Float) (digits : Nat := 1) : String :=
  let m := (10 : Float) ^ digits.toFloat
  let r := (x * m).round
  let i := (r / m).floor
  let frac := (r - i * m).toUInt64.toNat
  let fs := toString frac
  s!"{i.toUInt64}.{"".pushn '0' (digits - fs.length)}{fs}"

/-- Median over `reps` runs of one (m, relation); `timeout` or `error` as soon as a run is. -/
def measure (mode rel : String) (m heartbeats reps : Nat) : CommandElabM Cell := do
  let mut times : Array Float := #[]
  let mut last := (0, 0)
  for k in [0:reps] do
    let name := s!"{fnName m}_{mode}_{k}"
    match ← runOnce name rel m heartbeats with
    | .timeout =>
      progress s!"m={m} {mode}: timeout"
      return .timeout
    | .error msg =>
      progress s!"m={m} {mode}: error: {msg}"
      return .error
    | .ok ms lets letFuns =>
      progress s!"m={m} {mode} run {k + 1}/{reps}: {fmt ms} ms, {lets} lets, {letFuns} letFuns"
      times := times.push ms
      last := (lets, letFuns)
  return .ok (median times) last.1 last.2

def cellMs : Cell → String
  | .ok ms .. => fmt ms
  | .timeout => "timeout"
  | .error => "error"
  | .skipped => "skipped"

def cellBindings : Cell → String
  | .ok _ lets letFuns => toString (lets + letFuns)
  | _ => "–"

def envWords (var : String) : IO (Option (List String)) := do
  let some v ← IO.getEnv var | return none
  -- `String.trimAscii` gives a `Slice` in Lean 4.28, `copy` a `String`
  let ws := (v.splitOn " ").map (·.trimAscii.copy) |>.filter (· ≠ "")
  return if ws.isEmpty then none else some ws

def envNat (var : String) (default : Nat) : IO Nat := do
  return ((← IO.getEnv var).bind (·.trimAscii.copy.toNat?)).getD default

def loadAvg : IO String := (do
  let s ← IO.FS.readFile "/proc/loadavg"
  let ws := s.splitOn " " |>.take 3
  return if ws.length == 3 then ", ".intercalate ws else "–") <|> pure "–"

def main : CommandElabM Unit := do
  let sizes := ((← envWords "LLSQ_SIZES").getD ["4", "8", "16", "32", "64", "128"]).filterMap String.toNat?
  let heartbeats ← envNat "LLSQ_HEARTBEATS" 2000000
  let reps := max 1 (← envNat "LLSQ_REPS" 3)
  note s!"Lean {Lean.versionString}, SciLean data_synth, sizes {" ".intercalate (sizes.map toString)}, \
    {heartbeats},000 heartbeats per run, median of {reps}, Elab.async off, synthInstance.maxSize and \
    maxRecDepth 4096, load average at start {← loadAvg}"
  note s!"source m=4: {defSrc 4}"
  emit "| m | forward ms | reverse ms | forward bindings | reverse bindings |"
  emit "|---:|---:|---:|---:|---:|"
  let modes := [("forward", "HasFwdFDeriv"), ("reverse", "HasRevFDeriv")]
  let mut dead : List String := []
  let mut letFunsSeen := false
  for m in sizes do
    let mut cells : Array Cell := #[]
    if let some msg ← elabChecked (defSrc m) then
      progress s!"m={m}: the definition failed: {msg}"
      cells := #[.error, .error]
      dead := modes.map (·.1)
    else
      for (mode, rel) in modes do
        if dead.contains mode then
          cells := cells.push .skipped
          continue
        let c ← measure mode rel m heartbeats reps
        if let .ok _ _ letFuns := c then
          if letFuns > 0 then letFunsSeen := true
        match c with
        | .timeout | .error => dead := mode :: dead
        | _ => pure ()
        cells := cells.push c
    emit s!"| {m} | {cellMs cells[0]!} | {cellMs cells[1]!} | {cellBindings cells[0]!} | {cellBindings cells[1]!} |"
  if letFunsSeen then
    note "some witnesses contain `letFun` applications; the bindings column counts them with the `letE`s"
  note s!"load average at end {← loadAvg}"

end LLSQBench

#eval LLSQBench.main
