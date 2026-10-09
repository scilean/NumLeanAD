module

import NumLeanAD
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.Bench.Harness

/-!
# Kernel-only decomposition of the reverse spike's proof

`lake env lean benchmarks/RevProf.lean`. Per family, size and variant (a `skip` list of
`Spike.Rev.build`, whose parts get `sorryOf` proofs with their statements kept): the synthesis once
and the minimum of `REV_REPS` kernel checks of `pre f' := proof` (in rounds over the variants) with
the heartbeats a check allocates; then per family the derived tables, in ms and in heartbeats, the
cost attributed to a part being the full proof's minus the variant's that skips it. Environment:
`REV_FAMS` (comma-separated), `REV_SIZES`, `REV_CAND` (`proj` or `full`), `REV_VARIANTS`
(`;`-separated skip lists, the empty one the full proof), `REV_REPS`, and the harness's
`BENCH_HEARTBEATS`. Stdout only.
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

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- `fmt` with a sign. -/
def fmtS (x : Float) (digits : Nat := 1) : String :=
  if x < 0 then "-" ++ fmt (-x) digits else fmt x digits

/-- The exponent between two sizes, `–` unless both times are positive. -/
def expo (n₁ n₂ : Nat) (t₁ t₂ : Option Float) : String :=
  match t₁, t₂ with
  | some a, some b =>
    if a > 0 && b > 0 then fmtS (Float.log (b / a) / Float.log (n₂.toFloat / n₁.toFloat)) 2 else "–"
  | _, _ => "–"

def variantName (v : List String) : String :=
  match v with
  | [] => "full proof"
  | ["hf", "hf'"] => "hf,hf' (Update telescope alone)"
  | ["hf", "hf'", "upd"] => "hf,hf',upd (floor)"
  | _ => ",".intercalate v

/-- One kernel check of `pre f' := proof`: its ms and the heartbeats it allocated (thousands,
deterministic, unlike the ms on a loaded machine), `none` on a timeout. The `declaration uses sorry`
message of a skipped variant is dropped. -/
def kernelCheck (pre f' proof : Expr) : MetaM (Option (Float × Float)) := do
  let decl : Declaration := .thmDecl
    { name := `NumLeanADTests.RevProf.thm, levelParams := [], type := mkApp pre f', value := proof }
  let msgs := (← getThe Core.State).messages
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let r ← catchBudget <| withoutModifyingEnv <| withOptions (Elab.async.set · false) <|
    addDecl decl
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  modifyThe Core.State fun s => { s with messages := msgs }
  return r.map fun _ => ((t1 - t0).toFloat / 1e6, (h1 - h0).toFloat / 1e3)

/-- A row of a table: the label, the cells per size and the exponents (last two sizes, first to last). -/
def row (sizes : Array Nat) (label : String) (cells : Array (Option Float)) : String :=
  let c := cells.map fun | some x => fmtS x | none => "timeout"
  let k := sizes.size
  let e₁ := if k ≥ 2 then expo sizes[k-2]! sizes[k-1]! cells[k-2]! cells[k-1]! else "–"
  let e₂ := if k ≥ 2 then expo sizes[0]! sizes[k-1]! cells[0]! cells[k-1]! else "–"
  s!"| {label} | {" | ".intercalate c.toList} | {e₁} | {e₂} |"

#eval show MetaM Unit from do
  let fams := (← envWords "REV_FAMS" ",").getD ["let chain", "diamond", "repeated squaring"]
  let sizes := (((← envWords "REV_SIZES" " ").getD ["128", "256", "512"]).filterMap String.toNat?).toArray
  let cand := ((← IO.getEnv "REV_CAND").map (·.trimAscii.toString)).getD "proj"
  unless ["proj", "full"].contains cand do throwError "REV_CAND: {cand} (proj, full)"
  let restrict := cand == "proj"
  let vs := ((← IO.getEnv "REV_VARIANTS").getD ";e;hf;vG;vp;v;t;hf';h'';upd;hf,hf';hf,hf',upd")
  let variants := (vs.splitOn ";").map fun v =>
    (v.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")
  let reps := ((← IO.getEnv "REV_REPS").bind (·.trimAscii.toString.toNat?)).getD 3
  let rel := ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  say s!"# Reverse spike kernel profile: {cand}, sizes {sizes}, {reps} kernel checks per variant, \
    {← getRunBudget},000 heartbeats per run, load at start {← loadAvg}"
  for famName in fams do
    let some fam := families.find? (·.name == famName)
      | throwError "REV_FAMS: unknown family {famName}"
    say s!"\n## {famName}\n\n| n | variant | synthesis ms | kernel ms (min) | kernel kHb | load |\n\
      |---:|---|---:|---:|---:|---|"
    -- `kern[v][i]`, `kHb[v][i]`: the kernel ms and heartbeats of variant `v` at size `i`;
    -- `synthMs[i]` of the full proof
    let mut kern : Array (Array (Option Float)) := variants.toArray.map fun _ => #[]
    let mut kHb : Array (Array (Option Float)) := variants.toArray.map fun _ => #[]
    let mut synthMs : Array (Option Float) := #[]
    for n in sizes do
      let pre? ← catchBudget do
        let f ← fam.gen n
        return (f, ← mkPre rel K f)
      -- every variant synthesized once, then the checks in rounds over the variants, so that a
      -- disturbance of the machine hits all variants of a size alike
      let mut built : Array (Option (Expr × Expr × Expr) × Float) := #[]
      for v in variants do
        let t0 ← IO.monoNanosNow
        let r ← match pre? with
          | some (f, pre) => catchBudget do
            let (f', proof) ← Spike.Rev.synth pre f restrict .tape v
            return (pre, f', proof)
          | none => pure none
        let t1 ← IO.monoNanosNow
        built := built.push (r, (t1 - t0).toFloat / 1e6)
      let mut best : Array (Option (Float × Float)) := built.map fun _ => none
      let mut dead : Array Bool := built.map (·.1.isNone)
      for _ in [0:reps] do
        for h : vi in [0:built.size] do
          if let (some (pre, f', proof), _) := built[vi] then
            unless dead[vi]! do
              match ← kernelCheck pre f' proof with
              | some (ms, hb) =>
                best := best.set! vi (some (match best[vi]! with
                  | some (b, _) => (min b ms, hb)
                  | none => (ms, hb)))
              | none =>
                dead := dead.set! vi true
                best := best.set! vi none
      for h : vi in [0:variants.length] do
        let v := variants[vi]
        let (r, sMs) := built[vi]!
        let k := best[vi]!
        if v.isEmpty then synthMs := synthMs.push (r.map fun _ => sMs)
        kern := kern.modify vi (·.push (k.map (·.1)))
        kHb := kHb.modify vi (·.push (k.map (·.2)))
        say s!"| {n} | {variantName v} | {if r.isSome then fmt sMs else "timeout"} | \
          {(k.map (fmt ·.1)).getD "timeout"} | {(k.map (fmt ·.2 0)).getD "timeout"} | {← loadAvg} |"
    let some fullIdx := variants.findIdx? (·.isEmpty)
      | say "(no full-proof variant: no derived table)"; continue
    let hdr := s!"| {" | ".intercalate (sizes.toList.map (s!"n = {·}"))} | \
      exp {sizes[sizes.size-2]?.getD 0}→{sizes.back?.getD 0} | exp {sizes[0]?.getD 0}→{sizes.back?.getD 0} |"
    let sep := s!"|---|{"".intercalate (List.replicate (sizes.size + 2) "---:|")}"
    for (unit, data) in [("ms", kern), ("kHb", kHb)] do
      let full := data[fullIdx]!
      say s!"\n### {famName}: kernel {unit} per variant\n\n| variant {hdr}\n{sep}"
      for h : vi in [0:variants.length] do
        say (row sizes (variantName variants[vi]) data[vi]!)
      say s!"\n### {famName}: kernel {unit} attributed to a part (full proof − the variant skipping \
        it)\n\n| part {hdr}\n{sep}"
      for h : vi in [0:variants.length] do
        let v := variants[vi]
        unless v.isEmpty do
          let cells := (Array.range sizes.size).map fun i => match full[i]!, (data[vi]!)[i]! with
            | some a, some b => some (a - b)
            | _, _ => none
          say (row sizes (",".intercalate v) cells)
    let full := kern[fullIdx]!
    let nL := sizes.back?.getD 0
    let perB := (full.back?.join).map fun t => fmt (t / nL.toFloat) 2
    say s!"\nfull proof at n = {nL}: {perB.getD "timeout"} kernel ms per source binding, synthesis \
      {((synthMs.back?.join).map (fmt ·)).getD "timeout"} ms"

end
