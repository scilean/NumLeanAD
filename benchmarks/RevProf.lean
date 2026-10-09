module

import NumLeanAD
meta import NumLeanADTests.Spike.Rev
meta import NumLeanADTests.Bench.Harness

/-!
# Kernel-only decomposition of the reverse spike's proof

`lake env lean benchmarks/RevProf.lean`. Per family, size and variant (a `skip` list of
`Spike.Rev.build`, whose parts get `sorryOf` proofs with their statements kept): the input and
`pre` once, the synthesis once (its ms printed), then `REV_REPS` kernel checks of `pre f' := proof`
in rounds over all sizes and variants of the family, so that a disturbance of the machine is spread
over them; a cell is the minimum in ms with the 1-minute load average when it was taken and the
heartbeats the check allocates (thousands, the unit of `maxHeartbeats`; deterministic, unlike the
ms). Then per family the derived tables, in ms and in heartbeats: per variant, and per part the cost
attributed to it, the full proof's minus the variant's that skips it, with the exponents between
the two largest and between the first and the last size; the full proof's kernel ms per source
binding and its synthesis ms at the largest size. Environment: `REV_FAMS` (comma-separated, default
`let chain,diamond,repeated squaring`), `REV_SIZES` (default `128 256 512`), `REV_CAND` (`proj`,
default, or `full`), `REV_VARIANTS` (`;`-separated skip lists, default
`;e;hf;vG;vp;v;t;hf';h'';upd;hf,hf';hf,hf',upd`, the empty one the full proof), `REV_REPS`
(default 3) and the harness's `BENCH_HEARTBEATS` (a check or synthesis over it is a `timeout`).
Stdout only. On a hybrid CPU, `taskset` to the performance cores keeps the ms comparable.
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

/-- The exponent between two sizes, `–` unless both values are positive. -/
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

/-- One kernel check of `pre f' := proof` under the harness budget: its ms and the heartbeats it
allocated (thousands), `none` on a timeout. The `declaration uses sorry` message of a skipped
variant is dropped. -/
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

/-- A synthesized variant: `pre`, `f'` and the proof (`none` on a timeout), the synthesis ms. -/
abbrev Built := Option (Expr × Expr × Expr) × Float

/-- The best kernel check of a cell so far: ms, thousands of heartbeats, the load when it was taken. -/
abbrev Best := Option (Float × Float × String)

#eval show MetaM Unit from do
  let fams := (← envWords "REV_FAMS" ",").getD ["let chain", "diamond", "repeated squaring"]
  let sizes := (((← envWords "REV_SIZES" " ").getD ["128", "256", "512"]).filterMap String.toNat?).toArray
  let cand := ((← IO.getEnv "REV_CAND").map (·.trimAscii.toString)).getD "proj"
  unless ["proj", "full"].contains cand do throwError "REV_CAND: {cand} (proj, full)"
  let restrict := cand == "proj"
  let vs := ((← IO.getEnv "REV_VARIANTS").getD ";e;hf;vG;vp;v;t;hf';h'';upd;hf,hf';hf,hf',upd")
  let variants := ((vs.splitOn ";").map fun v =>
    (v.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray
  let reps := ((← IO.getEnv "REV_REPS").bind (·.trimAscii.toString.toNat?)).getD 3
  let rel := ``NumLeanAD.HasRevFDeriv
  let K := mkConst ``Real
  say s!"# Reverse spike kernel profile: {cand}, sizes {sizes}, {reps} kernel checks per cell, \
    {← getRunBudget},000 heartbeats per run, load at start {← loadAvg}"
  for famName in fams do
    let some fam := families.find? (·.name == famName)
      | throwError "REV_FAMS: unknown family {famName}"
    say s!"\n## {famName}\n"
    -- every size and variant synthesized once (`built[i][v]`)
    let mut built : Array (Array Built) := #[]
    for n in sizes do
      let pre? ← catchBudget do
        let f ← fam.gen n
        return (f, ← mkPre rel K f)
      let mut bs : Array Built := #[]
      for v in variants do
        let t0 ← IO.monoNanosNow
        let r ← match pre? with
          | some (f, pre) => catchBudget do
            let (f', proof) ← Spike.Rev.synth pre f restrict .tape v
            return (pre, f', proof)
          | none => pure none
        let t1 ← IO.monoNanosNow
        bs := bs.push (r, (t1 - t0).toFloat / 1e6)
      built := built.push bs
    -- the kernel checks in rounds over all sizes and variants; a timeout ends a cell
    let mut best : Array (Array Best) := built.map (·.map fun _ => none)
    let mut dead : Array (Array Bool) := built.map (·.map (·.1.isNone))
    for r in [0:reps] do
      for h : i in [0:built.size] do
        for h : vi in [0:built[i].size] do
          if let (some (pre, f', proof), _) := built[i][vi] then
            unless (dead[i]!)[vi]! do
              let load := ((← loadAvg).splitOn " ").headD "–"
              match ← kernelCheck pre f' proof with
              | some (ms, hb) =>
                let b := match (best[i]!)[vi]! with
                  | some (b, hb', l) => if b ≤ ms then (b, hb', l) else (ms, hb, load)
                  | none => (ms, hb, load)
                best := best.modify i (·.set! vi (some b))
              | none =>
                dead := dead.modify i (·.set! vi true)
                best := best.modify i (·.set! vi none)
      IO.eprintln s!"{famName}: round {r + 1} of {reps} done, load {← loadAvg}"
    say s!"| n | variant | synthesis ms | kernel ms (min) | kernel kHb | load (1 min) at the min |\n\
      |---:|---|---:|---:|---:|---:|"
    for h : i in [0:sizes.size] do
      for h : vi in [0:variants.size] do
        let (r, sMs) := (built[i]!)[vi]!
        let k := (best[i]!)[vi]!
        say s!"| {sizes[i]} | {variantName variants[vi]} | {if r.isSome then fmt sMs else "timeout"} | \
          {(k.map (fmt ·.1)).getD "timeout"} | {(k.map (fmt ·.2.1 0)).getD "timeout"} | \
          {(k.map (·.2.2)).getD "–"} |"
    let some fullIdx := variants.findIdx? (·.isEmpty)
      | say "(no full-proof variant: no derived table)"; continue
    let hdr := s!"| {" | ".intercalate (sizes.toList.map (s!"n = {·}"))} | \
      exp {sizes[sizes.size-2]?.getD 0}→{sizes.back?.getD 0} | exp {sizes[0]?.getD 0}→{sizes.back?.getD 0} |"
    let sep := s!"|---|{"".intercalate (List.replicate (sizes.size + 2) "---:|")}"
    for (unit, sel) in [("ms", fun (b : Best) => b.map (·.1)), ("kHb", fun (b : Best) => b.map (·.2.1))] do
      -- `data[v][i]`: the variant's cells by size
      let data := (Array.range variants.size).map fun vi => best.map fun bs => sel bs[vi]!
      let full := data[fullIdx]!
      say s!"\n### {famName}: kernel {unit} per variant\n\n| variant {hdr}\n{sep}"
      for h : vi in [0:variants.size] do
        say (row sizes (variantName variants[vi]) data[vi]!)
      say s!"\n### {famName}: kernel {unit} attributed to a part (full proof − the variant skipping \
        it)\n\n| part {hdr}\n{sep}"
      for h : vi in [0:variants.size] do
        let v := variants[vi]
        unless v.isEmpty do
          let cells := (Array.range sizes.size).map fun i => match full[i]!, (data[vi]!)[i]! with
            | some a, some b => some (a - b)
            | _, _ => none
          say (row sizes (",".intercalate v) cells)
    let nL := sizes.back?.getD 0
    let last := sizes.size - 1
    let perB := ((best[last]!)[fullIdx]!).map fun b => fmt (b.1 / nL.toFloat) 2
    let (r, sMs) := (built[last]!)[fullIdx]!
    say s!"\nfull proof at n = {nL}: {perB.getD "timeout"} kernel ms per source binding, synthesis \
      {if r.isSome then fmt sMs else "timeout"} ms"

end
