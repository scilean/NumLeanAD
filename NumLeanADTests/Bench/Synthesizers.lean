module

public meta import NumLeanADTests.Bench.Harness
public meta import NumLeanADTests.Spike.Packing
public meta import NumLeanADTests.Spike.FunVars
public meta import NumLeanADTests.Spike.FinalPass
public meta import NumLeanADTests.Spike.Rev
public import NumLeanAD

/-!
# Registry of the benchmarked synthesizers

`benchmarks/Run.lean` selects from `synthesizers` by name (`BENCH_SYNTH`).
-/

public meta section

namespace NumLeanADTests.Bench

/-- Spike A (Phase 1): `let_rule` with a product context, forward mode, scalar `let` programs. -/
def spikePacking : Synthesizer where
  name := "spike-packing"
  defaultSizes := #[64, 128, 256, 512]
  reverse := false
  families := some ["let chain", "diamond", "repeated squaring"]
  run rel _ f pre := do
    unless rel == `NumLeanAD.HasFwdFDeriv do throwError "spike-packing: forward mode only"
    let (f', proof) ← Spike.Packing.synth pre f
    return (f', proof, {})

/-- Spike B (Phase 1): function variables, connected to the statement by kernel def-eq. -/
def spikeFnVars : Synthesizer where
  name := "spike-fnvars"
  defaultSizes := #[64, 128, 256, 512]
  reverse := false
  families := some ["let chain", "diamond", "repeated squaring"]
  run rel _ f pre := do
    unless rel == `NumLeanAD.HasFwdFDeriv do throwError "spike-fnvars: forward mode only"
    let (f', proof) ← Spike.FunVars.synth pre f
    return (f', proof, {})

/-- Spike C (Phase 1): function variables, connected to the statement by per-binding equalities. -/
def spikeFnVarsEq : Synthesizer where
  name := "spike-fnvars-eq"
  defaultSizes := #[64, 128, 256, 512]
  reverse := false
  families := some ["let chain", "diamond", "repeated squaring"]
  run rel _ f pre := do
    unless rel == `NumLeanAD.HasFwdFDeriv do throwError "spike-fnvars-eq: forward mode only"
    let (f', proof) ← Spike.FunVars.synthEq pre f
    return (f', proof, {})

/-- The engine: `NumLeanAD.DataSynth.synthFwd` for `HasFwdFDeriv`, `synthRev` for the reverse
relations (not yet timed in reverse mode: `reverse := false` until the reverse rows are gated). -/
def fast : Synthesizer where
  name := "fast"
  defaultSizes := #[64, 128, 256, 512]
  reverse := false
  run rel _ _ pre := do
    let r ← if rel == `NumLeanAD.HasFwdFDeriv then NumLeanAD.DataSynth.synthFwd pre
      else NumLeanAD.DataSynth.synthRev pre
    return (r.out, r.proof,
      { isDefEqFallbacks := r.stats.isDefEqFallbacks, instSyntheses := r.stats.instSyntheses,
        normalizeMs := some (r.stats.emitNanos.toFloat / 1e6) })

/-- The forward engine without let normalization (`synthFwd … (normalize := false)`): the raw
output of Phase 1, about 5n bindings. -/
def fastRaw : Synthesizer where
  name := "fast-raw"
  defaultSizes := #[64, 128, 256, 512]
  reverse := false
  run rel _ _ pre := do
    unless rel == `NumLeanAD.HasFwdFDeriv do throwError "fast-raw: forward mode only"
    let r ← NumLeanAD.DataSynth.synthFwd pre (normalize := false)
    return (r.out, r.proof,
      { isDefEqFallbacks := r.stats.isDefEqFallbacks, instSyntheses := r.stats.instSyntheses })

/-- Phase 3 spike: the forward engine, then rounds of one final `Sym.simp` pass with
re-normalization (`Spike.FinalPass.synth`). -/
def spikeFinal : Synthesizer where
  name := "spike-final"
  defaultSizes := #[64, 128, 256, 512]
  reverse := false
  families := some ["let chain", "let chain const", "diamond const", "zero chain"]
  run rel _ _ pre := do
    unless rel == `NumLeanAD.HasFwdFDeriv do throwError "spike-final: forward mode only"
    let (f', proof, _) ← Spike.FinalPass.synth pre
    return (f', proof, {})

/-- Phase 4 spike: reverse mode over the full packed context (`Spike.Rev.synth … false`), the
output the zeros-removed tape (`Out.tape`: the closures forced under `dz`), the primal and the
output side by per-binding equalities. -/
def spikeRevFull : Synthesizer where
  name := "spike-rev-full"
  defaultSizes := #[64, 128, 256, 512]
  forward := false
  reverse := true
  families := some ["let chain", "diamond", "repeated squaring"]
  run rel _ f pre := do
    unless rel == `NumLeanAD.HasRevFDeriv do throwError "spike-rev-full: reverse mode only"
    let (f', proof) ← Spike.Rev.synth pre f false .tape
    return (f', proof, {})

/-- Phase 4 spike: reverse mode with the context restricted to the live variables by
`proj_rule` (`Spike.Rev.synth … true`). -/
def spikeRevProj : Synthesizer where
  name := "spike-rev-proj"
  defaultSizes := #[64, 128, 256, 512]
  forward := false
  reverse := true
  families := some ["let chain", "diamond", "repeated squaring"]
  run rel _ f pre := do
    unless rel == `NumLeanAD.HasRevFDeriv do throwError "spike-rev-proj: reverse mode only"
    let (f', proof) ← Spike.Rev.synth pre f true .tape
    return (f', proof, {})

/-- All synthesizers the harness can time. -/
def synthesizers : Array Synthesizer :=
  #[naive, spikePacking, spikeFnVars, spikeFnVarsEq, fast, fastRaw, spikeFinal, spikeRevFull,
    spikeRevProj]

def findSynthesizer? (name : String) : Option Synthesizer :=
  synthesizers.find? (·.name == name)

end NumLeanADTests.Bench
