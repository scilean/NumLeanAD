module

public import NumLeanADTests.Bench.Harness
public import NumLeanADTests.Spike.Packing
public import NumLeanADTests.Spike.FunVars

/-!
# Registry of the benchmarked synthesizers

`benchmarks/Run.lean` selects from `synthesizers` by name (`BENCH_SYNTH`).
-/

@[expose] public section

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

/-- All synthesizers the harness can time. -/
def synthesizers : Array Synthesizer := #[naive, spikePacking, spikeFnVars, spikeFnVarsEq]

def findSynthesizer? (name : String) : Option Synthesizer :=
  synthesizers.find? (·.name == name)

end NumLeanADTests.Bench
