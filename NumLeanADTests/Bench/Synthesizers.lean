module

public import NumLeanADTests.Bench.Harness

/-!
# Registry of the benchmarked synthesizers

`benchmarks/Run.lean` selects from `synthesizers` by name (`BENCH_SYNTH`).
-/

@[expose] public section

namespace NumLeanADTests.Bench

/-- All synthesizers the harness can time. -/
def synthesizers : Array Synthesizer := #[naive]

def findSynthesizer? (name : String) : Option Synthesizer :=
  synthesizers.find? (·.name == name)

end NumLeanADTests.Bench
