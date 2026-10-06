module

import NumLeanAD
meta import NumLeanADTests.Bench.Harness

open Lean NumLeanADTests.Bench

meta section

#eval show MetaM Unit from do
  let sizes := ((← IO.getEnv "BENCH_SIZES").getD "8 16 32 64").splitOn " " |>.filter (· ≠ "")
    |>.filterMap String.toNat? |>.toArray
  IO.println s!"Synthesizer: {naive.name}, Lean {Lean.versionString}, sizes {sizes}\n"
  IO.println (← runAll naive sizes)

end
