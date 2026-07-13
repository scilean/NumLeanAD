import NumLeanAD.Tactic.FwdDerivSym.Pattern

namespace NumLean.Tactic.FwdDerivSym.S3Benchmark

open Lean Meta NumLean.Tactic.FwdDerivSym

run_meta do
  let compileStart ← IO.monoNanosNow
  let db ← getCompiledRules
  let compile ← (· - compileStart) <$> IO.monoNanosNow
  let lookupStart ← IO.monoNanosNow
  let mut allocated := 0
  for _ in [:10000] do
    allocated := allocated + (coarseCandidates db (some ``HAdd.hAdd)).size
  let lookup ← (· - lookupStart) <$> IO.monoNanosNow
  logInfo m!"fwd_deriv_sym S3 benchmark: freshCompile={compile / 1000000}ms, rules={db.rules.size}, lookup10000={lookup / 1000000}ms, candidateCount={allocated}, resultArrays=10000"

end NumLean.Tactic.FwdDerivSym.S3Benchmark
