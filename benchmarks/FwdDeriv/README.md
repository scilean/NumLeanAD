# Forward derivative benchmarks

These benchmarks are intentionally outside the `NumLeanAD` library and are not imported by
`NumLeanAD.lean`. The runner retains every generated Lean source, complete compiler log, and a raw
CSV file, so a reported point can be inspected and rerun directly.

From the repository root:

```sh
python3 benchmarks/FwdDeriv/run.py --suite core --repetitions 3
python3 benchmarks/FwdDeriv/run.py --suite representative --repetitions 3
python3 benchmarks/FwdDeriv/run.py --suite core --case left-mul --mode full --repetitions 3
python3 benchmarks/FwdDeriv/run.py --suite core --case left-mul --size 65 --mode full --repetitions 1 --lean-profiler
python3 benchmarks/FwdDeriv/run.py --suite core --case left-mul --size 17 --mode full --repetitions 1 --trace-profiler --trace-threshold 50
python3 benchmarks/FwdDeriv/run.py --suite representative --case projection-one --size 16 --mode full --product-projection both --repetitions 3
python3 benchmarks/FwdDeriv/run.py --suite representative --case projection-one --size 16 --mode full --product-projection both --warm-runs 6
```

Each repetition starts a fresh `lake env lean` process. `import-0-baseline` measures import/startup;
the remaining rows measure startup plus elaboration. Tactic counters come from
`fwd_deriv (profile := true)` and are independent of process wall time. The four modes are normal
full proof checking, full proof with `debug.skipKernelTC`, synthetic proof closure, and data-only
`#fwd_deriv`. Synthetic tactic mode emits its expected profiling-only warning.
Warm generation preserves the same four forms. Expected-failure `unsupported` cases are rejected
with `--warm-runs` rather than recorded with theorem semantics.

Results default to `benchmarks/FwdDeriv/results/`, which is ignored by Git. Change this with
`--output`. No pass/fail timing threshold is imposed.

Lean's elaborator profiler is opt-in through `--lean-profiler`. The substantially more verbose
trace profiler is separately opt-in through `--trace-profiler`, defaults to a nonzero 50 ms
threshold, and writes `*.trace-profiler.log` files. The runner rejects trace profiling for
`left-mul-65` and projection sizes 32 or larger until a smaller trace has been inspected.

`--product-projection old|new|both` emits the tactic option explicitly as
`(productProjection := false|true)` and defaults to the production `true` path. Explicit `false`
benchmarks the complete legacy MetaM path. `--warm-runs N` writes `N` distinct named declarations with
the same generated shape and mask into one Lean source, enables `profiler true`, and retains every
per-declaration tactic profile in the log and the CSV `profiles` field. This avoids reusing a theorem
result while exposing any process-local shape/declaration reuse. Use at least six runs to report the
first use and median/p90 of the five subsequent uses. Repeated invocations with the same output
directory append rows to `raw.csv`.

`python3 benchmarks/FwdDeriv/run.py --smoke-check` checks the generated warm forms without running
Lean. A syntax smoke should additionally run a small supported case in each warm mode.
