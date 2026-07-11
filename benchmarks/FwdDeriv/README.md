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
```

Each repetition starts a fresh `lake env lean` process. `import-0-baseline` measures import/startup;
the remaining rows measure startup plus elaboration. Tactic counters come from
`fwd_deriv (profile := true)` and are independent of process wall time. The four modes are normal
full proof checking, full proof with `debug.skipKernelTC`, synthetic proof closure, and data-only
`#fwd_deriv`. Synthetic tactic mode emits its expected profiling-only warning.

Results default to `benchmarks/FwdDeriv/results/`, which is ignored by Git. Change this with
`--output`. No pass/fail timing threshold is imposed.

Lean's elaborator profiler is opt-in through `--lean-profiler`. The substantially more verbose
trace profiler is separately opt-in through `--trace-profiler`, defaults to a nonzero 50 ms
threshold, and writes `*.trace-profiler.log` files. The runner rejects trace profiling for
`left-mul-65` and projection sizes 32 or larger until a smaller trace has been inspected.
