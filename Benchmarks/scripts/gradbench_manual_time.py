# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Time GradBench's C++ `tools/manual` binaries on the reference inputs, for comparison with `gradbench-time`.

Each reference file (`Benchmarks/gradbench/reference/*.json`) holds the eval's input; the binary gets it with
`min_runs` set and reports one `evaluate` time per run through the GradBench protocol. Output: a Markdown table
with the median and minimum `evaluate` time in microseconds per file and function.

    python3 -I Benchmarks/scripts/gradbench_manual_time.py --gradbench ~/Documents/gradbench --reps 50 --taskset 3
"""
import argparse
import json
import os
import statistics
import subprocess
import sys
import tempfile

REF = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "Benchmarks", "gradbench", "reference")

# the functions `tools/manual` implements per eval (the primal first)
FUNCTIONS = {
    "hello": ["square", "double"],
    "llsq": ["primal", "gradient"],
    "lse": ["primal", "gradient"],
    "ode": ["primal", "gradient"],
    "det": ["primal", "gradient"],
    "kmeans": ["cost", "dir"],
    "gmm": ["objective", "jacobian"],
    "lstm": ["objective", "jacobian"],
    "ba": ["objective", "jacobian"],
    "ht": ["objective", "jacobian"],
}


def run(binary, inp, fn, reps, taskset, tmpdir):
    """Run `binary <input> <fn>` and return the list of `evaluate` nanoseconds."""
    path = os.path.join(tmpdir, "input.json")
    with open(path, "w") as f:
        json.dump(inp, f)
    cmd = ([f"taskset", "-c", taskset] if taskset else []) + [binary, path, fn]
    times = []
    # `hello`'s input is a bare number, so `min_runs` cannot be set: repeat the process instead
    for _ in range(reps if not isinstance(inp, dict) else 1):
        out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
        for line in out.splitlines():
            if line.startswith('{"name": "evaluate"'):
                times.append(json.loads(line)["nanoseconds"])
    return times


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--gradbench", required=True, help="GradBench checkout with tools/manual/bin built")
    p.add_argument("--reps", type=int, default=50)
    p.add_argument("--taskset", default="", help="CPU list for taskset, e.g. 3")
    p.add_argument("--inputs", default="", help="comma-separated substrings of the file names to time")
    a = p.parse_args()
    bindir = os.path.join(a.gradbench, "tools", "manual", "bin")
    index = json.load(open(os.path.join(REF, "index.json")))
    sel = [s for s in a.inputs.split(",") if s]
    print("| eval | input | function | median µs | min µs |")
    print("|---|---|---|---:|---:|")
    with tempfile.TemporaryDirectory() as tmpdir:
        for fname in index["files"]:
            if sel and not any(s in fname for s in sel):
                continue
            d = json.load(open(os.path.join(REF, fname)))
            ev, inp = d["eval"], d["input"]
            if ev not in FUNCTIONS:
                continue
            binary = os.path.join(bindir, ev)
            full = inp if not isinstance(inp, dict) else {**inp, "min_runs": a.reps, "min_seconds": 0}
            for fn in FUNCTIONS[ev]:
                try:
                    ts = run(binary, full, fn, a.reps, a.taskset, tmpdir)
                except subprocess.CalledProcessError as e:
                    print(f"| {ev} | {fname} | {fn} | failed | {e.stderr.strip()[:60]} |")
                    continue
                print(f"| {ev} | {fname} | {fn} | {statistics.median(ts) / 1000:.1f} | {min(ts) / 1000:.1f} |")
                sys.stdout.flush()


if __name__ == "__main__":
    main()
