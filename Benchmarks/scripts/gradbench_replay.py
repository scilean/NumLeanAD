#!/usr/bin/env python3
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Replay GradBench evaluations from a log against a tool binary: exact eval inputs, no eval process.

    python3 -I Benchmarks/scripts/gradbench_replay.py LOG.jsonl [--function F] [--desc D] [--runs N]
        [--seconds S] [--tool BIN] [--cpu C] [--first]

LOG is a `gradbench repo run -o` log (`<eval>/<tool>.jsonl`): its `evaluate` messages carry the
whole input. The selected ones (function equal to F, description containing D; `--first` keeps the
first match only) are sent to BIN (default `.lake/build/bin/gradbench`) with `min_runs = N`
(default 10) and `min_seconds = S` (default 0), after `start` and `define`, pinned with
`taskset -c C` when `--cpu` is given. One line per evaluation: function, description, runs, median and
minimum of the tool's `evaluate` timings. `PROF_PRELOAD=…/sampler.so PROF_OUT=prefix` profiles the
tool (`Benchmarks/scripts/prof/`; the sampler is preloaded into the tool only).
"""

import json
import os
import statistics
import subprocess
import sys


def main():
    a = sys.argv[1:]
    log = a.pop(0)
    opt = {"--function": None, "--desc": None, "--runs": "10", "--seconds": "0",
           "--tool": os.path.join(".lake", "build", "bin", "gradbench"), "--cpu": None}
    first = False
    while a:
        k = a.pop(0)
        if k == "--first":
            first = True
        else:
            opt[k] = a.pop(0)
    evs, module, ev_name = [], None, None
    for line in open(log):
        d = json.loads(line)
        m = d.get("message")
        if not m:
            continue
        if m.get("kind") == "start":
            ev_name = m.get("eval")
        if m.get("kind") == "define":
            module = m["module"]
        if m.get("kind") == "evaluate":
            if opt["--function"] and m["function"] != opt["--function"]:
                continue
            if opt["--desc"] and opt["--desc"] not in (m.get("description") or ""):
                continue
            evs.append(m)
            if first:
                break
    if not evs:
        sys.exit("no evaluation selected")
    msgs = [{"id": 0, "kind": "start", "eval": ev_name}, {"id": 1, "kind": "define", "module": module}]
    for i, m in enumerate(evs):
        m = dict(m, id=2 + i)
        if isinstance(m.get("input"), dict):
            m["input"] = dict(m["input"], min_runs=int(opt["--runs"]), min_seconds=float(opt["--seconds"]))
        msgs.append(m)
    cmd = [opt["--tool"]]
    if opt["--cpu"] is not None:
        cmd = ["taskset", "-c", opt["--cpu"]] + cmd
    env = dict(os.environ)
    if env.get("PROF_PRELOAD"):  # the profiler for the tool only, not for this script
        env["LD_PRELOAD"] = env["PROF_PRELOAD"]
    p = subprocess.run(cmd, input="".join(json.dumps(m) + "\n" for m in msgs), capture_output=True, text=True,
                       env=env)
    resps = [json.loads(l) for l in p.stdout.splitlines() if l.strip()]
    by_id = {r.get("id"): r for r in resps}
    for i, m in enumerate(evs):
        r = by_id.get(2 + i, {})
        ts = [t["nanoseconds"] for t in r.get("timings", []) if t.get("name") == "evaluate"]
        if not r.get("success") or not ts:
            print(f"{m['function']:10} {m.get('description')}: FAILED (exit {p.returncode}) {r.get('error')} {p.stderr[-300:]}")
            continue
        print(f"{m['function']:10} {m.get('description') or '':28} runs {len(ts):4}  "
              f"median {statistics.median(ts) / 1e3:12.1f} µs  min {min(ts) / 1e3:12.1f} µs")


if __name__ == "__main__":
    main()
