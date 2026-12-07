#!/usr/bin/env python3
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Extract the `evaluate` messages of GradBench logs into one file each, for
`gradbench-time --message FILE` (the computation alone, for timing and profiles).

    python3 -I Benchmarks/scripts/gradbench_messages.py RUN_DIR OUT_DIR [--tool scilean]

RUN_DIR holds `<eval>/<tool>.jsonl`; OUT_DIR gets `<eval>-<function>-<description>.json`."""
import json, os, re, sys

run, out = sys.argv[1], sys.argv[2]
tool = sys.argv[sys.argv.index("--tool") + 1] if "--tool" in sys.argv else "scilean"
os.makedirs(out, exist_ok=True)
n = 0
for ev in sorted(os.listdir(run)):
    p = os.path.join(run, ev, tool + ".jsonl")
    if not os.path.exists(p):
        continue
    module = ev
    for line in open(p):
        m = json.loads(line).get("message")
        if not m:
            continue
        if m.get("kind") == "define":
            module = m["module"]
        if m.get("kind") == "evaluate":
            desc = re.sub(r"[^A-Za-z0-9=_.,-]", "_", m.get("description") or str(m["id"]))
            with open(os.path.join(out, f"{ev}-{m['function']}-{desc}.json"), "w") as f:
                json.dump({"module": module, "function": m["function"], "input": m["input"]}, f)
            n += 1
print(f"{n} messages -> {out}")
