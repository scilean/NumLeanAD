#!/usr/bin/env python3
# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Build a local results page from GradBench logs: one tool against others, side by side.

    python3 -I Benchmarks/scripts/gradbench_site.py RUN_DIR OUT_DIR [--tools scilean,manual]

RUN_DIR holds `<eval>/<tool>.jsonl` (the logs of `gradbench repo run -o`) and optionally `load.txt`
(free text shown as the run's conditions, e.g. the machine, the pinning and the load averages).
OUT_DIR receives `index.html` (the page, `gradbench_site.html` next to this script) and `data.js`
(the numbers). Open `OUT_DIR/index.html` directly or serve the directory
(`python3 -m http.server -d OUT_DIR`). Stdlib only.

Per evaluation and tool: whether the tool succeeded, the eval's verdict (`analysis`), and the
`evaluate` timings (every run, in nanoseconds), summarized as minimum, median and count.
Evaluations are matched across tools by their position among the evaluations of the same function
and description.
"""

import json
import os
import shutil
import statistics
import sys


def read_log(path):
    msgs, resps = {}, {}
    order = []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        d = json.loads(line)
        if "message" in d:
            m = d["message"]
            msgs[m["id"]] = m
            order.append(m["id"])
        elif "response" in d:
            r = d["response"]
            resps[r.get("id")] = r
    tool = next((r.get("tool") for r in resps.values() if r.get("tool")), None)
    verdict = {}
    for i in order:
        m = msgs[i]
        if m.get("kind") == "analysis":
            verdict[m["of"]] = (m.get("valid"), m.get("error"))
    rows = []
    for i in order:
        m = msgs[i]
        if m.get("kind") != "evaluate":
            continue
        inp = m.get("input")
        params = {}
        if isinstance(inp, dict):
            params = {k: v for k, v in inp.items()
                      if isinstance(v, (int, float, str, bool)) and k not in ("min_runs", "min_seconds")}
        r = resps.get(i, {})
        ts = [t["nanoseconds"] for t in r.get("timings", []) if t.get("name") == "evaluate"]
        valid, err = verdict.get(i, (None, None))
        rows.append({
            "function": m.get("function"),
            "description": m.get("description") or ", ".join(f"{k}={v}" for k, v in params.items()),
            "success": r.get("success", False) if r else False,
            "error": r.get("error") or err,
            "valid": valid,
            "runs": len(ts),
            "min": min(ts) if ts else None,
            "median": statistics.median(ts) if ts else None,
        })
    return tool, rows


def main():
    args = sys.argv[1:]
    tools = ["scilean", "manual"]
    if "--tools" in args:
        k = args.index("--tools")
        tools = args[k + 1].split(",")
        del args[k:k + 2]
    run_dir, out_dir = args
    evals = []
    for ev in sorted(os.listdir(run_dir)):
        d = os.path.join(run_dir, ev)
        if not os.path.isdir(d):
            continue
        per_tool = {}
        for t in tools:
            p = os.path.join(d, f"{t}.jsonl")
            if os.path.exists(p):
                per_tool[t] = read_log(p)[1]
        if not per_tool:
            continue
        # match rows by (function, description, occurrence)
        keys, table = [], {}
        for t, rows in per_tool.items():
            seen = {}
            for r in rows:
                k0 = (r["function"], r["description"])
                n = seen.get(k0, 0)
                seen[k0] = n + 1
                k = (*k0, n)
                if k not in table:
                    table[k] = {}
                    keys.append(k)
                table[k][t] = {x: r[x] for x in ("success", "error", "valid", "runs", "min", "median")}
        evals.append({
            "name": ev,
            "rows": [{"function": k[0], "description": k[1], "tools": table[k]} for k in keys],
        })
    meta = {"tools": tools}
    lp = os.path.join(run_dir, "load.txt")
    if os.path.exists(lp):
        meta["conditions"] = open(lp).read()
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, "data.js"), "w") as f:
        f.write("window.BENCH = ")
        json.dump({"meta": meta, "evals": evals}, f)
        f.write(";\n")
    shutil.copy(os.path.join(os.path.dirname(os.path.abspath(__file__)), "gradbench_site.html"),
                os.path.join(out_dir, "index.html"))
    n = sum(len(e["rows"]) for e in evals)
    print(f"{len(evals)} evals, {n} evaluations -> {out_dir}/index.html")


if __name__ == "__main__":
    main()
