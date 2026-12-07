# Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Run one GradBench eval against the NumLean tool, without the gradbench CLI (stdlib only).

Usage: python3 -I Benchmarks/scripts/gradbench_run.py <eval> [eval args...]
  env GRADBENCH (default /home/lecopivo/Documents/gradbench), TOOL (default .lake/build/bin/gradbench),
  PYTHON (interpreter with numpy, pydantic, scipy, dataclasses_json; default python3).
The eval runs from the gradbench root (data paths and tools/manual/bin are relative to it) with
PYTHONPATH=python/gradbench (so not in isolated mode); every
message and response is logged to stderr; a per-evaluate table with the eval's validation is printed.
"""
import json, os, subprocess, sys
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
gb = os.environ.get("GRADBENCH", "/home/lecopivo/Documents/gradbench")
tool = os.environ.get("TOOL", os.path.join(root, ".lake", "build", "bin", "gradbench"))
ev, args = sys.argv[1], sys.argv[2:]
env = dict(os.environ, PYTHONPATH=os.path.join(gb, "python", "gradbench"))
e = subprocess.Popen([os.environ.get("PYTHON", "python3"), f"python/gradbench/gradbench/evals/{ev}/run.py", *args],
                     cwd=gb, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
t = subprocess.Popen([tool], cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
evaluates, rows = {}, []
while True:
    line = e.stdout.readline()
    if not line: break
    print("eval:", line.rstrip()[:200], file=sys.stderr)
    msg = json.loads(line)
    t.stdin.write(line); t.stdin.flush()
    resp = t.stdout.readline()
    print("tool:", resp.rstrip()[:200], file=sys.stderr)
    e.stdin.write(resp); e.stdin.flush()
    r = json.loads(resp)
    if msg["kind"] == "evaluate":
        evaluates[msg["id"]] = [msg["function"], msg.get("description", ""), r.get("success"), r.get("error", ""), None, ""]
    elif msg["kind"] == "analysis":
        evaluates[msg["of"]][4] = msg["valid"]; evaluates[msg["of"]][5] = msg.get("error", "").splitlines()[0][:80] if msg.get("error") else ""
    elif msg["kind"] == "define":
        rows.append(f"define {msg['module']}: success={r.get('success')}")
e.wait(); t.stdin.close(); t.wait()
print(f"eval {ev}: exit {e.returncode}, tool exit {t.returncode}")
for row in rows: print(row)
print(f"{'function':10}{'description':24}{'success':9}{'valid':7}note")
for _, (fn, d, ok, err, valid, verr) in sorted(evaluates.items()):
    print(f"{fn:10}{d:24}{str(ok):9}{str(valid):7}{err or verr}")
