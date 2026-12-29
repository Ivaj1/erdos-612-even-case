"""Rebuild only the dependency graph of notes CVIII and CIX in a fresh directory."""
import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent
CHECKS = ROOT / "checks"
EVIDENCE = ROOT / "evidence"
IMPORTED = json.loads((CHECKS / "inherited.json").read_text())
AUDITS = {"Audit115": ("audit115", 42), "Audit116": ("audit116", 43),
          "AuditBridge": ("bridge", 6)}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def records(path):
    for line in path.read_text().splitlines():
        expected, name = line.split("  ")
        yield name, expected


def read(name):
    if name in IMPORTED:
        path, _, member = IMPORTED[name].partition("!")
        if member:
            with zipfile.ZipFile(OLD / path) as z:
                return z.read(member)
        return (OLD / path).read_bytes()
    kind = {".lean": "src", ".txt": "evidence", ".py": "checks", ".sh": "checks", ".cpp": "checks"}
    return (ROOT / kind[Path(name).suffix] / name).read_bytes()


def inputs(ids):
    files = {}
    for num in ids:
        for name, checksum in records(CHECKS / f"inputs{num}.sha256"):
            require(Path(name).name == name, name)
            data = read(name)
            require(digest(data) == checksum and files.setdefault(name, data) == data,
                    f"Input mismatch: {name}")
    return files


def write_files(folder, files):
    for name, data in files.items():
        (folder / name).write_bytes(data)


def run(cmd, cwd, env):
    result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"{cmd[0]} failed\n{result.stdout.decode()}")
    return result.stdout


def build(work, jobs, replay, controls_only):
    lib = work / "lib"
    lib.mkdir()
    env = dict(os.environ, LEAN_PATH=str(lib), LEAN_NUM_THREADS="1",
               PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    files = inputs([115, 116])
    files["AuditBridge.lean"] = (CHECKS / "AuditBridge.lean").read_bytes()
    write_files(work, files)
    if controls_only:
        checks(work, env)
        return
    tools = run(["lean", "--version"], work, env).decode().strip()
    require("version 4.37.1," in tools, "Expected Lean 4.37.1, got " + tools)
    print(tools, flush=True)
    src = {p.stem: p.read_text() for p in work.glob("*.lean")}
    require(len(src) == 101 and len(IMPORTED) == 81, "Unexpected number of inputs")
    deps = {}
    statements = set()
    queries = set()
    for name, text in src.items():
        bad = re.search(r"\b(sorry|admit|axiom|unsafe|sorryAx|native_decide|implemented_by|extern)\b", text)
        require(not bad, f"Inspect {name} for forbidden tokens")
        deps[name] = [m for m in re.findall(r"^import (\w+)$", text, re.M) if m != "Std"]
        require(set(deps[name]) <= set(src), f"Missing dependency for {name}")
        if name in AUDITS:
            continue
        if name + ".lean" not in IMPORTED:
            ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
            statements.update(ns+"."+s for s in re.findall(r"^theorem (\S+)", text, re.M))
    for name in ("Audit115", "Audit116"):
        queries.update(re.findall(r"^#print axioms (\S+)", src[name], re.M))
    require(len(statements) == 74 and statements <= queries, "A theorem lacks an axiom check")
    require(len(queries) == 85, "Expected 85 distinct names in the supplied audits")
    print("All 74 new public theorems covered by the two supplied audits.", flush=True)

    def compile_one(name):
        out = run(["lean", "-j1", "-o", str(lib / (name+".olean")), name+".lean"], work, env)
        if name in AUDITS:
            target, count = AUDITS[name]
            require(out == (EVIDENCE / (target+".txt")).read_bytes(), "Audit mismatch: " + name)
            lines = [line for line in out.decode().splitlines() if "axioms" in line]
            require(len(lines) == count == src[name].count("#print axioms "), name)
            for line in lines:
                require(line.endswith(("does not depend on any axioms", "depends on axioms: [propext]",
                                       "depends on axioms: [propext, Classical.choice, Quot.sound]")), line)
        elif name == "PineTrace":
            require(out == (EVIDENCE / "PineTrace.txt").read_bytes() and
                    out.count(b"warning: This simp argument is unused:") == 9,
                    "Unexpected diagnostics from PineTrace")
            print("PineTrace: nine unused simp arguments, matching the recorded diagnostics.", flush=True)
        else:
            require(not out, f"Unexpected output from {name}: {out.decode()}")

    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(compile_one, name)] = name
            for task in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                task.result()
                graph.done(pending.pop(task))
    print("Fresh build: 101 modules. Axiom queries: 42 + 43 + 6. Signatures and outputs match.", flush=True)
    checks(work, env)
    if replay:
        result = run(["leanchecker", "--verbose", *sorted(src)], lib, env)
        replayed = sorted(result.decode().splitlines())
        require(replayed == ["replaying " + m for m in sorted(src)] ==
                (EVIDENCE / "replay.txt").read_text().splitlines(), "Unexpected replay list")
        print("leanchecker: all 101 named modules replayed.")


def checks(work, env):
    for script, log in [("controls115", "examples115"), ("controls116", "examples116")]:
        result = run([sys.executable, "-I", "-B", script+".py"], work, env)
        require(result == (EVIDENCE / (log+".txt")).read_bytes(), "Output mismatch: " + script)
        print(script + " matched.", flush=True)
    compiler = env.get("CXX", "c++")
    generator = work / "generator"
    verifier = work / "direct"
    run([compiler, "-std=c++17", "-O2", "-D_GLIBCXX_ASSERTIONS",
         "-fsanitize=undefined", "-fno-sanitize-recover=all",
         "Formula115.cpp", "-o", str(generator)], work, env)
    run([compiler, "-std=c++17", "-O3", str(CHECKS / "direct.cpp"),
         "-o", str(verifier)], work, env)
    hashes = re.findall(r"formula SHA256 ([0-9a-f]{64})",
                        (EVIDENCE / "examples115.txt").read_text())
    direct = bytearray()
    square = work / "square.txt"
    for i, (r, t) in enumerate(((12, 10), (16, 9), (30, 9))):
        n = 2*(3*r-1)*t
        prices = run([str(generator), str(r), str(t)], work, env).splitlines(keepends=True)
        require(len(prices) == 3*n, "Expected three price grids")
        final = b"".join(prices[-n:])
        require(digest(final) == hashes[i], "Grid mismatch for rank " + str(r))
        square.write_bytes(final)
        result = subprocess.run([str(verifier), str(r)], input=final, cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0, result.stdout.decode())
        direct.extend(result.stdout)
    require(direct == (EVIDENCE / "direct.txt").read_bytes(), "Full record check mismatch")
    print("All three price hashes and full direct enumerations matched.", flush=True)
    flow = run([sys.executable, "-I", "-B", str(CHECKS / "verify_flow.py"), str(square)], work, env)
    require(flow == (EVIDENCE / "flow.txt").read_bytes(), "Flow check mismatch")
    print("Independent maximum flows and the rank 30 closed example matched.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls-only", action="store_true", help="skip Lean and run all numerical checks")
    mode.add_argument("--replay", action="store_true", help="also run leanchecker")
    mode.add_argument("--export", nargs=2, metavar=("NOTE", "FRESH_DIR"),
                        help="export 108 or 109 as a standalone source and check set, then exit")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Expected Python 3.10 or newer")
    require(args.jobs > 0, "Expected a positive worker count")
    for name, checksum in records(ROOT / "SHA256SUMS"):
        require(digest((ROOT / name).read_bytes()) == checksum, "Manifest mismatch: " + name)
    if args.export:
        note, folder = args.export
        require(note in ("108", "109"), "Choose note 108 or 109")
        num = int(note) + 7
        files = inputs([num])
        target = Path(folder)
        target.mkdir()
        write_files(target, files)
        (target / "SHA256SUMS").write_bytes((CHECKS / f"inputs{num}.sha256").read_bytes())
        print(f"Exported {note}. In {target}, run sh reproduce{num}.sh")
        return
    with tempfile.TemporaryDirectory(prefix="notes108-109-") as fresh:
        build(Path(fresh), args.jobs, args.replay, args.controls_only)


if __name__ == "__main__":
    main()
