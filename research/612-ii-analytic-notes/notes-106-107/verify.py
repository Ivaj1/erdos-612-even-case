"""Rebuild only the dependency graph of notes CVI and CVII in a fresh directory."""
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
AUDITS = {"Audit113": ("audit113", 93), "Audit114": ("audit114", 86),
          "AuditPeriods": ("periods", 5)}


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
    kind = {".lean": "src", ".txt": "evidence", ".py": "checks", ".sh": "checks"}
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


def build(work, jobs, replay):
    lib = work / "lib"
    lib.mkdir()
    env = dict(os.environ, LEAN_PATH=str(lib), LEAN_NUM_THREADS="1",
               PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    tools = run(["lean", "--version"], work, env).decode().strip()
    require("version 4.37.1," in tools, "Expected Lean 4.37.1, got " + tools)
    print(tools, flush=True)
    files = inputs([113, 114])
    files["AuditPeriods.lean"] = (CHECKS / "AuditPeriods.lean").read_bytes()
    write_files(work, files)
    src = {p.stem: p.read_text() for p in work.glob("*.lean")}
    require(len(src) == 100 and len(IMPORTED) == 59, "Unexpected number of inputs")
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
    for name in ("Audit113", "Audit114"):
        queries.update(re.findall(r"^#print axioms (\S+)", src[name], re.M))
    require(len(statements) == 171 and statements <= queries, "A theorem lacks an axiom check")
    require(len(queries) == 176, "Expected 176 distinct names in the supplied audits")
    print("All 171 new source theorems covered by the two supplied audits.", flush=True)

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
    print("Fresh build: 100 modules. Axiom queries: 93 + 86 + 5. Signatures and outputs match.", flush=True)
    for script, log in [("controls113", "examples113"), ("controls114", "examples114")]:
        result = run([sys.executable, "-I", "-B", script+".py"], work, env)
        require(result == (EVIDENCE / (log+".txt")).read_bytes(), "Output mismatch: " + script)
        print(script + " matched.", flush=True)
    for log in ("ten", "debt"):
        script = CHECKS / ("verify_" + log + ".py")
        result = run([sys.executable, "-I", "-B", str(script)], work, env)
        require(result == (EVIDENCE / (log+".txt")).read_bytes(), "Output mismatch: " + log)
        print(script.name + " matched.", flush=True)
    if replay:
        result = run(["leanchecker", "--verbose", *sorted(src)], lib, env)
        replayed = sorted(result.decode().splitlines())
        require(replayed == ["replaying " + m for m in sorted(src)] ==
                (EVIDENCE / "replay.txt").read_text().splitlines(), "Unexpected replay list")
        print("leanchecker: all 100 named modules replayed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--replay", action="store_true", help="also run leanchecker")
    parser.add_argument("--export", nargs=2, metavar=("NOTE", "FRESH_DIR"),
                        help="export 106 or 107 as a standalone source and check set, then exit")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Expected Python 3.10 or newer")
    require(args.jobs > 0, "Expected a positive worker count")
    for name, checksum in records(ROOT / "SHA256SUMS"):
        require(digest((ROOT / name).read_bytes()) == checksum, "Manifest mismatch: " + name)
    if args.export:
        note, folder = args.export
        require(note in ("106", "107"), "Choose note 106 or 107")
        num = int(note) + 7
        files = inputs([num])
        target = Path(folder)
        target.mkdir()
        write_files(target, files)
        (target / "SHA256SUMS").write_bytes((CHECKS / f"inputs{num}.sha256").read_bytes())
        print(f"Exported {note}. In {target}, run sh reproduce{num}.sh")
        return
    with tempfile.TemporaryDirectory(prefix="notes106-107-") as fresh:
        build(Path(fresh), args.jobs, args.replay)


if __name__ == "__main__":
    main()
