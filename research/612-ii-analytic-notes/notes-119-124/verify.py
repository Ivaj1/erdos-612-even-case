"""Rebuild only the dependency graph of notes CXIX through CXXIV in a fresh directory."""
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
AUDITS = {f"Audit{i}": (f"audit{i}", count)
          for i, count in enumerate([61, 52, 63, 65, 98, 57], start=126)}
AUDITS["AuditIntervals"] = ("bridge", 15)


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
    data = (ROOT / kind[Path(name).suffix] / name).read_bytes()
    if name == "LindenExact.lean":
        # The input has four spaces on one otherwise empty line.
        lines = data.splitlines(keepends=True)
        require(lines[60] == b"\n", "Unexpected line 61")
        lines[60] = b"    \n"
        data = b"".join(lines)
    return data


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
    files = inputs(range(126, 132))
    files["AuditIntervals.lean"] = (CHECKS / "AuditIntervals.lean").read_bytes()
    write_files(work, files)
    if controls_only:
        checks(work, env)
        return
    tools = run(["lean", "--version"], work, env).decode().strip()
    require("version 4.37.1," in tools, "Expected Lean 4.37.1, got " + tools)
    print(tools, flush=True)
    src = {p.stem: p.read_text() for p in work.glob("*.lean")}
    require(len(src) == 208 and len(IMPORTED) == 108, "Unexpected number of inputs")
    deps = {}
    statements = set()
    queries = set()
    for name, text in src.items():
        bad = re.search(r"\b(sorry|admit|axiom|unsafe|sorryAx|native_decide|implemented_by|extern|run_cmd|run_tac|initialize)\b", text)
        require(not bad, f"Inspect {name} for forbidden tokens")
        deps[name] = [m for m in re.findall(r"^import (\w+)$", text, re.M) if m != "Std"]
        require(set(deps[name]) <= set(src), f"Missing dependency for {name}")
        if name in AUDITS:
            continue
        if name + ".lean" not in IMPORTED:
            ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
            statements.update(ns+"."+s for s in re.findall(r"^theorem (\S+)", text, re.M))
    for name in [f"Audit{i}" for i in range(126, 132)]:
        queries.update(re.findall(r"^#print axioms (\S+)", src[name], re.M))
    require(len(statements) == 371 and statements <= queries, "A theorem lacks an axiom check")
    require(len(queries) == 385, "Expected 385 distinct names in the supplied audits")
    audit = src["AuditIntervals"]
    extra = {"E612.IntervalAudit."+x for x in re.findall(r"^theorem (\S+)", audit, re.M)}
    require(len(extra) == 15 and extra == set(re.findall(r"^#print axioms (\S+)", audit, re.M)),
            "Check all theorems in AuditIntervals")
    print("All 371 new public theorems covered by the six supplied audits.", flush=True)

    def compile_one(name):
        out = run(["lean", "-j1", "-o", str(lib / (name+".olean")), name+".lean"], work, env)
        if name in AUDITS:
            target, count = AUDITS[name]
            require(out == (EVIDENCE / (target+".txt")).read_bytes(), "Audit mismatch: " + name)
            require(sum(line.startswith(("@E612.", "E612.")) for line in out.decode().splitlines())
                    == src[name].count("#check "), "Signature count: " + name)
            lines = [line for line in out.decode().splitlines() if "axioms" in line]
            require(len(lines) == count == src[name].count("#print axioms "), name)
            for line in lines:
                require(line.endswith(("does not depend on any axioms", "depends on axioms: [propext]",
                                       "depends on axioms: [propext, Classical.choice]",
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
    print("Fresh build: 208 modules. Axiom queries: 61 + 52 + 63 + 65 + 98 + 57 + 15. Signatures and outputs match.", flush=True)
    if replay:
        result = run(["leanchecker", "--verbose", *sorted(src)], lib, env)
        replayed = sorted(result.decode().splitlines())
        require(replayed == ["replaying " + m for m in sorted(src)] ==
                (EVIDENCE / "replay.txt").read_text().splitlines(), "Unexpected replay list")
        print("leanchecker: all 208 named modules replayed.", flush=True)
    checks(work, env)


def checks(work, env):
    for script, log in [(f"controls{i}", f"examples{i}") for i in range(126, 132)]:
        result = run([sys.executable, "-I", "-B", script+".py"], work, env)
        require(result == (EVIDENCE / (log+".txt")).read_bytes(), "Output mismatch: " + script)
        print(script + " matched.", flush=True)
    for name in ["bands", "turns", "rates", "balance"]:
        result = run([sys.executable, "-I", "-B", str(CHECKS / (name+".py"))], work, env)
        require(result == (EVIDENCE / (name+".txt")).read_bytes(), "Check mismatch: " + name)
        print(name + " matched.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--controls-only", action="store_true", help="skip Lean and run all numerical checks")
    mode.add_argument("--replay", action="store_true", help="also run leanchecker")
    mode.add_argument("--export", nargs=2, metavar=("NOTE", "FRESH_DIR"),
                        help="export 119 through 124 as a standalone source and check set, then exit")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Expected Python 3.10 or newer")
    require(args.jobs > 0, "Expected a positive worker count")
    for name, checksum in records(CHECKS / "comparison.sha256"):
        require(digest((OLD / name).read_bytes()) == checksum, "Earlier text mismatch: " + name)
    for name, checksum in records(ROOT / "SHA256SUMS"):
        require(digest((ROOT / name).read_bytes()) == checksum, "Manifest mismatch: " + name)
    if args.export:
        note, folder = args.export
        require(note in {str(i) for i in range(119, 125)}, "Choose note 119 through 124")
        num = int(note) + 7
        files = inputs([num])
        target = Path(folder)
        target.mkdir()
        write_files(target, files)
        (target / "SHA256SUMS").write_bytes((CHECKS / f"inputs{num}.sha256").read_bytes())
        print(f"Exported {note}. In {target}, run sh reproduce{num}.sh")
        return
    with tempfile.TemporaryDirectory(prefix="notes119-124-") as fresh:
        build(Path(fresh), args.jobs, args.replay, args.controls_only)


if __name__ == "__main__":
    main()
