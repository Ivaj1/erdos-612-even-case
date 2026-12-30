"""Rebuild only the dependency graph of notes CXII through CXIV in a fresh directory."""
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
SPACES = json.loads((CHECKS / "spaces.json").read_text())
AUDITS = {"Audit119": ("audit119", 57), "Audit120": ("audit120", 45),
          "Audit121": ("audit121", 31), "AuditWindows": ("bridge", 6)}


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
    if name in SPACES:
        # Preserve the exact input digests, including seven terminal spaces.
        lines = data.splitlines(keepends=True)
        for i in SPACES[name]:
            require(lines[i-1].endswith(b"\n"), name)
            lines[i-1] = lines[i-1][:-1] + b" \n"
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
    files = inputs([119, 120, 121])
    files["AuditWindows.lean"] = (CHECKS / "AuditWindows.lean").read_bytes()
    write_files(work, files)
    if controls_only:
        checks(work, env)
        return
    tools = run(["lean", "--version"], work, env).decode().strip()
    require("version 4.37.1," in tools, "Expected Lean 4.37.1, got " + tools)
    print(tools, flush=True)
    src = {p.stem: p.read_text() for p in work.glob("*.lean")}
    require(len(src) == 57 and len(IMPORTED) == 11, "Unexpected number of inputs")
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
    for name in ("Audit119", "Audit120", "Audit121"):
        queries.update(re.findall(r"^#print axioms (\S+)", src[name], re.M))
    require(len(statements) == 128 and statements <= queries, "A theorem lacks an axiom check")
    require(len(queries) == 130, "Expected 130 distinct names in the supplied audits")
    print("All 128 new public theorems covered by the three supplied audits.", flush=True)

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
    print("Fresh build: 57 modules. Axiom queries: 57 + 45 + 31 + 6. Signatures and outputs match.", flush=True)
    if replay:
        result = run(["leanchecker", "--verbose", *sorted(src)], lib, env)
        replayed = sorted(result.decode().splitlines())
        require(replayed == ["replaying " + m for m in sorted(src)] ==
                (EVIDENCE / "replay.txt").read_text().splitlines(), "Unexpected replay list")
        print("leanchecker: all 57 named modules replayed.", flush=True)
    checks(work, env)


def checks(work, env):
    for script, log in [(f"controls{i}", f"examples{i}") for i in (119, 120, 121)]:
        result = run([sys.executable, "-I", "-B", script+".py"], work, env)
        require(result == (EVIDENCE / (log+".txt")).read_bytes(), "Output mismatch: " + script)
        print(script + " matched.", flush=True)
    out = run([sys.executable, "-E", "-s", "-B", "margins120.py"], work, env)
    require(out == (EVIDENCE / "margins120.txt").read_bytes(), "Margin mismatch")
    print("margins120 matched.", flush=True)
    for name in ["families", "rows", "transport"]:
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
                        help="export 112, 113 or 114 as a standalone source and check set, then exit")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Expected Python 3.10 or newer")
    require(args.jobs > 0, "Expected a positive worker count")
    for name, checksum in records(CHECKS / "comparison.sha256"):
        require(digest((OLD / name).read_bytes()) == checksum, "Earlier text mismatch: " + name)
    for name, checksum in records(ROOT / "SHA256SUMS"):
        require(digest((ROOT / name).read_bytes()) == checksum, "Manifest mismatch: " + name)
    if args.export:
        note, folder = args.export
        require(note in ("112", "113", "114"), "Choose note 112, 113 or 114")
        num = int(note) + 7
        files = inputs([num])
        target = Path(folder)
        target.mkdir()
        write_files(target, files)
        (target / "SHA256SUMS").write_bytes((CHECKS / f"inputs{num}.sha256").read_bytes())
        print(f"Exported {note}. In {target}, run sh reproduce{num}.sh")
        if num == 120:
            print("Also run python3 -B margins120.py in that directory.")
        return
    with tempfile.TemporaryDirectory(prefix="notes112-114-") as fresh:
        build(Path(fresh), args.jobs, args.replay, args.controls_only)


if __name__ == "__main__":
    main()
