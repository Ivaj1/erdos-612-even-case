#!/usr/bin/env python3
"""Build one or more notes in a new directory. Python >=3.10, Linux, Lean 4.37.1."""
from __future__ import annotations

import argparse
import csv
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import lru_cache
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.37.1"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^import (\w+)\s*$", re.M)
PROHIBITED = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|sorryAx)\b")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def manifest(folder):
    paths = sorted(p for p in folder.rglob("*") if p.is_file() and p != folder / "SHA256SUMS")
    return "".join(f"{digest(p.read_bytes())}  {p.relative_to(folder)}\n" for p in paths)


def inventory():
    require((ROOT / "lean-toolchain").read_text(encoding="utf8").strip() == TOOLCHAIN, "toolchain pin")
    os.environ["ELAN_TOOLCHAIN"] = TOOLCHAIN
    rows = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    for row in rows:
        checksum, path = row.split("  ", 1)
        require(digest((ROOT / path).read_bytes()) == checksum, path)
    book = json.loads((ROOT / "inventory.json").read_bytes())
    for path, checksum in book["archives"].items():
        require(digest((ROOT / path).read_bytes()) == checksum, path)
    return book


@lru_cache(None)
def read(ref):
    path, _, name = ref.partition("!")
    if name:
        with ZipFile(ROOT / path) as archive:
            return archive.read(name)
    return (ROOT / path).read_bytes()


def materialize(book, number, dest):
    note = book["notes"][str(number)]
    dest.mkdir()
    for key in note["files"]:
        name = Path(key).name
        file = dest / name
        require(not file.exists(), f"conflicting input {file}")
        file.write_bytes(read(book["files"][key]))
    if "paper" in note:
        paper = ROOT / note["paper"]
        (dest / paper.name).write_bytes(paper.read_bytes())
    (dest / "SHA256SUMS").write_text(manifest(dest), encoding="utf8")


def audit(lines, expected, label):
    matches = re.findall(r"depends on axioms: \[([^\]]*)\]", lines)
    total = lines.count("does not depend on any axioms") + len(matches)
    require(total == expected, f"{label}: expected {expected} queries, found {total}")
    for names in matches:
        require(set(names.split(", ")) <= STANDARD, f"{label}: {names}")
    return total


@lru_cache(None)
def records():
    with (ROOT / "evidence/modules.tsv").open(encoding="utf8", newline="") as f:
        data = list(csv.DictReader(f, delimiter="\t"))
    rows = {row["module"]: row for row in data}
    require(len(rows) == len(data), "repeated module key")
    return rows


def plan(work, numbers, book):
    # A source file alone is insufficient as a key. Hash its ordered, recursive imports too.
    jobs, environments, logs = {}, {}, {}
    for number in numbers:
        folder = work / str(number)
        materialize(book, number, folder)
        env = {}
        sources = {p.stem: p for p in folder.glob("*.lean")}
        imports = {}
        for name, src in sources.items():
            text = src.read_text(encoding="utf8")
            require(not PROHIBITED.search(text), f"review source {src}")
            imports[name] = [x for x in IMPORT.findall(text) if x != "Std"]
            require(set(imports[name]) <= sources.keys(), f"missing import in {src}")
        local = folder / "lib"
        local.mkdir()
        count = 0
        for name in TopologicalSorter(imports).static_order():
            src = sources[name]
            deps = [env[x] for x in imports[name]]
            key = name + "-" + digest(src.read_bytes() + b"\0" + json.dumps(deps).encode())
            env[name] = key
            jobs.setdefault(key, (src, local, deps))
            (local / (name + ".olean")).symlink_to(work / key / (name + ".olean"))
            expected = (folder / (name.lower() + ".txt") if re.fullmatch("Audit[0-9]+", name)
                        else src.with_suffix(".log"))
            queries = src.read_bytes().count(b"#print axioms ")
            if expected.exists():
                audit(expected.read_text(encoding="utf8"), queries, expected)
                logs.setdefault(key, []).append(expected)
            else:
                require(queries == 0, f"unrecorded axiom output in {src}")
            count += queries
        require(count == book["notes"][str(number)]["queries"], f"wrong query count in {number}")
        environments[number] = env
    for key, (src, _, deps) in jobs.items():
        row = records()[key]
        require(row["sha256"] == digest(src.read_bytes()), src)
        require(row["direct_imports"] == ",".join(deps), key)
        require(int(row["axiom_queries"]) == src.read_bytes().count(b"#print axioms "), key)
    if set(numbers) == set(range(11, 104)):
        require(records().keys() == jobs.keys(), "incomplete full build plan")
    return jobs, environments, logs


def build(work, jobs, logs, workers):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.37.1," in version and "6be762c4573d467cf3159beda61a8e74cc269a36" in version,
            "use the release leanprover/lean4:v4.37.1")
    dag = TopologicalSorter({key: job[2] for key, job in jobs.items()})
    dag.prepare()

    def compile_one(key):
        src, local, _ = jobs[key]
        target = work / key
        target.mkdir()
        proc = subprocess.run(["lean", "-j1", "-o", str(target / (src.stem + ".olean")), src.name],
                              cwd=src.parent, env=dict(os.environ, LEAN_PATH=str(local), LC_ALL="C"),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode or b"declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"{src}\n{proc.stdout.decode()}")
        for expected in logs.get(key, []):
            require(proc.stdout == expected.read_bytes(), f"Lean output differs from {expected}")
        require(digest(proc.stdout) == records()[key]["output_sha256"], f"output differs for {src}")
        return src.name

    todo, active, completed = [], {}, 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while dag.is_active():
            todo.extend(dag.get_ready())
            while todo and len(active) < workers:
                key = todo.pop()
                active[pool.submit(compile_one, key)] = key
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                name = task.result()
                dag.done(active.pop(task))
                completed += 1
                if completed % 20 == 0 or completed == len(jobs) or name.startswith("Audit"):
                    print(f"Lean {completed}/{len(jobs)} {name}", flush=True)


def controls(work, numbers):
    count = 0
    for n in numbers:
        for script in sorted((work / str(n)).glob("controls*.py")):
            expected = script.with_name(script.stem.replace("controls", "examples") + ".txt")
            output = subprocess.check_output([sys.executable, "-B", script.name], cwd=script.parent,
                                             env=dict(os.environ, LC_ALL="C"))
            require(output == expected.read_bytes(), f"Python output differs from {expected}")
            count += 1
            print(f"Python {n} {script.name} OK", flush=True)
    return count


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("notes", help="a number or inclusive range, e.g. 103 or 11-103")
    ap.add_argument("--jobs", type=int, default=1)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--export", type=Path, metavar="NEW_DIR", help="extract one standalone package")
    mode.add_argument("--plan", action="store_true", help="verify inputs and resolve imports only")
    mode.add_argument("--python-only", action="store_true")
    mode.add_argument("--lean-only", action="store_true")
    args = ap.parse_args()
    require(__debug__ and not os.getenv("PYTHONOPTIMIZE"), "enable Python assertions")
    require(args.jobs > 0, "jobs must be positive")
    first, _, last = args.notes.partition("-")
    numbers = range(int(first), int(last or first) + 1)
    require(numbers and numbers[0] >= 11 and numbers[-1] <= 103, "choose notes 11 to 103")
    book = inventory()
    if args.export:
        require(len(numbers) == 1, "select a single note to export")
        materialize(book, numbers[0], args.export)
        print("Exported", numbers[0], args.export)
        return
    with TemporaryDirectory(prefix="e612-notes-") as temp:
        work = Path(temp).resolve()
        jobs, envs, logs = plan(work, numbers, book)
        queries = sum((job[0].read_bytes().count(b"#print axioms ")) for job in jobs.values())
        print(f"{len(envs)} notes, {len(jobs)} Lean tasks, {queries} axiom queries after sharing identical imports", flush=True)
        if args.plan:
            return
        if not args.python_only:
            build(work, jobs, logs, args.jobs)
            print("Lean output and axiom checks OK", flush=True)
        if not args.lean_only:
            print("Python output checks OK", controls(work, numbers))


if __name__ == "__main__":
    main()
