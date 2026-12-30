"""Optional local specialization of four texts from note C, isolated from the five packages.
By default build all imports from source. --lib accepts a trusted note-C build instead.
"""
import argparse
import graphlib
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess as sp
import tempfile

if not __debug__:
    raise SystemExit("Enable assertions")
root = Path(__file__).resolve().parents[1]
prior = runpy.run_path(str(root.parent / "notes-21-103/verify.py"))
book = prior["inventory"]()
files = {Path(k).name: book["files"][k] for k in book["notes"]["100"]["files"]}
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--lib",type=Path)
args.add_argument("--source",type=Path,help="also export Local360.lean to a new path")
options = args.parse_args()


def code(module):
    return prior["read"](files[module+".lean"]).decode()


def specialize():
    changed = ["import CragBack"]
    names = []
    for m in ("CragBase","CragSecond","CragInitial","CragFront"):
        header,body = code(m).split("\n",1)
        assert re.fullmatch(r"import Crag\w+",header)
        body = body.replace("2000≤r","360≤r")
        assert "2000≤r" not in body
        for keyword in ("namespace","end"):
            body = body.replace(keyword+" E612.Crag",keyword+" E612.Crag.Audit360")
        names += re.findall(r"^theorem (\w+)",body,re.M)
        changed.append(body.rstrip())
    assert len(set(names))==len(names)==12
    for x in names:
        changed += ["#check @E612.Crag.Audit360."+x,"#print axioms E612.Crag.Audit360."+x]
    return "\n".join(changed)+"\n"


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    source = specialize()
    (work / "Local360.lean").write_text(source)
    if options.source:
        with options.source.open("x") as out:
            out.write(source)
    print("Local360.lean",hashlib.sha256(source.encode()).hexdigest(),flush=True)
    graph = {}
    pending = ["CragBack"]
    while pending:
        key = pending.pop()
        if key in graph:
            continue
        text = code(key)
        assert not prior["PROHIBITED"].search(text)
        graph[key] = [x for x in prior["IMPORT"].findall(text) if x!="Std"]
        pending.extend(graph[key])
    print(len(graph),"prerequisites from note C", flush=True)
    paths = [str(work)]
    if options.lib:
        paths.append(str(options.lib.resolve(strict=True)))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    def run(*cmd):
        return sp.check_output(cmd,cwd=work,env=env)
    def build(name):
        return run("lean","-j1","-s131072","-o",name+".olean",name+".lean")
    assert b"version 4.37.1," in run("lean","--version")
    for key in graphlib.TopologicalSorter(graph).static_order():
        if options.lib:
            assert (options.lib / (key+".olean")).is_file(), key
        else:
            (work / (key+".lean")).write_text(code(key))
            build(key)
    out = build("Local360")
    assert out==(root / "evidence/local360.txt").read_bytes()
    prior["audit"](out.decode(),12,"Local360")
    check = sp.check_output(["leanchecker","--verbose","Local360"],cwd=work,env=env,stderr=sp.STDOUT)
    assert check==(root / "evidence/local-replay.txt").read_bytes()==b"replaying Local360\n"
    print("All twelve signatures, axiom checks and local replay agree.")
