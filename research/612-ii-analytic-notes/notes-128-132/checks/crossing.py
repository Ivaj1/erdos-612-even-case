"""Check the corrected cut convention in isolation. Uses only Std."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

if not __debug__:
    raise SystemExit("Enable assertions")
base = Path(__file__).resolve().parents[1]
with TemporaryDirectory() as folder:
    shutil.copy(base / "checks/Crossing.lean", folder)
    def run(*cmd):
        return subprocess.check_output(cmd, cwd=folder, stderr=subprocess.STDOUT,
                                      env=dict(os.environ, LEAN_PATH=folder, LEAN_NUM_THREADS="1"))
    assert b"version 4.37.1," in run("lean","--version")
    out = run("lean","-s131072","-j1","-o","Crossing.olean","Crossing.lean")
    assert out==(base / "evidence/crossing.txt").read_bytes()
    assert out.count(b"depends on axioms: [propext, Classical.choice, Quot.sound]")==3
    replay = run("leanchecker","--verbose","Crossing")
    assert replay==(base / "evidence/crossing-replay.txt").read_bytes()==b"replaying Crossing\n"
    print("Crossing.close and the two supporting results match. Std only. Replay OK.")

# Illustrative abstract sign strings. These have no prescribed window realization.
fixed = joint = previous_overlap = 0
for n in range(2,10):
    for d in product((-1,0,1),repeat=n):
        if min(d)!=-1 or max(d)!=1:
            continue
        old_i,old_j = d.index(-1),n-1-d[::-1].index(1)
        previous_overlap += old_i>old_j+1
        i = next(i for i in range(n) if d[i]<=0)
        j = next(j for j in reversed(range(n)) if d[j]>=0)
        if i<=j:
            fixed += 1
            assert set(range(i)).isdisjoint(range(j,n-1))
        else:
            joint += 1
            assert i==j+1 and d[i]<0<d[j]
assert (1,0,-1).index(-1)==2 and previous_overlap
print(f"Sign patterns up to length 9, split {fixed}, shared edge {joint}, old overlaps {previous_overlap}")
