"""Mutation and tangency tests for verify.py. Work on in-memory copies."""
import contextlib
import io
import json
from pathlib import Path
from verify import meet, verify


def rejected(raw, t, label):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            verify(raw,t)
    except AssertionError:
        print("Rejected",label,"at t =",t)
        return
    raise AssertionError("Undetected mutation: "+label)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    assert meet([(0,-1,-1),(0,1,0),(0,0,1)])  # vertex alone
    assert meet([(0,0,-1),(1,-1,0),(-1,1,0)])  # edge midpoint
    assert not meet([(-1,0,0),(0,-1,0),(0,0,-1)])
    for t in (8,9):
        name=Path(__file__).with_name(f"surface{t}.json")
        raw=json.loads(name.read_text())
        raw['faces'][0].reverse()
        rejected(raw,t,"reversed face")
        raw['faces'][0].reverse()
        raw['cutoff']=2
        rejected(raw,t,"missing tails")
        raw=json.loads(name.read_text())
        for v in raw['vertices']:
            v[2]=0
        rejected(raw,t,"flat surface")
