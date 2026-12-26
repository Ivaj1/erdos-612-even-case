"""Independent integer checks of both rays and both chord witnesses.
Standard library only. The Lean proofs perform their own checks.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import csv
import hashlib
import json
import re
import sys

if not __debug__:
    raise SystemExit("Run without -O.")
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/odd/port"))
from witness import test


def signs(x, y):
    return tuple(a - b for a, b in combinations((x, y, -x - y, 0), 2))


def key(x, y, p, q):
    return p, q, *((a > 0) - (a < 0) for a in signs(x, y))


def both(r, t, x, y, z, p, q, w):
    assert test(r, t, x, y, z, p, q, w)
    assert test(r, t, z, y, x, w, q, p)


def rays(t, r, name, size):
    text = (ROOT / f"Odd/Chamber{name}.lean").read_text()
    body = text.split(f"def rays{t} : List Ray := [")[1].split("]")[0]
    data = [tuple(map(int, s.split(","))) for s in re.findall(r"⟨([0-9, ]+)⟩", body)]
    assert len(data) == size and len({row[2:] for row in data}) == size
    ledger, tags = Counter(), set()
    volume = [0, 0, 0]
    d = t * (3 * r - 1)
    for W, V, x, y, z, p, q, w, i, j, k in data:
        assert min(x, y, z, p, q, w) > 0 and max(p, q, w) <= d
        assert W + V > 0 and min(W, V, i, j, k) >= 0
        assert q < min(z+p, x+w) and x+y+z == d+q and i+j+k == 3*t
        for X, Y, u, v, a, b, s in (
            (x,y,p,q,i,j,1), (y,z,q,w,j,k,-1), (z,y,w,q,k,j,1), (y,x,q,p,j,i,-1)
        ):
            assert X*v + Y*u <= (2*r-1)*u*v and a*v + b*u <= 2*u*v
            cx, cy = X-r*t, Y-r*t
            for offset, step in zip(signs(cx, cy), signs(a-t, b-t)):
                assert offset*step >= 0 and (offset or step == 0)
            tag = key(cx, cy, u, v)
            tags.add(tag)
            # The coefficients of the zeroth moment and of the two first
            # moments in the polynomial ring Z[n], without interpolation.
            for ell, val in enumerate((W,V,W*X,W*a+V*X,V*a,W*Y,W*b+V*Y,V*b)):
                ledger[tag, ell] += s*val
        volume[0] += W*(y-r*t)
        volume[1] += W*(j-t)+V*(y-r*t)
        volume[2] += V*(j-t)
        for n in (0, 1, 2, 999):
            both(r+n, t, x+n*i-(r+n)*t, y+n*j-(r+n)*t, z+n*k-(r+n)*t, p, q, w)
    assert not any(ledger.values()) and volume[0] < 0 and volume[1:] == [0, 0]
    assert gcd(*(v for row in data for v in row[:2])) == 1
    print(f"t={t}, r={r}+n, {len(data)} rays, {len(tags)} ordered keys, "
          f"{len(ledger)} zero coefficients, nonzero W,V",
          *(sum(row[i] > 0 for row in data) for i in (0,1)))
    print("Centred cost in increasing powers of n", *volume)


def chord(t, ranks, count, target):
    text = (ROOT / "Odd/ChamberChord.lean").read_text()
    H = ranks[0]
    def read(name):
        return literal_eval(text.split(f"def {name} : Cut := ")[1].splitlines()[0])
    cuts = [read(f"cut{t}_{i}") for i in range(5)]
    probes = [read(f"left{t}"), read(f"right{t}")]
    assert all(c[0] == c[1] for c in (cuts[0],cuts[-1]))
    def centred(c):
        (x,p),(y,q) = c
        return x-H*t, y-H*t, p, q
    assert len({key(*centred(c)) for c in probes+cuts[1:4]}) == 1
    steps = cost = 0
    for i, r in enumerate(ranks):
        part = text.split(f"def part{t}_{i} : List Letter := ")[1].split("]")[0]
        path = list(cuts[i])+literal_eval(part+"]")
        assert tuple(path[-2:]) == cuts[i+1]
        for (x,p),(y,q),(z,w) in zip(path, path[1:], path[2:]):
            both(r, t, x-H*t, y-H*t, z-H*t, p, q, w)
            steps += 1
            cost += y-H*t
        for c in probes:
            x, y, p, q = centred(c)
            assert p == q and 2*x+y == p-t
            both(r, t, x, x, y, p,p,q)
            both(r, t, x, y, x, p,q,p)
    assert (steps,cost) == (count,-4)
    d, h = [], []
    for c in probes+cuts[1:4]:
        x, y, p, q = centred(c)
        assert p == q == probes[0][0][1] and -x-y < x < 0 < y
        d.append(y-x)
        h.append(2*x+y-(p-t))
    k = [v-d[0] for v in d[2:]]
    assert d[1]-d[0] == 1050 and 0 < k[0] < k[1] < k[2] < 1050
    assert -2*cost*1050-(p-t)*(1050+k[2]-k[0]) == target > 0
    print(f"t={t}, ranks={ranks}, steps={steps}, cost={cost}, offsets={k}, "
          f"heights={h[2:]}, scaled lower bound={target}")


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inventory():
    out = ROOT.parent / "out"
    previous = out / "odd-v26"
    table = previous / "intervals.csv"
    with table.open() as f:
        entries = list(csv.DictReader(f))
    counts = Counter()
    pending = []
    for row in entries:
        t, a, b, start, n = map(int, (row[k] for k in ("t","r_min","r_max","first_index","length")))
        assert start == sum(counts.values()) and n == b-a+1
        counts[row["evidence"]] += n
        if row["evidence"] != "kernel":
            assert row["evidence"] == "external" and row["value"] == "true"
            pending.append([t,a,b,row["source"]])
    assert pending == [[8,46,85,"C11"],[9,42,192,"C11"],[9,208,455,"Block"]]
    assert counts == {"kernel":6906436,"external":439}
    expected = dict(base="05b7d82c3f8d6e073fd00696ed8dcd19e20593ec",
                    previous="out/odd-v26/intervals.csv", intervals_sha256=digest(table),
                    catalog_sha256=digest(previous / "catalog.json"),
                    inputs_sha256=digest(ROOT / "tools/odd/wide/binary-inputs.csv"),
                    counts=dict(counts,unknown=0), residual=pending, promoted=0,
                    graph_theorem="E612.Odd.Wide.original",
                    method_obstruction="E612.Odd.Chamber.all_remaining")
    assert json.loads((out/"odd-v27/inventory.json").read_text()) == expected
    print("v10 positions", sum(counts.values()), expected["counts"], "promoted", 0)


if __name__ == "__main__":
    rays(9,42,"Nine",332)
    rays(8,46,"Eight",526)
    chord(9,[56,52,48,42],125,1190)
    chord(8,[61,56,52,46],140,2764)
    inventory()
