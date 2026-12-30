"""CXXI. Read the two printed arrays and bound the affine forms at every box vertex."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
import re

base = Path(__file__).resolve()
common = run_path(str(base.with_name("contacts.py")))
text = next((base.parents[1]/"notes").glob("121-*.md")).read_text()
tables = re.findall(r"~~~\n(.*?)~~~", text, re.S)
assert len(tables) == 2


def parse(table):
    rows = [list(map(int, row.split())) for row in table.splitlines()
            if re.fullmatch(r"\s*\d+(\s+-?\d+)+\s*", row)]
    assert [v[0] for v in rows] == list(range(1,9))+list(range(1,8))
    assert all(len(v) == 11 for v in rows[:8])
    assert all(len(v) == 3+v[0] and v[-1] == 1000 for v in rows[8:])
    return [v[1:4] for v in rows[:8]], [v[4:] for v in rows[:8]], [v[1:] for v in rows[8:]]


def scalar(x, y):
    return sum(a*b for a,b in zip(x,y))


def numbers(r, eps=None):
    coeff = 41-6*r if t == 12 else 7*r-62
    z, err = [], []
    for row in tri:
        predicted = Q(row[0]+row[1]*(r-R)+scalar(row[2:-1], err), 1000)
        if eps is None:
            v = (predicted+Q(1,2))//1
        else:
            v = predicted+eps[len(err)]
        z.append(v)
        err.append(v-predicted)
    assert all(abs(e) <= Q(1,2) for e in err)
    return [scalar(v,z)+coeff*c for v,c in zip(matrix,[1,-1,0,0,0,0,0,0])]


def bounds(r, eps):
    counts = numbers(r, eps)
    d = t*(3*r-1)
    D = Q0-6+scalar(counts, loss)
    x, b = D+s, s
    ans = []
    for n, (p,q,w) in zip(counts, rows):
        X, B = x-n*(q-w), b+n*(q-p)
        y, Y = d+p-x-b, d+w-X-B
        # Apply the pair test at the two extreme positions, before simplification.
        ans += [n, r*p-x, r*w-B, y-1, 2*r*p*q-q*x-p*y-(p-1)*(q-p),
                2*r*w*q-q*B-w*Y-(w-1)*(q-w)]
        x,b = X,B
    assert x-b == Q0-6
    ans += [d+1-3*s-2*D, D+4*s-1-3*s*s, 6*r-x,
            12*r*Q0-Q0*x-6*(d+6-x-b)-5*(Q0-6)]
    assert len(ans) == 52
    return ans


def full(r):
    d = t*(3*r-1)
    counts = numbers(r)
    assert min(counts) >= 0
    arm = [row for n,row in zip(counts,rows) for _ in range(n)]
    steps = arm+[[6,Q0,6]]+[v[::-1] for v in arm[::-1]]
    D = scalar(counts,loss)+Q0-6
    k, rem = divmod(d+1-3*s-2*D, W)
    assert rem == 0 and k == 4*s-13+2*scalar(counts,gain) and k >= 0
    # Invert consecutive triple equations, including the bridge and both seams.
    excess = [v for step in steps for v in step]+[1]+[3*s,3*s,1]*k
    v = common["path"](d,s,D+s,[excess])
    assert v[-2:] == v[:2] and len(excess) == 6*sum(counts)+4+3*k
    word = v[1:-1]
    for m in [1,2,7,101]:
        u,E,c = common["inspect"](r,m*t,[m*x for x in word])
        assert u == [m*e for e in excess] and E == -m
        if m == 1:
            slots = c
        assert slots == c
    critical = sum(x+y == 2*r+1 for x,y in zip(c,c[1:]+c[:1]))
    return counts,k,len(word),critical


for t,R,table in ((12,57,tables[0]),(14,58,tables[1])):
    s = t//2
    W, Q0 = 3*s-1, 4*s-3
    rows,matrix,tri = parse(table)
    assert all(1 <= w <= p and p+w <= q for p,q,w in rows)
    loss = [2*q-p-w for p,q,w in rows]
    gain = [3*t-sum(v) for v in rows]
    c = [l+W*g for l,g in zip(loss,gain)]
    assert all(scalar(c,col) == 0 for col in zip(*matrix))
    slopes, margins = set(), []
    for eps in product((Q(-1,2),Q(1,2)), repeat=7):
        a,b = bounds(R,eps),bounds(R+1,eps)
        slopes.add(tuple(1000*(y-x) for x,y in zip(a,b)))
        margins.extend(2000*(x+1) for x in a)
    assert len(slopes) == 1 and len(margins) == 52*128
    pair = (min(next(iter(slopes))), min(margins))
    assert pair == ((12,14) if t == 12 else (15,22))
    print("t, box vertices, forms, minimum slope and margin",t,128,52,*pair)
    result = full(R)
    assert result == (([2,1,2,2,2,1,1,2],73,301,68) if t == 12 else
                      ([1,4,0,3,1,1,2,0],81,319,80))
    print("Boundary r, counts, links, period and critical edges", R,*result)
    for r in list(range(R+1,R+22))+[99,199,319,499,1001]:
        full(r)
    print("27 ranks, multipliers 1 2 7 101, including zero repetition counts where present.")
