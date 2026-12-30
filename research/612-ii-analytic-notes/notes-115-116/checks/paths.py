"""Read CI's Lean packets, not the Python witness tables. Integers throughout."""
from ast import literal_eval
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
SLATE = ROOT.parent / "notes-21-103/src/S"


def data(txt):
    return literal_eval(txt.replace("⟨", "(").replace("⟩", ")"))


def cycle(r):
    file = SLATE / ("SlateTie.lean" if r == 12 else f"SlateAt{r}.lean")
    arcs = data(re.search(r"def packet\d+ : List Arc := (\[.*?\])\s*\n\n",
                          file.read_text(), re.S)[1])
    a = []
    d = 30*r-10
    for idx, (left, right, groups) in enumerate(arcs):
        # Invert the defining sum of each three adjacent widths.
        piece = [5, 5+left]
        for row in groups:
            for u in row:
                piece.append(d+u-sum(piece[-2:]))
        assert piece[-2:] == [5+right, 5]
        nxt = arcs[(idx+1) % len(arcs)][0]
        m, rem = divmod(d-14-right-nxt, 14)
        assert not rem and m >= 0
        for _ in range(m):
            for u in (1, 15, 15):
                piece.append(d+u-sum(piece[-2:]))
        assert piece[-1] == 5 and sum(piece[-2:])+5+nxt == d+1
        a.extend(piece[1:])
    return a


def point(x, u):
    return x, u, 1+(x-1)//u


def toll(r, X, A):
    return max(0, A[0]-(2*r-X[2])*A[1])


def contact(r, t, A, X, B):
    x, p, k = X
    d = t*(3*r-1)
    return (1 <= x <= 2*d and p > 0 and 1 <= k <= 2*r and (k-1)*p < x <= k*p
            and A[0]+x+B[0] == d+p and toll(r, X, A)+toll(r, X, B) <= k*p-x)


def safe(r, t, A, X):
    p = A[0]+2*X[0]-t*(3*r-1)
    if p <= 0:
        return False
    V = point(A[0], p)
    return contact(r, t, X, V, X) and toll(r, X, V) <= toll(r, X, A)


def check(r, n):
    a = cycle(r)
    assert len(a) == n
    d = 30*r-10
    pts = [point(x, x+a[i-1]+a[(i+1) % n]-d) for i, x in enumerate(a)]
    def at(i):
        return pts[i % n]
    def node(i, s):
        return at(i), at(i+s)
    def mirror(i, s):
        return safe(r, 10, *node(i, s))
    def mass(i, s):
        return at(i)[0]+2*at(i+s)[0]-d-10
    def cost(i, s):
        # Width cost of the reflected interval, checked against both excesses.
        A, X, Y, B = (at(i+j*s) for j in range(4))
        v = A[0]+2*(X[0]+Y[0])+B[0]-60*r
        assert v == X[1]+Y[1]-20
        return v

    assert all(contact(r, 10, at(i-1), at(i), at(i+1)) for i in range(n))
    assert all(mirror(i, 1) or mirror(i, -1) for i in range(n))
    assert 10*r*n-sum(a) == int(r != 12)
    assert sum(cost(i, 1) for i in range(n)) == 6*(sum(a)-10*r*n)
    bills = []
    for i in range(n):
        v = cost(i, 1)
        if mirror(i, 1) and mirror(i+3, -1):
            assert v == mass(i, 1)+mass(i+3, -1) >= 0
        if mirror(i, 1) or mirror(i+3, -1) or v >= 0:
            continue
        gain = mass(i, -1)+mass(i+3, 1)+v
        assert gain == 2*(at(i)[1]+at(i+3)[1]-20) >= 2
        bills.append((i, -v, gain))
    assert len(bills) == [1, 0, 0, 2, 1, 2, 1][r-10]
    print(f"CI r={r} n={n} deficit={10*r*n-sum(a)} bills(index,loss,gain)={bills}")

    if r not in (11, 12, 16):
        return
    source = (ROOT / "src/AshPaths.lean").read_text()
    def trace(label, start, s, steps):
        marks = "IJK" if r == 12 else "IK"
        triples = []
        key = label+str(r)
        pos = [0]
        for suffix in marks[:-1]:
            segment = data(re.search(r"def steps"+key+suffix+r" : Code:=(\[.*?\])\n", source, re.S)[1])
            triples.extend(segment)
            pos.append(len(triples))
        assert steps == len(triples)
        for h, suffix in zip(pos, marks):
            v = data(re.search(r"def "+key+suffix+r" : Node:=(.*)\n", source)[1])
            assert v == node(start+3*h*s, s)

        prefix = [0]
        drift = 0
        i = start
        for row in triples:
            assert tuple(at(i+s*j) for j in (2, 3, 4)) == row
            assert mirror(i, s) and not mirror(i+3*s, -s) and mirror(i+3*s, s)
            v = cost(i, s)
            q = at(i+3*s)[1]
            assert v+mass(i+3*s, s) == mass(i, s)+2*(q-10)
            drift += q-10
            prefix.append(prefix[-1]+v)
            i += 3*s
        assert mirror(i, s)
        if r == 12:
            # Every route inequality must have zero slack once the origins
            # are nonnegative and the common reserve is exhausted.
            prices = [-v for v in prefix]
            assert min(prices) == 0 and max(prices) == prices[pos[1]]
            expected = [0, 85, 1] if s == 1 else [0, 96, 9]
            assert [prices[k] for k in pos] == expected
            assert all(prices[j]-prices[j+1] == cost(start+3*s*j, s) for j in range(steps))
            print(key, "indices", pos, "forced prices if feasible", expected)
        return i % n, prefix[-1], drift

    left, right, m, k, u, v, dz = {11: (62, 7, 27, 27, -10, -3, -9),
                                   12: (74, 13, 30, 30, -1, -9, -9),
                                   16: (16, 54, 38, 0, -8, 0, -5)}[r]
    i, x, p = trace("L", left, 1, m)
    j, y, q = trace("R", right, -1, k)
    assert (x, y, p+q) == (u, v, dz)
    assert (i+3) % n == j and cost(i, 1) == 10
    z = x+y+10
    assert z == mass(left, 1)+mass(right, -1)+2*dz
    if r == 16:
        A, Y = node(left, 1)
        X = point(49, 5)
        assert contact(r, 10, A, X, X) and contact(r, 10, X, A, Y)
        assert not safe(r, 10, A, X) and 20-2*X[1] == 10 and 2*z-10 == -6
    print("routes", m, k, "costs", x, y, "reserve 10, fund", z, "drift", dz)


for rank, length in enumerate((101, 110, 122, 192, 143, 149, 79), 10):
    check(rank, length)

for r, t, row in [(16, 9, [(128, 8), (175, 12), (132, 8), (124, 16), (183, 8)]),
                  (12, 10, [(108, 9), (143, 13), (112, 9), (104, 17), (151, 9)])]:
    X, A, Y, Z, B = [point(*w) for w in row]
    items = [(A, X, X), (X, A, Y), (A, Y, Z), (Y, Z, B), (Z, B, Z)]
    assert all(contact(r, t, *triple) for triple in items)
    assert not safe(r, t, A, X) and safe(r, t, A, Y) and safe(r, t, B, Z)
    demand = 2*t-2*X[1]
    mass = A[0]+2*Y[0]-3*r*t
    assert demand == 2 and mass == 7 > Y[1]+Z[1]-2*t == 6
    print(f"({r},{t}) symmetric bill {demand}, old request {mass}, new share {demand//2}")
