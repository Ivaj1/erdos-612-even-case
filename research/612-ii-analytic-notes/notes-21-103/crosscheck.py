"""Independent finite checks of CIII. Run with assertions enabled, no Lean installation required."""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Python assertions required")

HERE = Path(__file__).resolve().parent


def validate(r, t, a, *, cyclic):
    """Read contacts directly. In open mode a includes both exterior widths."""
    d = t * (3*r - 1)
    if not a or not 1 <= min(a) <= max(a) <= 2*d:
        return None
    if cyclic:
        a = (a[-1], *a, a[0])
    xs = a[1:-1]
    u = [x + y + z - d for x, y, z in zip(a, xs, a[2:])]
    if not u or min(u) <= 0:
        return None
    counts = [(x-1)//v + 1 for x, v in zip(xs, u)]
    if max(counts) > 2*r:
        return None
    for i, (m, v) in enumerate(zip(counts, u)):
        room = m*v - xs[i]
        for j in (i-1, i+1):
            if not cyclic and not 0 <= j < len(xs):
                continue
            k = j % len(xs)
            room -= max(0, xs[k] - (2*r-m)*u[k])
        if room < 0:
            return None
    return counts


def small():
    # All open alternating interiors of lengths 1, 3 and 5 at (2,1).
    r, t, d = 2, 1, 5
    widths = range(1, 2*d+1)
    # A high centre y satisfies 0 < x+y+z-d < y/r.
    high = [(x, y, z) for x, y, z in product(widths, repeat=3) if 0 < r*(x+y+z-d) < y]
    trials = [(x,) for x in widths] + high + [(*a, *b[1:]) for a in high for b in high if a[2] == b[0]]
    T = (d+4*r-5)//(4*r-4)
    hist, edges = Counter(), []
    for body in trials:
        x, z = body[0], body[-1]
        for L, R in product(widths, repeat=2):
            m = validate(r, t, (L, *body, R), cyclic=False)
            if m is None or any((v > r) != bool(i % 2) for i, v in enumerate(m)):
                continue
            b = sum(body)-r*t*len(body)
            B = max(2*T, L+R-min(d-1, x, z))
            assert b >= t-B
            closed = (*body, R, d+B-L-R, L)
            assert validate(r, t, closed, cyclic=True)
            assert sum(closed) - r*t*len(closed) == b+B-t
            hist[len(body)] += 1
            edges.append(((L, x), (z, R), b))
    for j in range((d+1)//2):
        def U(a, b):
            return max(T, a-j, a+j-b)
        price = {(L, x): U(x, L) for L, x in product(widths, repeat=2)}
        for _ in range(len(price)):
            before = dict(price)
            for v, w, cost in edges:
                price[v] = min(price[v], cost + price[w])
            if before == price:
                break
        assert all(price[v]-price[w] <= cost for v, w, cost in edges)
        assert all(t-U(L, x) <= y <= U(x, L) for (L, x), y in price.items())
    print("finite check (2,1), length and count", sorted(hist.items()))


def decode(r):
    # Only input from CI is the list of triples in its Lean source, no Python witness table.
    stem = "SlateTie" if r == 12 else f"SlateAt{r}"
    text = (HERE / "src" / "S" / (stem + ".lean")).read_text(encoding="utf8")
    raw = re.search(rf"def packet{r} : List Arc := (\[.*?\])\s*\n\s*(?:theorem|def)", text, re.S)[1]
    packets = ast.literal_eval(raw.replace("⟨", "(").replace("⟩", ")"))
    d = 30*r-10
    widths = []
    for i, (left, right, steps) in enumerate(packets):
        pair = (5, left+5)
        for p, q, w in steps:
            L, x = pair
            y = d+p-L-x
            z = d+q-x-y
            pair = (z, d+w-y-z)
            widths.extend((x, y, z))
        assert pair == (5+right, 5)
        widths.append(5)
        stop = d-9-packets[(i+1) % len(packets)][0]
        assert stop >= 5+right and (stop-5-right) % 14 == 0
        for a in range(5+right, stop, 14):
            widths.extend((d-4-a, a+14, 5))
    return widths


def packets():
    for r in range(10, 17):
        xs = decode(r)
        m = validate(r, 10, xs, cyclic=True)
        assert m is not None
        n = len(m)
        cuts = [i for i in range(n) if max(m[i-1], m[i]) <= r]
        arcs = Counter()
        for i, j in zip(cuts, cuts[1:] + [cuts[0]+n]):
            body = (xs+xs)[i:j]
            assert all((m[h % n] > r) == bool((h-i) % 2) for h in range(i, j))
            b = sum(body)-10*r*(j-i)
            if j-i == 3:
                assert b == sum(body) - (30*r-10) - 10
            arcs[j-i] += 1
        assert sum(k*v for k,v in arcs.items()) == n and set(arcs) == {1,3}
        balance = sum(xs)-10*r*n
        assert balance == (0 if r == 12 else -1)
        if r == 12:
            assert arcs == {1: 2, 3: 40}
        print("packet", r, n, balance, sorted(arcs.items()))


def margin(r):
    return (F(955793*r-9770481, 1530144) - F(18*r-42, 13) +
            F(4*(8*r-38), 39) - F(8*r, 250) - F(8*r, 3000))


if __name__ == "__main__":
    assert validate(2, 1, [1], cyclic=True) is None
    assert validate(2, 1, [2], cyclic=True) == [2]
    assert validate(2, 1, [2, 2], cyclic=True) == [2, 2]
    small()
    packets()
    assert margin(289) > margin(288) > 0
    print("CIII (5), margin at 288 and slope", margin(288), margin(289)-margin(288))
