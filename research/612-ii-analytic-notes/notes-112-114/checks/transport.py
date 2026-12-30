"""Independent finite tests for CXII and CXIV. Use flow, then optimize price loss."""
from ast import literal_eval
from collections import deque
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")


def unpaid(v, radius):
    """Residual demand in a capacitated circular bipartite graph."""
    n = len(v)
    src, dst = n, n+1
    cap = [{} for _ in range(n+2)]
    def edge(i, j, c):
        cap[i][j], cap[j][i] = c, 0
    left = 0
    for i, x in enumerate(v):
        if x > 0:
            left += x
            edge(src, i, x)
            for j, y in enumerate(v):
                if y < 0 and min((i-j) % n, (j-i) % n) <= radius:
                    edge(i, j, min(x, -y))
        if x < 0:
            edge(i, dst, -x)
    while left:
        prev = {src: None}
        todo = deque([src])
        while todo and dst not in prev:
            i = todo.popleft()
            for j, c in cap[i].items():
                if c > 0 and j not in prev:
                    prev[j] = i
                    todo.append(j)
        if dst not in prev:
            break
        f, j = left, dst
        while j != src:
            i = prev[j]
            f, j = min(f, cap[i][j]), i
        j = dst
        while j != src:
            i = prev[j]
            cap[i][j] -= f
            cap[j][i] += f
            j = i
        left -= f
    return left


def intervals(v, radius):
    if sum(v) > 0:
        return False
    # Adding a full period increases demand by at most the added reserves.
    n = len(v)
    for i in range(n):
        debt = -sum(max(0, -v[j % n]) for j in range(i-radius, i+radius))
        for k in range(n):
            debt += max(0, v[(i+k) % n])-max(0, -v[(i+k+radius) % n])
            if debt > 0:
                return False
    return True


def test_small():
    tests = paid = cycles = 0
    for n in range(1, 6):
        for v in product(range(-2, 3), repeat=n):
            cycles += 1
            for radius in range(n+2):
                ok = intervals(v, radius)
                assert ok == (unpaid(v, radius) == 0)
                paid += ok
                tests += 1
    print("Signed cycles", cycles, "radii tested", tests, "feasible", paid, "infeasible", tests-paid)


def balances(r, t, a):
    n = len(a)
    d = (3*r-1)*t
    u = [a[i-1]+x+a[(i+1) % n]-d for i, x in enumerate(a)]
    assert min(a+u) >= 1 and max(a) <= 2*d
    for i, x in enumerate(a):
        k = 1+(x-1)//u[i]
        taxes = [a[j]-(2*r-k)*u[j] for j in (i-1, (i+1) % n)]
        assert k <= 2*r and max(0, *taxes, sum(taxes)) <= k*u[i]-x
    v = [x-r*y for x, y in zip(a, u)]
    assert sum(v) == (3*r-1)*(r*t*n-sum(a))
    return v


def previous():
    """Read the arc data in CI, independently of controls119.py."""
    folder = Path(__file__).resolve().parents[2]/"notes-21-103/src/S"
    for r, length in enumerate([101, 110, 122, 192, 143, 149, 79], 10):
        src = folder/("SlateTie.lean" if r == 12 else f"SlateAt{r}.lean")
        text = re.search(r'def packet\d+ : List Arc := (\[.*?\])\s*\n\n', src.read_text(), re.S)[1]
        arcs = literal_eval(text.replace("⟨", "(").replace("⟩", ")"))
        a = []
        for j, (D, E, triplets) in enumerate(arcs):
            x, L = D+5, 5
            for p, q, w in triplets:
                a += [x, 30*r-10+p-L-x, L+q-p]
                x, L = x+w-q, a[-1]
            assert x == 5 and L == 5+E
            a.append(5)
            k, rem = divmod(30*r-24-E-arcs[(j+1) % len(arcs)][0], 14)
            assert rem == 0 and k >= 0
            for b in range(L, L+14*k, 14):
                a.extend((30*r-14-b, b+14, 5))
        v = balances(r, 10, a)
        assert len(a) == length and sum(v) == (0 if r == 12 else 3*r-1)
        if r == 12:
            loss = [unpaid(v, i) for i in range(6)]
            assert loss[4] > 0 and loss[5] == 0
            print("CI rank 12, length 122, unpaid at radii 0..5", loss)
        else:
            assert unpaid(v, length) == sum(v) > 0
    print("CI ranks 10,11,13,14,15,16 leave demand even with unrestricted distance.")


def worst(v, flank, b):
    # Corrected demand less capacity is linear on the core, and a sum of
    # min(0, affine) on the flanks. This concave function has a minimum at
    # some vertex of [0,b]^(len(v)+1). Minimize it by a two-state recursion.
    dp = {0: 0, b: 0}
    for i, x in enumerate(v):
        def contribution(diff):
            y = x+diff
            return y if flank <= i < len(v)-flank else min(0, y)
        dp = {q: min(z+contribution(q-p) for p, z in dp.items()) for q in (0, b)}
    return min(dp.values())


def barrier():
    tests = lower = 0
    for m in (1, 4, 5, 6, 9, 10, 14, 15, 21, 25, 50):
        for r in (407*m+23, 407*m+24, 10**32+7):
            y = 23*r-37*m-23
            a = [y-1, 2*r+1]
            for i in range(m):
                x, z = 2*r+16+37*(m-i), 2*r+16+37*i
                a += [x, y, z, x-15, y-1, z+22]
            a += [2*r+16, 23*r+24, 2*r-31, 2*r+37*m+48]
            v = balances(r, 9, a)
            assert sum(v) == -(3*r-1)*(24*m+34)
            for k in range(m//5+1):
                gap = (m-5*k)*(2*r+24)+88*k
                assert gap > 0
                for unit in (1, 3):
                    w = [unit*x for x in v[2:-4]]
                    limit = (gap*unit-1)//(6*k+1)
                    for b in (0, 1, limit, limit+1, r*r):
                        margin = worst(w, 6*k, b)
                        assert margin >= unit*gap-(6*k+1)*b
                        tests += 1
                        if b <= limit:
                            assert margin > 0
                            lower += 1
            if m == 5:
                assert unpaid(v, 6) > 0
    print("CXIV oscillation tests", tests, "strictly below the required bound", lower)


if __name__ == "__main__":
    test_small()
    previous()
    barrier()
