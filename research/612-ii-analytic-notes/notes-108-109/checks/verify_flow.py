"""Check CIX against a capacitated matching with arbitrary augmenting paths."""
from ast import parse, literal_eval, Assign, Name
from collections import deque
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O.")


def flow(B, D):
    # One supply vertex per site, even if it is both neighbours of a demand.
    n = len(B)
    s, t = 2*n, 2*n+1
    res = [{} for _ in range(2*n+2)]

    def edge(i, j, cap):
        res[i][j], res[j][i] = cap, 0

    for i, d in enumerate(D):
        if d:
            edge(s, i, d)
            for j in {(i-1) % n, (i+1) % n}:
                if B[j]:
                    edge(i, n+j, d)
    for j, b in enumerate(B):
        if b:
            edge(n+j, t, b)
    value = 0
    while True:
        todo = deque([s])
        parent = {s: s}
        while todo and t not in parent:
            i = todo.popleft()
            for j, cap in res[i].items():
                if cap > 0 and j not in parent:
                    parent[j] = i
                    todo.append(j)
        if t not in parent:
            return value
        path = []
        i = t
        while i != s:
            path.append((parent[i], i))
            i = parent[i]
        add = min(res[i][j] for i, j in path)
        value += add
        for i, j in path:
            res[i][j] -= add
            res[j][i] += add


def split(v):
    n = len(v)
    I = range(n)
    B = [max(0, x) for x in v]
    D = [max(0, -x) for x in v]
    A = [min(B[i], D[i-1]+D[(i+1) % n]) for i in I]
    E = [b-a for a, b in zip(A, B)]
    c = [max(0, A[i]-D[i-1]) for i in I]
    R = [max(0, A[i]-D[i-1]+c[(i-2) % n]) for i in I]
    L = [a-r for a, r in zip(A, R)]
    S = [D[i]-R[i-1]-L[(i+1) % n] for i in I]
    assert min(S+R+L) >= 0
    assert all(R[i] == max(0, A[i]-D[i-1]+R[(i-2) % n]) for i in I)
    assert sum(E)-sum(S) == sum(v)
    if any(B):
        assert flow(B, D) == sum(A)
        primal = sum(E)
        dual = sum(B[i] for i in I if E[i]) - sum(
            D[i] for i in I if E[i-1] or E[(i+1) % n])
        assert primal == dual
    return sum(E), sum(S)


def data(word, r, t):
    d = t*(3*r-1)
    assert 1 <= min(word) <= max(word) <= 2*d
    n = len(word)
    I = range(n)
    u = [word[i-1]+word[i]+word[(i+1) % n]-d for i in I]
    if min(u) < 1:
        return None
    for i in I:
        k = 1+(word[i]-1)//u[i]
        if k > 2*r:
            return None
        room = k*u[i]-word[i]
        for j in (i-1, (i+1) % n):
            room -= max(0, word[j]-(2*r-k)*u[j])
        if room < 0:
            return None
    return u


def original(word, r, t, u):
    v = [x-r*p for x, p in zip(word, u)]
    loss, free = split(v)
    assert loss-free == (3*r-1)*(r*t*len(word)-sum(word))
    return loss, free


def small():
    r, t = 2, 1
    for n in range(1, 6):
        words = lifted = with_demand = 0
        for a in product(range(1, 11), repeat=n):
            u = data(a, r, t)
            if u is None:
                continue
            words += 1
            original(a, r, t, u)
            if n > 4:
                continue
            choices = [range(-2, 3 if x > r*p else 1) for x, p in zip(a, u)]
            for v in product(*choices):
                if max(v) <= 0:
                    continue
                if all(v[i]*u[i-1]+u[i]*v[i-1] <= 0 for i in range(n)):
                    lifted += 1
                    with_demand += int(split(v)[0] > 0)
        print("period", n, "valid words", words, "extra Law tests with demand", lifted,
              "with uncovered demand", with_demand)


def perturbed(word, r, u):
    # Choose unequal demand/excess ratios. Let each low take the larger
    # adjacent ratio, with an optional surplus. This enforces Law directly.
    n = len(word)
    uncovered = 0
    for seed in range(1, 21):
        z = [1+(seed*(i+1)+i*i) % 17 if x > r*p else 0
             for i, (x, p) in enumerate(zip(word, u))]
        v = [p*(z[i] or -max(z[i-1], z[(i+1) % n])-(seed+i) % 3)
             for i, p in enumerate(u)]
        assert all(v[i] <= 0 or word[i] > r*u[i] for i in range(n))
        assert all(v[i]*u[i-1]+u[i]*v[i-1] <= 0 for i in range(n))
        uncovered += int(split(v)[0] > 0)
    return uncovered


def cycles():
    # Read only the CI input blocks. Reconstruct widths from centered excesses.
    tree = parse((Path(__file__).parent/"controls116.py").read_text())
    blocks, = [literal_eval(node.value) for node in tree.body if isinstance(node, Assign)
               and isinstance(node.targets[0], Name) and node.targets[0].id == "witnesses"]
    assert set(blocks) == set(range(10, 17))
    unpaid = 0
    for r, rows in sorted(blocks.items()):
        d = (3*r-1)*10
        excess = []
        for i, (_, _, right, section) in enumerate(rows):
            k, m = divmod(d+1-15-right-rows[(i+1) % len(rows)][1], 14)
            assert m == 0 and k >= 0
            for triple in section:
                excess.extend(triple)
            excess.extend([1]+[15, 15, 1]*k)
        a = [5, 5+rows[0][1]]
        for p in excess:
            a.append(d+p-a[-1]-a[-2])
        assert a[-2:] == a[:2]
        word = a[1:-1]
        assert data(word, r, 10) == excess
        unpaid += perturbed(word, r, excess)
        print("CI max flow", r, "unpaid, spare", *original(word, r, 10, excess))
    for r in (16, 17, 30, 203, 5000, 10**10+1):
        d = 27*r-9
        word = [4*r, 22*r+7, r, 4*r-14, 22*r+8, r+30, d, d, r-8]
        u = data(word, r, 9)
        assert u and original(word, r, 9, u)[0] == r+7
        unpaid += perturbed(word, r, u)
    print("260 modified balances on CI and ring words, with residual demand", unpaid)
    # Deliberately inadmissible alternating data. Two local maxima need
    # four units in total from two shared units. Flow must catch this.
    assert flow([0, 3, 0, 3], [1, 0, 1, 0]) == 2
    print("Six ring instances and the shared-capacity negative control passed.")


def price_test(path):
    # Values come from the final computed square. Close the eight-layer
    # segment and compute adjusted balances using the potential itself.
    a = [381, 403, 31, 368, 417, 28, 358, 423, 801, 801]
    u = data(a, 30, 9)
    assert u
    original(a, 30, 9, u)
    pairs = list(zip(a[-1:]+a[:-1], a))
    W = {}
    with open(path) as stream:
        for i, row in enumerate(stream, 1):
            if i in a:
                values = list(map(int, row.split()))
                assert len(values) == 1602
                for x, y in pairs:
                    if i == x:
                        W[x, y] = values[y-1]
    P = [89*W[x, y]-30*(y-x) for x, y in pairs]
    v = [x-30*u[i]+P[i]-P[(i+1) % len(a)] for i, x in enumerate(a)]
    assert v[1:7] == [0, 89, -89, 89, -89, 89]
    test = v[1]*u[2]+v[2]*u[1]
    assert test == 89*14 > 0
    print("Closed rank 30 example, first adjusted pair test", test)


if __name__ == "__main__":
    small()
    cycles()
    price_test(sys.argv[1])
