"""Finite checks of the formulas in CVI and CVII, separate from both controls."""
from collections import defaultdict
from itertools import product

if not __debug__:
    raise SystemExit("Use Python without -O.")


def residue(x, k):
    return x if k == 1 else (x-1) % (k-1)+1


def check(r, t, full):
    d = t*(3*r-1)
    assert d < 4*r*r
    S = 2*d+2
    B = 4*r*S
    widths = range(1, 2*d+1)
    by_edge = defaultdict(list)
    triples = tests = splits = contacts = transitions = 0
    blocked = allowed = False

    class Face:
        def __init__(self, x, p, y):
            self.x, self.p, self.y = x, p, y
            self.k = k = (x+p-1)//p
            self.s = s = p*k-x
            self.ell = l = p-s
            self.a = a = residue(x, k)
            self.b = b = residue(y, 2*r+1-k)
            self.lowest = y if k == 2*r else 0
            self.base = (2*k-1)*S
            assert a <= l
            self.q = [self.base + (2*d+1 if i < b else
                                   max(-2*d, b-i) if l == a else l-a)
                      for i in range(s+1)]
            assert all(0 <= v <= B and (v <= B//2) == (k <= r) for v in self.q)
            assert self.q == sorted(self.q, reverse=True)
            # All changes of truth of a load test, including just below equality.
            self.cuts = {-1, B+1, *self.q, *(v-1 for v in self.q)}

        def need(self, c):
            v = c-self.base
            if v >= 2*d+1:
                i = 0
            elif self.a == self.ell and v >= -2*d:
                i = self.b+max(0, -v)
            elif self.a < self.ell and v >= self.ell-self.a:
                i = self.b
            else:
                i = self.s+1
            return max(i, self.lowest)

        def tax(self, other):
            return max(0, other.x-(2*r-self.k)*other.p)

    for a, x, b in product(widths, repeat=3):
        p = a+x+b-d
        if p <= 0 or x > 2*r*p:
            continue
        triples += 1
        left, right = Face(x, p, a), Face(x, p, b)
        by_edge[x, b].append((left, right))
        s = left.s
        for c in left.cuts:
            i = left.need(c)
            assert i >= 0
            # Reversing the two outer widths also covers the right face.
            assert all((i <= j) == (j >= left.lowest and load <= c)
                       for j, load in enumerate(left.q))
            tests += 1
        assert left.need(-1) > s           # an incoming B+1 disables the state
        if full:
            # All ways to split the budget, even with unused slack.
            actual = {(u, v) for i, u in enumerate(left.q) for j, v in enumerate(right.q)
                      if i >= left.lowest and j >= right.lowest and i+j <= s}
            for c, e in product(left.cuts, right.cuts):
                fits = any(u <= c and v <= e for u, v in actual)
                assert fits == (left.need(c)+right.need(e) <= s)
                splits += 1

    for (x, y), faces in by_edge.items():
        for (A, X), (C, Y) in product(faces, by_edge[y, x]):
            # The second triple is stored in reverse order, so Y faces X.
            if full:
                for i, u in enumerate(X.q):
                    for j, v in enumerate(Y.q):
                        assert (u+v <= B) == (i >= X.tax(Y) and j >= Y.tax(X))
                        contacts += 1
            if X.k > r or Y.k <= r:
                continue
            R = Y.s-Y.tax(X)
            if Y.k == 2*r and R >= 0 and X.tax(Y) <= X.s:
                blocked |= R < C.y
                allowed |= R >= C.y
            # Direct two-tile test. Enumerate the two budgets at the seam.
            # On each free outer face its full remainder minimizes the load.
            direct = {(A.q[X.s-i], C.q[Y.s-j])
                      for i, u in enumerate(X.q) for j, v in enumerate(Y.q)
                      if u+v <= B and j >= Y.lowest and Y.s-j >= C.lowest}
            # None means zero debt. For positive debt use all input cutoffs.
            for c in [None, *A.cuts]:
                L = 0 if c is None else A.need(c)
                answer = min((v for u, v in direct if c is None or u <= c), default=None)
                possible = L+X.tax(Y) <= X.s and R >= 0 and (Y.k < 2*r or C.y <= R)
                assert answer == (C.q[R] if possible else None)
                transitions += 1

    assert transitions > 0
    print("r,t", r, t, "triples", triples, "inverse cutoffs", tests,
          "low-high tests", transitions)
    if full:
        print("budget splits (threshold pairs)", splits, "facing budget pairs", contacts)
    print("count 2r with residual: blocked, allowed", blocked, allowed)
    return blocked, allowed


def boundary():
    # Test both linear-price obstructions directly on the three centers.
    for r, t, x, y in [(16, 9, 16, 408), (12, 10, 17, 335)]:
        d = t*(3*r-1)
        heights = [1, x, y, x, 1]
        p, q, w = (sum(heights[i:i+3])-d for i in range(3))
        assert p == w > 0 and q > 0
        k, m = (x+p-1)//p, (y+q-1)//q
        assert k <= r < m <= 2*r
        assert x + max(0, y-(2*r-k)*q) <= k*p
        assert y + 2*max(0, x-(2*r-m)*p) <= m*q
        cost = 2*x+y-3*r*t
        minimum = 2*r*(x-1)//(3*r-1)
        assert minimum > cost
        print("r,t", r, t, "height", (3*t+1)//2, "linear price floor", minimum, "cost", cost)


if __name__ == "__main__":
    check(2, 1, True)
    assert check(2, 3, False) == (True, True)
    boundary()
