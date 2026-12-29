"""Additional finite checks for CIV and CV. No imports from the note controls."""
from fractions import Fraction
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without Python optimization.")


def bridges():
    # CIV §4. Exhaust all one-layer paths for r=2, t=1.
    domain = range(1, 11)
    paths = [(f, a, g) for f, a, g in product(domain, repeat=3)
             if a <= 2 * (f + a + g - 5)]
    tests = 0
    for L, x, z, R in product(domain, repeat=4):
        M = max(x, z)
        expected = max(M - 2, 3 + (M + 1) // 2 - L - R)
        actual = min(max(0, f-L) + max(0, x-a) + a-2 +
                     max(0, z-a) + max(0, g-R) for f, a, g in paths)
        assert actual == expected
        tests += 1
    print("CIV: one-layer optima", tests)


def word(r, t, a):
    """Compute the two individual charges, retaining their multiplicities."""
    n = len(a)
    d = (3*r-1)*t
    assert 0 < min(a) and max(a) <= 2*d
    u = [a[i-1] + a[i] + a[(i+1) % n] - d for i in range(n)]
    assert min(u) > 0
    k = [1 + (x-1)//h for x, h in zip(a, u)]
    assert max(k) <= 2*r
    errors = []
    for i, x in enumerate(a):
        slack = k[i]*u[i]-x
        c = 2*r-k[i]
        costs = [max(0, a[j]-c*u[j]) for j in (i-1, (i+1) % n)]
        assert max(costs) <= slack
        assert k[i]+k[i-1] <= 2*r+1
        errors.append(sum(costs)-slack)
    return u, k, errors


def repairs():
    # CV §§1–3. At t=r+2 realize C=0 and all comparisons with C, 2C.
    samples = [
        ((5, 5, 36, 6, 5), 5, 0),
        ((21, 5, 16, 24, 10), 1, 2),
        ((15, 13, 21, 11, 18), 1, 1),
        ((17, 11, 16, 18, 13), 3, 2),
        ((15, 12, 21, 12, 17), 2, 1),
        ((15, 10, 21, 14, 15), 4, 1),
        ((21, 17, 7, 19, 20), 1, 3),
        ((18, 15, 11, 19, 15), 3, 3)]
    tests = different = 0
    for inner, E, C in samples:
        a = (80, *inner, 80)
        u, k, err = word(3, 5, a)
        assert [i for i, v in enumerate(err) if v > 0] == [3]
        assert (err[3], 6-k[3]) == (E, C)
        for payment in product(range(3), repeat=5):
            p, x, y, z, w = payment
            changed = (80, *(b+c for b, c in zip(inner, payment)), 80)
            full = max(word(3, 5, changed)[2]) <= 0
            exact = (a[3]+y <= (k[3]-1)*(u[3]+x+y+z) or
                     E <= C*(p+w) + 5*(x+z) + (11-k[3])*y)
            assert full == exact
            hits = (any(payment) and (E <= C or (any(payment[:4]) and any(payment[1:])))
                    and (E <= 2*C or any(payment[1:4])))
            if hits:
                assert full
            if max(payment) <= 1:
                assert hits == full
            different += int(full and not hits)
            tests += 1
    assert different > 0
    print("CV: repair vectors", tests, "valid repairs missing a mark", different)


def interval_test(n, marks):
    # Direct subset packing using masks on the circle. Each selected interval
    # must fit a lap. Cutting just before any selected start unwraps the family.
    masks = [sum(1 << ((s+j) % n) for j in range(l)) for s, l in marks if l <= n]
    best = {0: 0}
    for mask in masks:
        for used, value in list(best.items()):
            if not used & mask:
                best[used | mask] = max(best.get(used | mask, 0), value+1)
    nu = max(best.values())
    # Independently compare the iterated endpoints of §5 with this optimum.
    pos = list(range(n+1))
    potentials = [0]*(n+1)
    for m in range(1, nu+2):
        potentials = [s+i for s, i in zip(potentials, pos)]
        pos = [min([i+n+1] + [i+(s-i) % n+l for s, l in marks]) for i in pos]
        assert any(x <= i+n for i, x in enumerate(pos)) == (m <= nu)
    b = [y-x for x, y in zip(potentials, potentials[1:])]
    assert min(b) >= 0 and sum(b) == n*(nu+1)
    # Round on a lift. Marks longer than one lap still have to be covered.
    paid = []
    remainder = 0
    for v in b*(n+1):
        charge, remainder = divmod(remainder+v, n+1)
        paid.append(charge)
    assert not remainder and sum(paid) == n*(nu+1)
    for s, l in marks:
        assert sum(b[j % n] for j in range(s, s+l)) >= n+1
        for i in range(s, len(paid), n):
            assert any(paid[j % len(paid)] for j in range(i, i+l))


def intervals():
    tests = 0
    for n in range(1, 9):
        domain = list(product(range(n), (3, 4, 5)))
        # All families for n<=4. Up to three marks on longer circles.
        for size in range(len(domain)+1 if n <= 4 else 4):
            for family in combinations(domain, size):
                interval_test(n, family)
                tests += 1
    print("CV: periodic interval families", tests)


def levels():
    # N=1 and closed alternating N=2, with multiplicity.
    assert max(word(3, 5, [15])[2]) <= 0
    u, k, errors = word(3, 5, [17, 14])
    assert max(errors) <= 0 and k == [4, 2] and u[0] < u[1]
    # CV §8 reconstructed directly for m=4, independently of controls112.
    r = 5000
    a = [269982, 4979]
    for j in range(5):
        a.extend([5189-47*j, 124825, 5001+47*j])
        if j < 4:
            a.extend([5167-47*j, 124824, 5026+47*j])
    a.extend([4979, 269982])
    u, k, errors = word(r, 9, a)
    assert max(errors) <= 0 and max(x+y for x, y in zip(k, k[1:]+k[:1])) <= 2*r
    g = [Fraction(x, h)-r for x, h in zip(a, u)]
    assert [i for i, v in enumerate(g) if v >= 1] == list(range(3, 28, 2))
    assert all(g[i] <= -1 for i in range(2, 29, 2))
    positive = 0
    for i, j in combinations(range(2, 29, 2), 2):
        loss = sum(u[i+1:j:2])-sum(u[i:j+1:2])
        if i == 2 and j == 28:
            assert loss == 4
        if loss > 0:
            m, rem = divmod(j-i-2, 6)
            assert rem == 0 and loss+4*m+3 <= 27
            assert all(u[h+1]-u[h]-u[h+2] >= loss+2*m for h in range(i, j, 6))
            positive += 1
    surplus = sum(a)-9*r*len(a)
    assert surplus == 370065
    print("CV: level 1, 27 layers, G=4, positive subchains including the whole",
          positive, "period", len(a), "surplus", surplus)


if __name__ == "__main__":
    bridges()
    repairs()
    intervals()
    levels()
