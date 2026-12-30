"""Independent finite tests for cyclic indexing, contact and density."""
from itertools import product

if not __debug__:
    raise SystemExit("Assertions required")


def site(r, a, u, i):
    # The two positive parts equal the largest tax over four subsets.
    q, rem = divmod(a[i], u[i])
    m = q + bool(rem)
    assert 1 <= m <= 2*r
    x = a[i-1] - (2*r-m)*u[i-1]
    j = (i+1) % len(a)
    y = a[j] - (2*r-m)*u[j]
    assert all(a[i]+tax <= m*u[i] for tax in (0, x, y, x+y))
    return m


def cycle(r, t, a):
    d = t*(3*r-1)
    assert 1 <= min(a) and max(a) <= 2*d
    u = [sum(z)-d for z in zip(a[-1:]+a[:-1], a, a[1:]+a[:1])]
    assert min(u) > 0
    for i in range(len(a)):
        site(r, a, u, i)
    return u


def gaps(marks):
    low = [i for i, v in enumerate(marks) if v]
    return list(zip(low, low[1:] + [i+len(marks) for i in low[:1]]))


def windows(marks):
    n = len(marks)
    w = sum(not any(marks[(i+offset) % n] for offset in range(4)) for i in range(n))
    edges = gaps(marks)
    assert w == (sum(max(0, y-x-4) for x, y in edges) if edges else n)
    return w


def nine(r, a):
    assert r >= 16
    cycle(r, 9, a)
    n = len(a)
    w = windows([x <= r-6 for x in a])
    E = sum(a)-9*r*n
    U = 28*(2*r-1)
    lam = (2*r-8)//3
    assert U <= 120*lam and 0 < lam*n <= 3*U*(E+20*w)
    assert n <= 360*E+7200*w
    if w == 0:
        assert E >= (n+359)//360 > 0
    return w, E


def main():
    masks = words = four = 0
    for n in range(1, 13):
        for mask in product((False, True), repeat=n):
            masks += 1
            w = windows(mask)
            assert w == windows(mask[-1:]+mask[:-1]) == windows(mask*2)//2
            if any(all(mask[(i+j) % n] for j in range(3)) for i in range(n)):
                continue
            for r, t, D in ((16, 9, 10), (17, 9, 11), (12, 10, 5)):
                a = [D if marked else 2*t*(3*r-1) for marked in mask]
                words += 1
                if t == 9:
                    assert nine(r, a)[0] == w
                else:
                    cycle(r, t, a)
                    if not w:
                        assert sum(a) >= 120*n
                        four += 1
    assert masks == 8190
    print("Periods 1..12, masks, admissible test words, four-covered (12,10)", masks, words, four)
    for r in (16, 17, 18, 101, 10**9):
        for n in range(1, 6):
            assert nine(r, [9*r]*n) == (n, 0)
    # One mark per disjoint block need not imply coverage at all starts.
    a = [5,700,700,700,700,700,700,5]
    cycle(12, 10, a)
    assert windows([x <= 5 for x in a]) == 3
    print("No marks, repeated indices and disjoint-block pitfall checked.")


if __name__ == "__main__":
    main()
