"""Independent exact check of CXIII from the displayed data, with all t covered.

Every scalar in check_ray is a pair (constant, coefficient) at integer j >= 0.
A finite right endpoint is exclusive. No calls to the supplied controls.
"""
from fractions import Fraction
from math import ceil
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

START = {5: 22, 6: 30, 7: 36, 8: 46, 9: 54}
LEVELS = {5: "2222", 6: "21121", 7: "222222", 8: "2242221", 9: "22213344"}
BOUND = {5: (36, 57), 6: (38, 62), 7: (67, 137), 8: (60, 144), 9: (87, 181)}


def heights(r, s):
    digits = LEVELS[r]
    if r == 5:
        digits = {3: "2333", 4: "1321", 5: "1321", 6: "1321", 7: "2132"}.get(s, digits)
    if r == 7 and s in range(3, 8):
        digits = "213121"
    return list(map(int, digits))


def make(r, t):
    """Solve both contact inequalities, then the central equation and the join."""
    d = (3*r-1)*t
    M = 2*r-1
    H = heights(r, d % M)
    step = []
    for i, (h, j) in enumerate(zip(H, H[1:])):
        c, b = 2*r-2-i, 3+i
        p = max(ceil(Fraction(d-h-coef*(j-h), M)) for coef in (b-1, b))
        def contact(x):
            y = x+j-h
            return d-h+x <= min(c*x+(b-1)*y, (c-1)*x+b*y)
        assert contact(p) and not contact(p-1)
        step.append(p-1)
    T = d+1-H[-1]-2*sum(step)
    A, B = T//2, (T+1)//2
    assert A+B == T
    def arm(x):
        out = []
        for i, inc in enumerate(step):
            out += [H[i], d+1-x-H[i], x+inc]
            x += inc
        return out
    center = arm(A)+[H[-1]]+arm(B)[::-1]
    u, w = ceil(Fraction(A, 3)), ceil(Fraction(B, 3))
    h = H[0]
    Y, W = d+u-h-A, d+w-h-B
    U = T-t-2*r+2
    v0 = ceil(Fraction(Y, 2*r-3))
    # ell <= 3(f+z-B), i.e. v >= g - 2U.
    other = 3*B+3*u-2*h-w-2*U
    def complete(v):
        return [v+h-u, Y, A]+center+[B, W, h+U-v-w]
    return v0, other, complete, T


def value(z, j):
    return z[0]+j*z[1]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y, k=1):
    return x[0]-k*y[0], x[1]-k*y[1]


def holds(z, first, stop, lower=0):
    assert first >= 0 and (stop is None or stop > first)
    assert value(z, first) >= lower
    assert z[1] >= 0 if stop is None else value(z, stop-1) >= lower


def regions(x, u, r, first, stop):
    # Split exactly where x - k*u changes between positive and nonpositive.
    cuts = {first}
    for k in range(1, 2*r+1):
        a, b = minus(x, u, k)
        if b:
            j = (-a)//b+1 if b > 0 else -(a//b)
            if j > first and (stop is None or j < stop):
                cuts.add(j)
    starts = sorted(cuts)
    for left, end in zip(starts, starts[1:]+[stop]):
        k = ceil(Fraction(value(x, left), value(u, left)))
        assert 1 <= k <= 2*r
        holds(minus(x, u, k-1), left, end, 1)
        holds(minus((0, 0), minus(x, u, k)), left, end)
        yield left, end, k


def check_ray(r, t, stride, base, slope, first=0, stop=None):
    n = 6*r-5
    assert len(base) == len(slope) == n
    assert (sum(base)+1, sum(slope)) == (n*r*t, n*r*stride)
    a = list(zip(base, slope))
    d = ((3*r-1)*t, (3*r-1)*stride)
    u = [minus(add(add(a[i-1], x), a[(i+1) % n]), d) for i, x in enumerate(a)]
    assert (sum(z[0] for z in u)+3, sum(z[1] for z in u)) == (n*t, n*stride)
    pieces = 0
    for i, x in enumerate(a):
        holds(x, first, stop, 1)
        holds(minus(add(d, d), x), first, stop)
        holds(u[i], first, stop, 1)
        for left, end, k in regions(x, u[i], r, first, stop):
            pieces += 1
            slack = minus((0, 0), minus(x, u[i], k))
            # The sum of both positive parts is the maximum of four linear forms.
            p, q = (minus(a[j], u[j], 2*r-k) for j in (i-1, (i+1) % n))
            for tax in [(0, 0), p, q, add(p, q)]:
                holds(minus(slack, tax), left, end)
    return pieces


def lifted(r, t):
    D = 3*r-1
    v, g, complete, T = make(r, t)
    a = complete(max(v, g))
    slopes = [4*r-1, (4*r-4)*D, 3*D]
    for i in range(r-2):
        slopes += [0, (4*r-5-2*i)*D, (5+2*i)*D]
    # Lift the chosen seed without recalculating the maximum.
    return T, check_ray(r, t, 4*r-2, a, slopes+[0]+slopes[::-1])


def canonical(r, t, step):
    v, g, a, T = make(r, t)
    v1, g1, a1, T1 = make(r, t+step)
    # d rises by 2*(2r-1)*(2r-3)*D. Every internal P rises by
    # 2*(2r-3)*D. Hence T rises by 6*(2r-3)*D, divisible by 6.
    # Both rounded outer counts have constant remainders.
    assert T1-T == 6*(2*r-3)*(3*r-1)
    assert v1-v == (4*r-4)*(3*r-1) and g1-g == (5*r-3)*(2*r-3)
    speed = (v1-v)-(g1-g)
    assert speed > 0
    cross = max(0, ceil(Fraction(g-v, speed)))
    pieces = 0
    for now, after, left, end in [(g, g1, 0, cross), (v, v1, cross, None)]:
        if end == left:
            continue
        base = a(now)
        slope = [y-x for x, y in zip(base, a1(after))]
        pieces += check_ray(r, t, step, base, slope, left, end)
    return pieces, int(cross > 0)


def compare():
    old = Path(__file__).resolve().parents[2]/"notes-21-103/src/L"
    # XCV plus scaling. Check the actual widths of the two historical witnesses.
    overlap = []
    for r in (5, 6):
        raw = (old/f"LoomR{r}T15.lean").read_text()
        match = re.search(r'word\d+_15 : List Int := \[([0-9,\s]+)\]', raw)
        a = list(map(int, match.group(1).split(",")))
        d = (3*r-1)*15
        n = len(a)
        u = [x+a[i-1]+a[(i+1) % n]-d for i, x in enumerate(a)]
        assert min(a+u) >= 1 and max(a) <= 2*d and sum(a) < 15*r*n
        for i, x in enumerate(a):
            k = ceil(Fraction(x, u[i]))
            assert k <= 2*r
            assert x+sum(max(0, a[j]-(2*r-k)*u[j]) for j in (i-1, (i+1) % n)) <= k*u[i]
        overlap.extend((r, t) for t in range(START[r], 58) if t % 15 == 0)
    print("Below 58:", sum(58-b for b in START.values()), "including XCV multiples", overlap)


def main():
    prefixes = {5: [5*t+j for t, j in enumerate((-1,-2,-2,-4,-4,-4,-4,-4,-6,-4,-5,-5,-7), 22)],
                6: [5*t-(6 if t < 33 else 8) for t in range(30, 37)],
                7: [174,179,184,189,190,199], 8: [220,225,228,235], 9: [257,263,265,269,273]}
    for r, b in START.items():
        step = 4*r-2
        start = [lifted(r, t) for t in range(b, b+step)]
        T = [x for x, _ in start]
        assert T[:len(prefixes[r])] == prefixes[r]
        correction = [(2*r-1)*x-3*(3*r-1)*t for t, x in enumerate(T, b)]
        assert (min(correction), max(correction)) == BOUND[r]
        step2 = step*(2*r-3)
        rays = [canonical(r, t, step2) for t in range(b, b+step2)]
        print(r, "t >=", b, "length", 6*r-5, "C", BOUND[r],
              "lifted classes/pieces", step, sum(z for _, z in start),
              "direct classes/pieces/max switches", step2, sum(z for z, _ in rays), sum(s for _, s in rays))
    compare()


if __name__ == "__main__":
    main()
