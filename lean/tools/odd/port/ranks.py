"""Possible ranks of a five-width window. A diagnostic independent of the kernel.
Arguments X,Y,Z are *signed offsets from rt*, followed by the three excesses.
"""
import argparse
from math import gcd, lcm
from random import Random
from witness import DATA, profile, test


def clip(lo, hi, a, b):
    """Intersect the current integer interval with a*r + b >= 0."""
    if a > 0:
        lo = max(lo, -(b // a))
    elif a < 0:
        hi = min(hi, b // (-a))
    elif b < 0:
        hi = lo - 1
    return lo, hi


def spans(L, H, t, X, Y, Z, p, q, w):
    """Yield disjoint progressions (first,last,step), both endpoints included."""
    if t < 1 or L < 2 or L > H:
        raise ValueError("require t >= 1 and 2 <= L <= H")
    if min(p,q,w) <= 0 or X+Y+Z != q-t:
        return
    a = [p-t-X-Y,X,Y,Z,w-t-Y-Z]
    lo, hi = L,H
    for b in a:
        lo,hi = clip(lo,hi,t,b-1)
        lo,hi = clip(lo,hi,5*t,-2*t-b)
    for x,y,u,v in [(X,Y,p,q),(Y,Z,q,w)]:
        lo,hi = clip(lo,hi,2*u*v-t*(u+v),-x*v-y*u)
    for x,u in [(X,p),(Y,q),(Z,w)]:
        lo,hi = clip(lo,hi,2*u-t,-x)
    if lo > hi:
        return
    # Outer caps d+l+x and d+z+h dominate l and h. Replacing them by
    # the fixed upper bound on those widths preserves the demand exactly.
    M = 2*t*(3*H-1)
    caps = [M,p,q,w,M]
    step = lcm(*(c//gcd(c,t) for c in (p,q,w)))

    def slack(r):
        for j in (1,2,3):
            u = caps[j]
            y = r*t+a[j]
            m = (y-1)//u+1
            c = 2*r-m
            v = m*u-y
            f = r*t+a[j-1]-c*caps[j-1]
            g = r*t+a[j+1]-c*caps[j+1]
            yield from (c,v,v-f,v-g,v-f-g)

    for first in range(lo,min(lo+step,hi+1)):
        low, high = 0, (hi-first)//step
        if high == 0:
            if min(slack(first)) >= 0:
                yield first,first,step
            continue
        for b,c in zip(slack(first),slack(first+step)):
            low,high = clip(low,high,c-b,b)
            if low > high:
                break
        if low <= high:
            yield first+low*step,first+high*step,step


def compare(L,H,t,window):
    expected = {r for r in range(L,H+1) if test(r,t,*window)}
    found = {r for a,b,h in spans(L,H,t,*window) for r in range(a,b+1,h)}
    assert expected == found, (L,H,t,window,sorted(found^expected))
    return found


def audit():
    for t,(initial,runs) in DATA.items():
        a,u = profile(t,initial,runs)
        n = len(a)-2
        # The two walks do have the passage shape. This does not imply
        # a single fixed-rank Word for either path.
        assert n % 3 == 2 and u[-2] == 1 and u[-3] <= 2*t-3 and u[0] <= t+5
        for i in range(0,n,3):
            p,q,w = u[i:i+3]
            assert a[i] <= a[i+1] and t < q and p <= q+1
            assert t != 9 or q != 14 or w != 1 or p >= 5
        windows = [a[i:i+3]+u[i:i+3] for i in range(n)]
        ranks = [compare(193,249,t,W) for W in windows]
        assert all(ranks) and not set.intersection(*ranks)
        assert max(map(min,ranks)) == 249 and min(map(max,ranks)) == 194
        holes = sum(len(s) != max(s)-min(s)+1 for s in ranks)
        print(f"t={t} windows={n} max first=249 min last=194 disconnected={holes}")
        print("Different extreme demands come from windows",
              next(i for i,s in enumerate(ranks) if min(s)==249),
              next(i for i,s in enumerate(ranks) if max(s)==194))
        print("One price per centred cut cannot suffice across ranks 193 through 249.")
    rng = Random(61216)
    cases = 0
    for t in (8,9):
        for _ in range(350):
            lo = rng.randint(2,270)
            hi = lo+250
            x,y = (rng.randint(-hi*t,hi*t) for _ in range(2))
            p,q,w = (rng.randint(1,2*t+1) for _ in range(3))
            s = compare(lo,hi,t,(x,y,q-t-x-y,p,q,w))
            cases += bool(s)
    print("700 deterministic extra windows tested.",cases,"nonempty")
    for t,top in ((8,11432),(9,99980)):
        d = (3*top-1)*t
        prev = (2*d+1)**2*(3*t*(3*t+1)+1)
        new = (2*d+1)**2*(3*(3*t//2+2)+1)
        print(f"t={t} r={top} d={d} old states={prev} new states={new}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("params", nargs="*", type=int, help="L H t X Y Z p q w")
    args = parser.parse_args()
    if not args.params:
        audit()
    elif len(args.params) != 9:
        parser.error("provide all nine parameters")
    else:
        sets = list(spans(*args.params))
        if not sets:
            print("empty")
        else:
            print("first",min(s[0] for s in sets),"last",max(s[1] for s in sets))
            for a,b,h in sets:
                print(a,b,h)
