"""Stress the strict two-flank lemma on a relaxation, without building cycles."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def least(r, p, x, y, a):
    # Search directly in integers by both inequalities, including raw < 0.
    def allowed(q):
        return p+x-y < 2*q and a*p+x*q <= 2*r*p*q
    lo, hi = 0, max(p+x+1, a*p)
    assert not allowed(lo) and allowed(hi)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if allowed(mid):
            hi = mid
        else:
            lo = mid
    assert hi == max((p+x-y)//2+1, -((-a*p)//(2*r*p-x)))
    return hi


def check(r, t):
    d = (3*r-1)*t
    counts = Counter()
    for p in range(1, 2*t-1):
        for w in range(1, min(p, 2*t-1-p)+1):
            b = 2*t-p-w
            # Swap the two orientations if necessary to have p >= w.
            for x in range(1, 2*r*p):
                top = min((2*r*p-x)*w//p, d+w-x-1)
                for y in range(1, top+1):
                    A, B = d+p-x-y, d+w-x-y
                    q = least(r, p, x, y, A)
                    s = least(r, w, y, x, B)
                    assert q+s >= 2*t+1
                    left = 2*q-(p+x-y)-t
                    right = 2*s-(w+y-x)-t
                    assert left+right-b == 2*(q+s-2*t) >= 2
                    u, v = [min(b, max(0, e-1)) for e in (left, right)]
                    h, k = b+u-v, b+v-u
                    assert h+k == 2*b and 0 <= h <= 2*u and 0 <= k <= 2*v
                    assert not h or h+2 <= 2*left
                    assert not k or k+2 <= 2*right
                    counts["pairs"] += 1
                    counts["one"] += int(b == 1)
                    counts["negative raw"] += int(p+x-y < 0 or w+y-x < 0)
                    counts["tight"] += int(q+s == 2*t+1)
    return counts


for subset in [[(r, t) for r in range(2, 8) for t in range(1, r+1)],
               [(12, 10)], [(16, 9)]]:
    total = sum((check(r, t) for r, t in subset), Counter())
    print("Ranks and multipliers", subset[0], "..", subset[-1], "tuples", total["pairs"],
          "unit debt", total["one"], "negative raw", total["negative raw"],
          "sum exactly 2t+1", total["tight"], flush=True)
