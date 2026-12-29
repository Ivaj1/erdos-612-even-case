"""Enumerate high tiles by (width, excess), and test the two zero-debt projections."""
from collections import Counter

if not __debug__:
    raise SystemExit("Use Python without -O.")


def heights(r, t):
    d = t*(3*r-1)
    assert d < 4*r*r
    cap = (3*t+1)//2
    gains = Counter()
    # A high center has 1 <= p < x/r. Use the width domain directly,
    # independent of the ceiling used in the termination estimate.
    for x in range(1, 2*d+1):
        for p in range(1, (x-1)//r+1):
            k = (x-1)//p+1
            outer_sum = d+p-x
            if k > 2*r or not 2 <= outer_sum <= 4*d:
                continue
            if k == 2*r and k*p-x < outer_sum:
                continue
            # Width pairs with positive parts <= 2d. When k=2r both outer
            # widths must fit in the slack; their sum is already fixed.
            a0 = max(1, outer_sum-2*d)
            a1 = min(2*d, outer_sum-1)
            assert a0 <= a1 and p <= (d-3)//(r-1)
            higher = p+1
            while r*higher < x:
                higher += 1
            assert higher == (x-1)//r+1
            assert 1 <= outer_sum-a1 <= outer_sum-a0+higher-p <= 2*d
            assert 1 <= higher-p <= cap
            gains[higher-p] += a1-a0+1
    print("r,t", r, t, "high triples with a tile", sum(gains.values()),
          "max increase", max(gains), "cap", cap)
    return max(gains)


def projection(r, t, by_q, expected):
    d = t*(3*r-1)
    x = d-1
    missing = steps = 0
    total = 1-r*t
    for q, n in by_q:
        for _ in range(n):
            y = d+q-1-x
            after = d-y
            # The local segment has exteriors (d-x, 1). Closing the last
            # extra 1 interchanges (d-1, 1) and (1, d-1).
            assert (d-x)+1+x-d == 1 and x+y+1-d == q
            assert 1 <= q <= x < d and 1 <= y < d
            assert max(x, y) <= (2*r-1)*q and (y <= r*q or x+y <= 2*r*q)
            assert after == x-q+1
            steps += 1
            total += 1+x+y-3*r*t
            missing += x+y > 2*r*q
            x = after
    assert x == 1 and (steps, -total, missing) == expected
    print("r,t", r, t, "steps, shortfall, failed edges", steps, -total, missing)


if __name__ == "__main__":
    assert heights(16, 9) == 14
    heights(17, 9)
    heights(22, 9)
    assert heights(12, 10) == 15
    heights(130, 10)
    projection(16, 9, [(14, 2), (13, 2), (12, 3), (11, 3), (10, 5),
                        (11, 1), (12, 2), (13, 1), (14, 15), (25, 1)], (35, 2, 17))
    projection(12, 10, [(16, 1), (15, 1), (14, 2), (13, 2), (12, 2), (11, 3),
                         (12, 1), (13, 1), (15, 1), (16, 12)], (26, 5, 13))
