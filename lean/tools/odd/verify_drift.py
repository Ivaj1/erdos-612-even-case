"""Recompute cyclic edge conditions, totals and the v10 inventory from source."""
import csv
import re
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O to enable checks.")

base = Path(__file__).resolve().parents[2]
source = (base / "Odd/DilateLoops.lean").read_text()
for t, pair in enumerate([
    [(121, -4, -69), (139, 0, 42)],
    [(121, -7, -81), (130, 10, 225)],
    [(115, -11, -90), (160, -11, 141)],
    [(127, -18, -75), (160, -19, 159)],
], 6):
    for tag, expected in zip(["low", "high"], pair):
        name = tag + str(t)
        text = source.split("def " + name + " :")[1].split("theorem")[0]
        loop = [tuple(map(int, s)) for s in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", text)]
        d = m = 0
        for (x, y, u), (v, z, w) in zip(loop, loop[1:] + loop[:1]):
            assert y == v and min(x, y, z, u, w) > 0
            assert (x+u-1)//u + (y+w-1)//w <= 72
            assert y <= 72*w and x*w + y*u < 72*u*w + max(u, w)
            assert min(w, t) <= x+y+z - 106*t - w <= max(w, t)
            d += w-t
            m += x+y+z - 108*t
        assert (len(loop), d, m) == expected
        print(name, len(loop), d, m)

text = (base / "Odd/WindowFixed.lean").read_text().split("def data")[1].split("def b ")[0]
states = [tuple(map(int, s)) for s in re.findall(r"\((\d+),(\d+)\)", text)]
assert len(states) == 434
d = m = 0
errors = []
by_cap = defaultdict(int)
for i, (x, u) in enumerate(states):
    y, w = states[(i+1) % 434]
    z, _ = states[(i+2) % 434]
    assert min(x, u) > 0 and x*w+y*u < 54*u*w+max(u, w)
    delta, motion = w-9, x+y+z-729
    error = 18*motion - 27*delta
    assert abs(error) < 18
    errors.append(error)
    d += delta
    m += motion
    by_cap[w] += error
assert (d, m, sum(errors)) == (-2, -3, 0)
assert abs(errors[15]+errors[18]) == 18
assert by_cap[14] == -369
print("Fixed loop", len(states), d, m, "error sum", sum(errors),
      "two-step error at 15", errors[15]+errors[18], "error at cap 14", by_cap[14])

with (base.parent / "out/odd-v10/pending.csv").open() as f:
    rows = list(csv.reader(f))
assert rows.pop(0) == ["t", "r_min", "r_max", "count"]
assert [tuple(map(int, row)) for row in rows] == [
    (t, 19, hi, hi-18) for t, hi in enumerate([80, 278, 462871, 6443718], 6)]
count = sum(int(row[-1]) for row in rows)
assert count == 6906875 and 6907252 - count == 377
print(count, "pending pairs in four intervals")

# Compare the closed formula with all offsets in small cases, including
# zero remainders, coincident breakpoints and both orders of the cuts.

cases = 0
for r in range(1, 15):
    for s in range(0, 18):
        for x in range(0, 16):
            for y in range(0, 16):
                p, i = divmod(s*x, r)
                q, j = divmod(s*(x+y), r)
                a, b = r-i, r-j
                short = Counter()
                for k, l, weight in [(0, 0, min(a, b)), (1, 0, max(0, b-a)),
                                     (0, 1, max(0, a-b)), (1, 1, r-max(a, b))]:
                    if weight:
                        short[p+k, q+l-p-k] += weight
                full = Counter()
                for theta in range(r):
                    v, rho = divmod(theta+s*x, r)
                    full[v, (rho+s*y)//r] += 1
                assert full == short and len(short) <= 3
                cases += 1
print(cases, "exact offset distributions checked against the triangle formula")
