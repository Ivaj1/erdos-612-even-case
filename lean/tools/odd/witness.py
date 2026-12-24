"""Inspect a counterexample period. No external solver or Lean build is needed.

The source of truth is OddClassification.lean. This utility reads the same
concrete block data and implements the two parameterized constructions for
inspection. Every part used in the Lean proof is separately checked in Lean.
"""
import argparse
import ast
import functools
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
LAST_TRUE = {3: 21, 4: 16, 5: 14, 6: 14, 7: 13, 8: 11, 9: 11, 10: 11, 11: 11, 12: 11}
GAPS = {(10, 10), (11, 10)}


def ceildiv(x, y):
    return (x + y - 1) // y


@functools.lru_cache(None)
def blocks(r):
    src = (ROOT / f"Odd/K{2*r+1}Negative.lean").read_text()
    gap = ROOT / f"Odd/K{2*r+1}Gap.lean"
    if gap.is_file():
        src += gap.read_text()
    arrays = {name: ast.literal_eval(raw) for name, raw in re.findall(
        r"private def (\w+) : Block :=\s*(\[.*?\])\n\n", src, re.S)}
    step = int(re.search(r"families cover all residues modulo (\d+)", src)[1])
    bases = {int(n[4:]): a for n, a in arrays.items() if n.startswith("base")}
    special = {int(n[7:]): a for n, a in arrays.items() if n.startswith("special")}
    assert len(bases) == len({t % step for t in bases}) == step
    return step, arrays["delta"], bases, special


def colored(r, t):
    step, delta, bases, special = blocks(r)
    if t in special:
        rows = special[t]
    else:
        b = next(j for j in bases if j % step == t % step and t >= j)
        m = (t-b)//step
        assert len(delta) == len(bases[b])
        rows = [[x + m*y for x, y in zip(row, inc, strict=True)]
                for row, inc in zip(bases[b], delta, strict=True)]
    return {"type": "colored", "weights": rows}


def shoulder_parameters(r, t):
    k, d, tau = 2*r, (3*r-1)*t, 2*r-1
    b, a, s = d//tau, ceildiv(d, tau), t+tau
    if s > b:
        return
    g = ceildiv(a, b+1-s)
    if g+2 > k or (k-g)*(a+b-s) < d-s:
        return
    return k, d, tau, b, a, s, g


def shoulders(r, t):
    params = shoulder_parameters(r, t)
    if not params:
        return
    k, d, tau, b, a, s, g = params
    rows = []
    for i in range(1, tau-1):
        rows.extend([(1, 1), (d-(i*d)//tau, tau-i), (((i+1)*d)//tau, i+1)])
    rows.extend([(1, 1), (a, g), (d-s, k-g), (b, g)])
    return {"type": "multipartite", "construction": "Arc", "layers": rows}


def slope_parameters(r, t):
    """Choices checked by twoSlopes and extra, in the order used in test."""
    d, k = t*(3*r-1), 2*r
    h, a, n = d//(k-2), ceildiv(t, 5), r//9

    def rounded(n, shift):
        if n <= 0 or k*8-18*n-2 <= 0:
            return (0, 0, 0, 0)
        step = (d-1)//(k-2)
        b = ceildiv(d, k*8-18*n-2)
        m = ceildiv(max(d-12*b*n, 0), step) - shift
        return (n, max(b, ceildiv(max(d-m*step, 0), 12*n)), step, m)

    def standard(n, a):
        return (n, a, h, ceildiv(max(d-12*a*n, 0), h))

    yield rounded(n+1, 1)
    yield standard(max(0, k*8*a-d-2*a)//(18*a), a)
    for off, shift in [(1, 0), (0, 1), (2, 0), (-3, 0), (-1, 0)]:
        yield rounded(n+off, shift)
    yield standard(r//18, a)
    yield standard(n, ceildiv(3*t, 14))


def fitting(r, t):
    d, k = t*(3*r-1), 2*r
    for n, a, h, m in slope_parameters(r, t):
        z = 6*a*n
        if (min(n, a, h, m) > 0 and 6*n <= k and d+2*a <= z+(k-3*n)*8*a
                and 2*z+h < d and h+1 <= z and d <= (k-2)*(h+1)
                and z+m*h < d <= 2*z+m*h and n*8*a+m*(h+1)+1 < (n+m)*t+r*t):
            return n, a, h, m


def slopes(r, t):
    params = fitting(r, t)
    if not params:
        return
    d, k = t*(3*r-1), 2*r
    n, a, h, m = params
    z = 6*a*n
    rows = []
    for i in range(n):
        rows.extend([(6*a*(n-i), 3*n), (d+2*a-z, k-3*n), (6*a*(i+1), 3*n)])
    for j in range(m):
        x = z+j*h
        rows.extend([(1, 1), (d-x, ceildiv(d-x, h+1)), (x+h, ceildiv(x+h, h+1))])
    rows.append((1, 1))
    return {"type": "multipartite", "construction": "Uniform", "layers": rows}


def check(r, t, block):
    k, d = 2*r, (3*r-1)*t
    if block["type"] == "colored":
        rows = block["weights"]
        size = list(map(sum, rows))
        n = len(rows)
        assert sum(rows[0][2:]) > 0 and sum(rows[-1][1:]) > 0
        assert sum(rows[-1]) > rows[-1][1]
        tight = False
        for i, row in enumerate(rows):
            assert len(row) == k and min(row) >= 0 and size[i] > 0
            for c, value in enumerate(row):
                if value:
                    assert size[i-1] > rows[i-1][c]
                    degree = sum(size[j] - rows[j][c] for j in (i-1, i, (i+1) % n))
                    assert degree >= d
                    tight |= (degree == d and 0 < i < n-1)
        assert tight
    else:
        size, groups = zip(*block["layers"])
        n = len(size)
        assert min(size) > 0 and min(groups) > 0 and size[0] < d
        assert groups[0]+2 <= k and groups[-1]+2 <= k
        assert size[0]+ceildiv(size[0], groups[0]) <= d+size[1]
        for i in range(n):
            assert groups[i-1]+groups[i] <= k
            assert size[i-1]+size[i]+size[(i+1) % n] >= d+ceildiv(size[i], groups[i])
    gap = r*t*n - sum(size)
    assert gap > 0
    return {"r": r, "t": t, "d": d, "period": n, "vertices_per_period": sum(size),
            "gap_per_period": gap, "cap_upper_bound": 4*d, **block}


def witness(r, t):
    if r == 2 or (t <= LAST_TRUE.get(r, 2) and (r, t) not in GAPS):
        return {"r": r, "t": t, "result": "true"}
    if r in LAST_TRUE:
        data = colored(r, t)
    else:
        data = shoulders(r, t) or slopes(r, t)
    if data:
        return {"result": "false", **check(r, t, data)}
    return {"r": r, "t": t, "result": "unevaluated", "criterion": "E612.Odd.relax"}


def summary(r, t):
    """Give counts at arbitrary rank without expanding a long period."""
    if r <= 12 or t <= 2 or needs_search(r, t):
        result = witness(r, t)
        return {k: v for k, v in result.items() if k not in ("layers", "weights")}
    d = (3*r-1)*t
    params = shoulder_parameters(r, t)
    if params:
        construction = "Arc"
        length = 3*(2*r-3)+4
        mass = r*t*length-1
    else:
        construction = "Uniform"
        n, a, h, m = fitting(r, t)
        length = 3*(n+m)+1
        mass = n*(d+8*a)+m*(d+h+1)+1
    gap = r*t*length-mass
    assert gap > 0
    return {"result": "false", "r": r, "t": t, "d": d, "period": length,
            "vertices_per_period": mass, "gap_per_period": gap, "cap_upper_bound": 4*d,
            "type": "multipartite", "construction": construction}


def needs_search(r, t):
    if r < 13 or t <= 2:
        return False
    tau = 2*r-1
    high = (419 <= t or 12*tau <= t or (39 <= r and 3*tau <= t)
            or (110 <= r and 5*tau <= 2*t) or (17010 <= r and 153 <= t))
    return not (high or shoulder_parameters(r, t) or fitting(r, t))


def inventory(r):
    return [t for t in range(3, 419) if needs_search(r, t)]


def audit():
    count = 0
    for r, top in LAST_TRUE.items():
        step, _, bases, special = blocks(r)
        for t in range(1, top+1):
            if (r, t) in GAPS:
                assert witness(r, t)["result"] == "false"
                count += 1
            else:
                assert witness(r, t)["result"] == "true"
        for t in range(top+1, max(bases)+2*step+1):
            assert witness(r, t)["result"] == "false"
            count += 1
        print(f"r={r}: {len(bases)} bases, {len(special)} individual blocks, step {step}")
    print(f"Checked {count} concrete periods including each base and increment.")
    window = 0
    for r in range(9, 180):
        tau = 2*r-1
        top = (5*tau+1)//2 if r >= 110 else 3*tau if r >= 39 else 12*tau
        for t in range(419, top):
            assert shoulders(r, t) or fitting(r, t), (r, t)
            window += 1
    print(f"Arithmetic tests passed for all {window} pairs in Window.lean.")
    for r, t in [(13, 300), (39, 231), (82, 419), (83, 422), (94, 419), (101, 422),
                 (110, 548), (179, 419), (180, 419), (256, 768), (17010, 153),
                 (33480, 201), (1000, 983)]:
        ans = witness(r, t)
        assert ans["result"] == "false"
        assert summary(r, t) == {k: v for k, v in ans.items() if k != "layers"}
        print(f"r={r} t={t}: {ans['construction']}, period {ans['period']}, "
              f"gap {ans['gap_per_period']}")
    for r in [9, 10, 12, 13, 17, 39, 83, 110, 180, 256, 17010]:
        ts = inventory(r)
        print(f"r={r}: {len(ts)} parameter pairs referred to the finite criterion.")
    print("All witness checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable arithmetic checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", nargs="?", type=int)
    parser.add_argument("t", nargs="?", type=int)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--inventory", action="store_true",
                        help="list all multipliers for r that require the general criterion")
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args()
    if args.audit:
        audit()
    elif args.inventory:
        if args.r is None or args.r < 2 or args.t is not None:
            parser.error("Supply just the rank r >= 2 with --inventory.")
        print(json.dumps({"r": args.r, "unevaluated_t": inventory(args.r)}))
    else:
        if args.r is None or args.t is None or args.r < 2 or args.t < 1:
            parser.error("Supply r >= 2 and t >= 1, or use --audit.")
        result = (summary if args.summary else witness)(args.r, args.t)
        print(json.dumps(result, indent=2))
