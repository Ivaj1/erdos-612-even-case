"""Produce exact ranges of inputs reaching the general criterion. Run in lean/."""
import argparse
import csv
from io import StringIO
import json
from pathlib import Path

from strokes import inventory, PLANS, frontier, threshold


def ranges(values):
    chunks = []
    for x in values:
        if chunks and chunks[-1][1]+1 == x:
            chunks[-1][1] = x
        else:
            chunks.append([x,x])
    return " ".join(str(a) if a==b else f"{a}-{b}" for a,b in chunks)


def encode(rows):
    stream = StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    return stream.getvalue()


def files(a):
    by_rank = {r: inventory(r) for r in range(13,1025)}
    if a.lean:
        with a.lean.open() as f:
            lines = [json.loads(line) for line in f]
        assert lines == [[r,ts] for r,ts in by_rank.items()]
        print(f"Matched all {len(lines)} rows from Lean (r = 13 through 1024).")
    assert by_rank[1024] == [6,7,8,9]
    rows = [["r_min","r_max_inclusive","count_per_r","unevaluated_t_inclusive"]]
    for r, ts in by_rank.items():
        assert [t for t in ts if t < 10] == list(range(4 if r<64 else (5 if r<507 else 6), 10))
        if r >= 384:
            assert ts == ([5] if r < 507 else []) + [6,7,8,9] + ([10,11,13] if r < 1024 else [])
        if len(rows)>1 and rows[-1][3] == ranges(ts):
            rows[-1][1] = r
        else:
            rows.append([r, r, len(ts), ranges(ts)])
        # Any known negative divisor would settle the multiplier by
        # E612.Odd.multiple. There are no known negative cases below 10
        # at these ranks. Check all larger proper divisors, including
        # those omitted by the fast evaluator.
        unresolved = set(ts)
        for t in ts:
            for divisor in range(10, t//2 + 1):
                if t % divisor == 0:
                    assert divisor in unresolved, (r, t, divisor)
    print("No residual input has a proper divisor with a known negative verdict.")
    rows[-1][1] = "infinity"
    yield 'residual.csv', encode(rows)
    cols = [["t","stroke_proves_false_for_r_at_least","with_multiples_at_least","with_long_negative_at_least","count","unevaluated_r_inclusive"]]
    for t, batch in enumerate(PLANS, start=10):
        rs = [r for r,ts in by_rank.items() if t in ts]
        start = batch[0][0]
        assert 13 <= start <= 1024 and all(13<=r<threshold(t) for r in rs)
        cols.append([t,start,frontier(t),threshold(t),len(rs),ranges(rs)])
    total = sum(row[4] for row in cols[1:])
    print(f"Finite remainder at t >= 10: {total} pairs.")
    print(f"At t = 4: 51 pairs. At t = 5: 494 pairs. At each t in 6..9: every r >= 13.")
    print(f"Total finite remainder off the four infinite families: {total+51+494} pairs.")
    yield 'coverage.csv', encode(cols)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O to enable the checks.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",type=Path,help="output from lake env lean --run ExportResidual.lean")
    p.add_argument("--check",action="store_true")
    a = p.parse_args()
    for name, text in files(a):
        path = Path(__file__).with_name(name)
        if a.check:
            assert path.read_bytes() == text.encode()
            print(f"Verified {name}")
        else:
            path.write_bytes(text.encode())
