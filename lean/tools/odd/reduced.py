"""Independently count and export the remaining ranges from OddReduced."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from inventory import ranges, encode
from infinite import pending as previous
import ramp_data
import path_data
import short_data

HERE = Path(__file__).parent
CUTS = [64, 507, 380, 3262, 1799402, 37475205]
SAMPLE = [*range(13, 1025), *(x for b in CUTS[3:] for x in (b-1, b))]


def pending(r):
    low = [t for t, b in enumerate(CUTS, 4) if 16 <= r < b]
    high = [t for t, bool_ in enumerate([
        13 <= r <= 50 or r == 52, 13 <= r <= 31 or 35 <= r <= 38,
        13 <= r <= 21 or r == 23, 13 <= r <= 17], 10) if bool_]
    return low + high


def run_node():
    js = (HERE / "explorar-v4.html").read_text().split('<script id="logic">')[1].split('</script>')[0]
    test = """
const RANKS = JSON.parse(process.argv[1]);
for(const r of RANKS){
  let row = [];
  for(let t=1;t<=420;t++) row.push(verdict(BigInt(r),BigInt(t)));
  console.log(JSON.stringify(row));
}
for(const [a,b,c] of [[10n**30n,9n,"true"],[10n**30n,10n,"false"],[22n,10n**30n,"false"]]){
  if(verdict(a,b)!==c) throw new Error("large input");
}
"""
    ranks = list(range(2, 13)) + SAMPLE
    out = subprocess.check_output(["node", "-e", js+test, json.dumps(ranks)], text=True)
    limits = [0, 0, 420, 21, 16, 14, 14, 13, 11, 11, 11, 11, 11]
    for r, line in zip(ranks, out.splitlines(), strict=True):
        left = pending(r)
        limit = limits[r] if r <= 12 else 9
        expected = ["pending" if t in left else
                    "true" if t <= limit and not (t == 10 and r in (10, 11)) else "false"
                    for t in range(1, 421)]
        assert json.loads(line) == expected, r
    print("Offline viewer checked on", len(ranks)*420, "queries and three large inputs.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="ExportReduced.lean output")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--node", action="store_true")
    parser.add_argument("--show", nargs=2, type=int, metavar=("R", "T"))
    args = parser.parse_args()
    tables = [(m, m.load()) for m in (ramp_data, path_data, short_data)]
    if args.show:
        r, t = args.show
        for m, rows in tables:
            if t in rows.get(r, {}):
                print(json.dumps(m.decode(r, t, rows[r][t])))
                return
        parser.error("no new period at the requested pair")
    if args.node:
        run_node()
    if args.lean:
        lines = [json.loads(row) for row in args.lean.read_text().splitlines()]
        assert lines == [[r, pending(r)] for r in SAMPLE]
        print("Matched all", len(lines), "rows exported by Lean.")
    groups = []
    counts = Counter()
    removed = 0
    for r in SAMPLE:
        old = previous(r)
        new = pending(r)
        if r < 1024:
            data = [t for _, rows in tables for t in rows.get(r, {})]
            assert sorted(data) == sorted(set(old)-set(new)), r
            assert set(new) <= set(old)
            removed += len(data)
        if not groups or new != groups[-1][2]:
            groups.append([r, r, new])
        else:
            groups[-1][1] = r
    assert removed == 45020
    print("Exactly", removed, "new negative pairs relative to the v3 inventory.")
    table = [["r_min", "r_max_inclusive", "count_per_r", "unevaluated_t_inclusive"]]
    start = 13
    for a, b, ts in groups:
        assert a == start
        for t in ts:
            counts[t] += b-a+1
        table.append([a, b if a != CUTS[-1] else "infinity", len(ts), ranges(ts)])
        start = b+1
    assert groups[-1] == [CUTS[-1], CUTS[-1], []]
    assert [counts[t] for t in range(4, 14)] == [
        48, 491, 364, 3246, 1799386, 37475189, 39, 23, 10, 5]
    assert sum(counts.values()) == 39278801
    print("Counts by multiplier", dict(sorted(counts.items())))
    print(len(groups), "intervals,", sum(counts.values()), "unevaluated pairs.")
    path = HERE / "reduced.csv"
    if args.write:
        path.write_text(encode(table))
    elif path.read_text() != encode(table):
        raise SystemExit("reduced.csv differs from the recomputed inventory")


if __name__ == "__main__":
    main()
