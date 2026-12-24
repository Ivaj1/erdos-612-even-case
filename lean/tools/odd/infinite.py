"""Recompute the explicit inventory for OddInfinite and compare it with Lean."""
import argparse
import collections
import json
from pathlib import Path
from inventory import encode, ranges
from strokes import inventory

SEVEN = 3262
EIGHT = 22746249319417
NINE = 553313207425537


def extra(r, t):
    return ((13 <= r <= 15 and 4 <= t <= 9) or (r >= 380 and t == 6)
            or (r >= SEVEN and t == 7) or (r >= EIGHT and t == 8)
            or (r >= NINE and t == 9))


def pending(r):
    return [t for t in inventory(r) if not extra(r, t)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="ExportInfinite.lean output")
    parser.add_argument("--write", action="store_true", help="Regenerate pending.csv")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    sample = [*range(13, 1025), SEVEN-1, SEVEN, EIGHT-1, EIGHT, NINE-1, NINE]
    by_rank = {r: pending(r) for r in sample}
    if args.lean:
        lines = [json.loads(row) for row in args.lean.read_text().splitlines()]
        assert lines == [[r, by_rank[r]] for r in sample]
        print("Matched", len(lines), "lists exported by Lean.")
    assert by_rank[1024] == by_rank[SEVEN-1] == [7, 8, 9]
    assert by_rank[SEVEN] == by_rank[EIGHT-1] == [8, 9]
    assert by_rank[EIGHT] == by_rank[NINE-1] == [9]
    assert by_rank[NINE] == []
    # Theorem medium_pending supplies the intermediate ranks and the final ray.
    groups = []
    for r, ts in by_rank.items():
        if not groups or ts != groups[-1][2]:
            groups.append([r, r, ts])
        else:
            groups[-1][1] = r
    rows = [["r_min", "r_max_inclusive", "count_per_r", "unevaluated_t_inclusive"]]
    counts = collections.Counter()
    start = 13
    for a, b, ts in groups:
        assert start == a and ts == sorted(set(ts))
        assert set(ts) & {9} == ({9} if 16 <= a < NINE else set())
        for t in ts:
            counts[t] += b-a+1
        rows.append([a, b if a != NINE else "infinity", len(ts), ranges(ts)])
        start = b+1
    assert [counts[t] for t in range(4,10)] == [48, 491, 364, SEVEN-16, EIGHT-16, NINE-16]
    assert sum(c for t,c in counts.items() if t >= 10) == 45097
    print(len(groups), "rank intervals. Final interval begins at", NINE)
    assert sum(counts.values()) == 576059456794168
    print("No unbounded columns.")
    print("Pending entries", sum(counts.values()), "including", [counts[t] for t in range(4,10)],
          "for t = 4, 5, 6, 7, 8, 9 respectively and 45097 for t >= 10.")
    path = Path(__file__).with_name("pending.csv")
    if args.write:
        path.write_text(encode(rows))
    elif path.read_text() != encode(rows):
        raise SystemExit("pending.csv differs from the recomputed inventory")


if __name__ == "__main__":
    main()
