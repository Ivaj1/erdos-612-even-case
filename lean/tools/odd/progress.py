"""Check the v5 inventory, coloured periods and optional offline calculator."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from inventory import ranges, encode
from reduced import pending as previous
from ribbons import check

HERE = Path(__file__).resolve().parent
CUTS = [128,140,757,948168,12633107]
SAMPLE = [*range(13,1025), *(x for b in CUTS[3:] for x in (b-1,b))]


def pending(r):
    return [t for t,b in enumerate(CUTS,5) if 17 <= r < b]


def periods():
    seen = {}
    for line in (HERE/"ribbons.txt").read_text().splitlines():
        r,t,n,*values = map(int,line.split())
        check(r,t,n,values)
        assert (r,t) not in seen
        seen[r,t] = values
    return seen


def run_node():
    js = (HERE / "explorar-v5.html").read_text().split('<script id="logic">')[1].split('</script>')[0]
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
                    "true" if (t <= limit and not (t == 10 and r in (10, 11))) or (t==11 and 13<=r<=15) else "false"
                    for t in range(1, 421)]
        assert json.loads(line) == expected, r
    print("Offline viewer checked on", len(ranks)*420, "queries and three large inputs.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="ExportProgress.lean output")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--node", action="store_true")
    parser.add_argument("--show", nargs=2, type=int, metavar=("R", "T"))
    args = parser.parse_args()
    codes = periods()
    exceptions = {(13,11), (14,11), (15,11)}
    old_high = {(r,t) for r in range(13,53) for t in previous(r) if t >= 10}
    assert set(codes) == old_high-exceptions
    assert len(codes)==74 and len(old_high)==77
    print("Checked all 74 coloured periods and the three exceptional indices.")
    if args.show:
        r,t=args.show
        if (r,t) not in codes:
            parser.error("the pair is not in the v5 coloured period file")
        out=[]
        for j,v in enumerate(codes[r,t]):
            u,b=divmod(v,4096)
            row=[max(0,min(u,b-i*u)) for i in range(2*r)]
            out.append(row if j%2==0 else row[::-1])
        print(json.dumps(dict(r=r,t=t,d=t*(3*r-1),period=len(out),classes=out)))
        return
    if args.node:
        run_node()
    if args.lean:
        lines = [json.loads(row) for row in args.lean.read_text().splitlines()]
        assert lines == [[r, pending(r)] for r in SAMPLE]
        print("Matched all", len(lines), "rows exported by Lean.")
    groups = []
    counts = Counter()
    for r in SAMPLE:
        new=pending(r)
        assert set(new)<=set(previous(r))
        if not groups or new != groups[-1][2]:
            groups.append([r, r, new])
        else:
            groups[-1][1] = r
    table = [["r_min", "r_max_inclusive", "count_per_r", "unevaluated_t_inclusive"]]
    start = 13
    for a, b, ts in groups:
        assert a == start
        for t in ts:
            counts[t] += b-a+1
        table.append([a, b if a != CUTS[-1] else "infinity", len(ts), ranges(ts)])
        start = b+1
    assert groups[-1] == [CUTS[-1], CUTS[-1], []]
    assert [counts[t] for t in range(5,10)] == [111,123,740,948151,12633090]
    assert sum(counts.values()) == 13582215
    print("Counts by multiplier", dict(sorted(counts.items())))
    print(len(groups), "intervals,", sum(counts.values()), "unevaluated pairs.")
    html = (HERE / "explorar-v5.html").read_text()
    def digits(n):
        return format(n, ",").replace(",", " ")
    assert f"Quedan {digits(sum(counts.values()))} pares" in html
    for t, end in enumerate(CUTS, 5):
        content = "".join(f"<td>{digits(x)}</td>" for x in (t,17,end-1,end-17))
        assert f"<tr>{content}</tr>" in html
    path = HERE / "progress.csv"
    if args.write:
        path.write_text(encode(table))
    elif path.read_text() != encode(table):
        raise SystemExit("progress.csv differs from the recomputed inventory")


if __name__ == "__main__":
    main()
