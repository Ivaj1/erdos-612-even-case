"""Regenerate the smaller collection of variable-cap paths."""
import argparse
import json
from pulse_data import HERE, ODD
from ramp_data import join, tree
from path_data import decode


def load():
    rows = {r: {} for r in range(13, 70)}
    for line in (HERE / "short_paths.txt").read_text().splitlines():
        a, b, z = line.split()
        r, t = int(a), int(b)
        assert 10 <= t <= 18 and t not in rows[r]
        rows[r][t] = int(z, 16)
    return rows


def source(rows):
    mask = [(r, sum(1 << t for t in row)) for r, row in rows.items()]
    lines = ["""import Odd.PathCode

namespace E612.Odd.Short
open PathCode
set_option maxHeartbeats 180000000
set_option maxRecDepth 64000
set_option Elab.async false
""", f"def masks (x : Nat) : Nat :=\n  {tree(mask)}\n"]
    terms = []
    for r, row in rows.items():
        bank = tree(sorted(row.items()))
        param = "x" if len(row) > 1 else "_x"
        lines.append(f"private def bank{r} ({param} : Nat) : Nat :=\n  {bank}\n")
        lines.append(f"private theorem ok{r} : Segment {r} (masks {r}) 10 419 :=\n"
                     f"  interval {r} (masks {r}) 10 409 bank{r} (by decide +kernel)\n")
        terms.append(f"(one (mask:=masks) (r:={r}) ok{r})")
    lines.append(f"theorem full : BandSet masks 13 70 :=\n  {join(terms)}\n")
    return "\n".join(lines) + "\nend E612.Odd.Short\n"


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", nargs=2, type=int, metavar=("R", "T"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = load()
    if args.show:
        r, t = args.show
        if r not in rows or t not in rows[r]:
            parser.error("no entry in this collection")
        print(json.dumps(decode(r, t, rows[r][t])))
        return
    n = layers = 0
    for r, row in rows.items():
        for t, z in row.items():
            n += 1
            layers += len(decode(r, t, z)["size"])
    content = source(rows)
    path = ODD / "Short.lean"
    if args.check:
        assert content == path.read_text(), path
    else:
        path.write_text(content)
    print(n, "periods,", layers, "layers")


if __name__ == "__main__":
    main()
