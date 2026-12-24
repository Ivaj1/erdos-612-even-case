"""Reconstruct and audit periodic counterexamples, or regenerate Lean sources."""
import argparse
import json
from pathlib import Path

from pulse_data import HERE, ODD, num

HEADER = """
namespace E612.Odd.Ramp
set_option maxHeartbeats 180000000
set_option maxRecDepth 64000
set_option Elab.async false

"""
END = "\nend E612.Odd.Ramp\n"


def load():
    rows = {r: {} for r in range(13, 1024)}
    for line in (HERE / "ramps.txt").read_text().splitlines():
        a, b, z = line.split()
        r, t = int(a), int(b)
        assert 10 <= t < 419 and t not in rows[r]
        rows[r][t] = int(z, 16)
    return rows


def decode(r, t, z):
    def read(width):
        nonlocal z
        val = z % (1 << width)
        z >>= width
        return val

    s, x, v, q, n, m = map(read, (10, 20, 10, 10, 11, 12))
    d = (3*r-1)*t
    assert r >= 2 and t >= 1 and 1 <= s <= r and 1 <= x and 2*x <= d
    assert m >= 1 and q >= 1 and d <= s+(2*r-2)*q
    assert d+1 <= (2*r-s)*q+s+x
    tiles = []
    a, c = x, s
    for _ in range(n):
        i, j = read(10), read(10)
        b = d+v-a-(c+j)
        tiles.extend(((a, v-j), (b, v), (c+j, v-i)))
        assert a <= r*(v-j) and c+j <= r*(v-i)
        a, c = a-i, c+j
    assert a == s and c == x and z == 0
    for _ in range(m):
        tiles.extend(((s, 1), (d+1-s-c, q), (c+q-1, q)))
        c += q-1
    assert c+s <= d and c <= (2*r-s)*q and d+1 <= c+s+x
    tiles.append((s, 1))
    # Directly check the entire cyclic word, including both joins.
    size, cap = zip(*tiles)
    groups = [(w+h-1)//h for w, h in tiles]
    assert groups[0] <= 2*r-2 and groups[-1] <= 2*r-2
    for j, (w, h) in enumerate(tiles):
        assert 1 <= h <= w
        assert groups[j-1]+groups[j] <= 2*r
        assert size[j-1]+w+size[(j+1) % len(tiles)] >= d+h
    gap = r*t*len(tiles)-sum(size)
    assert gap >= 1 and sum(size) == n*(d+v)+m*(d+q)+s
    return dict(r=r, t=t, d=d, gap=gap, size=size, cap=cap, groups=groups)


def tree(values):
    if not values:
        return "0"
    if len(values) == 1:
        return num(values[0][1])
    i = len(values)//2
    return f"(if x < {values[i][0]} then {tree(values[:i])} else {tree(values[i:])})"


def join(terms):
    if len(terms) == 1:
        return terms[0]
    i = len(terms)//2
    return f"(glue {join(terms[:i])} {join(terms[i:])})"


def sources(rows):
    mask = [(r, sum(1 << t for t in row)) for r, row in rows.items()]
    yield "RampMasks", ("import Odd.Ramp\n" + HEADER +
                        f"def masks (x : Nat) : Nat :=\n  {tree(mask)}\n" + END)
    parts = []
    lines, terms, cost = [], [], 0
    start = 13
    for r, row in rows.items():
        bank = tree(sorted(row.items()))
        param = "x" if len(row) > 1 else "_x"
        lines.append(f"private def bank{r} ({param} : Nat) : Nat :=\n  {bank}\n")
        lines.append(f"private theorem ok{r} : Segment {r} (masks {r}) 10 419 :=\n"
                     f"  interval {r} (masks {r}) 10 409 bank{r} (by decide +kernel)\n")
        terms.append(f"(one (mask:=masks) (r:={r}) ok{r})")
        cost += sum((v >> 50) % 2048 for v in row.values())
        if cost >= 30000 or len(terms) >= 100 or r == 1023:
            p = len(parts)
            lines.append(f"theorem part{p} : BandSet masks {start} {r+1} :=\n  {join(terms)}\n")
            yield f"RampPart{p}", "import Odd.RampMasks\n" + HEADER + "\n".join(lines) + END
            parts.append(f"part{p}")
            start, lines, terms, cost = r+1, [], [], 0
    imports = "".join(f"import Odd.RampPart{i}\n" for i in range(len(parts)))
    yield "RampTable", (imports + HEADER + "theorem full : BandSet masks 13 1024 :=\n  " +
                        join(parts) + "\n" + END)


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
    count = layers = 0
    for r, row in rows.items():
        for t, z in row.items():
            count += 1
            layers += len(decode(r, t, z)["size"])
    names = set()
    for name, content in sources(rows):
        names.add(name)
        path = ODD / (name+".lean")
        if args.check:
            assert content == path.read_text(), path
        else:
            path.write_text(content)
    assert {p.stem for p in ODD.glob("RampPart*.lean")} == names - {"RampTable", "RampMasks"}
    print(count, "periods,", layers, "layers,", len(names)-2, "proof blocks")


if __name__ == "__main__":
    main()
