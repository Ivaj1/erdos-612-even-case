"""Check or regenerate proof blocks for paths with variable caps."""
import argparse
import json
from pulse_data import HERE, ODD
from ramp_data import tree, join, HEADER, END
HEADER = HEADER.replace("Ramp", "PathCode")
END = END.replace("Ramp", "PathCode")


def load():
    rows = {r: {} for r in range(13, 1024)}
    for line in (HERE / "paths.txt").read_text().splitlines():
        a, b, z = line.split()
        r, t = int(a), int(b)
        assert 10 <= t < 419 and t not in rows[r]
        rows[r][t] = int(z, 16)
    return rows


def room(k, a, u, b, v):
    return a*v+b*u+u*v <= k*u*v


def fits(k, d, a, c, u, v, w):
    b, f = d+u-a-c, c+v-u
    return (a >= u and b >= v and f >= w and c >= 0 and room(k, a, u, b, v)
            and room(k, b, v, f, w) and room(k, c, w, a, u))


def decode(r, t, z):
    def read(width=10):
        nonlocal z
        val = z % (1 << width)
        z >>= width
        return val

    s, x, u, v, w, n = map(read, (10, 20, 10, 10, 10, 12))
    d, k = (3*r-1)*t, 2*r
    assert r >= 2 and t >= 1 and 1 <= s <= r and 2*x <= d
    tiles = []
    a, c, p = x, s, 1
    for i in range(n+1):
        if i == 0:
            m = 1
        else:
            u, v, w, m = read(), read(), read(), read()
        assert min(u, v, w, p, m) >= 1
        if m == 1:
            assert a <= r*u
        else:
            assert room(k, c, p, a, u) and fits(k, d, a, c, u, v, w)
            assert fits(k, d, a+m*(w-v), c+m*(v-u), u, v, w)
        for _ in range(m):
            tiles.extend(((a, u), (d+u-a-c, v), (c+v-u, w)))
            a, c = a+w-v, c+v-u
        p = w
    assert a == s and z == 0
    tiles.append((s, 1))
    size, cap = zip(*tiles)
    groups = [(w+h-1)//h for w, h in tiles]
    assert groups[0] <= k-2 and groups[-1] <= k-2
    for j, (w, h) in enumerate(tiles):
        assert 1 <= h <= w
        assert groups[j-1]+groups[j] <= k
        assert size[j-1]+w+size[(j+1) % len(tiles)] >= d+h
    gap = r*t*len(tiles)-sum(size)
    assert gap >= 1
    return dict(r=r, t=t, d=d, gap=gap, size=size, cap=cap, groups=groups)


def sources(rows):
    mask = [(r, sum(1 << t for t in row)) for r, row in rows.items()]
    yield "PathCodeMasks", ("import Odd.PathCode\n" + HEADER +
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
        cost += sum((v >> 60) % 4096 + 1 for v in row.values())
        if cost >= 10000 or len(terms) >= 100 or r == 1023:
            p = len(parts)
            lines.append(f"theorem part{p} : BandSet masks {start} {r+1} :=\n  {join(terms)}\n")
            yield f"PathCodePart{p}", "import Odd.PathCodeMasks\n" + HEADER + "\n".join(lines) + END
            parts.append(f"part{p}")
            start, lines, terms, cost = r+1, [], [], 0
    imports = "".join(f"import Odd.PathCodePart{i}\n" for i in range(len(parts)))
    yield "PathCodeTable", (imports + HEADER + "theorem full : BandSet masks 13 1024 :=\n  " +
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
    assert {p.stem for p in ODD.glob("PathCodePart*.lean")} == names - {"PathCodeTable", "PathCodeMasks"}
    print(count, "periods,", layers, "layers,", len(names)-2, "proof blocks")


if __name__ == "__main__":
    main()
