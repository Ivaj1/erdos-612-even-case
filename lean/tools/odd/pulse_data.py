"""Reproduce the proof blocks for the two expanded charts.

Python 3.10+ and a C++17 compiler suffice. The numerical search is not used.
Run from lean/ and pass --check to compare without writing any sources.
"""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ODD = HERE.parents[1] / "Odd"
N = 2848
HEADER = """
namespace E612.Odd.Pulse.TT
open E612.Odd.Adaptive (loop anchors)
set_option maxHeartbeats 230000000
set_option maxRecDepth 32000
set_option Elab.async false
"""


def load_points(points, labels):
    rows = [[None] * ((N - i) // 2 + 1) for i in range(N // 3 + 1)]
    leaves = {}
    root, n, d, m, t, q, e = map(int, next(points).split())
    assert (root, n, d) == (178, N, 65536)
    for row, words in zip(points, labels, strict=True):
        i, j, k, s, a, b, c = map(int, row.split())
        h = N // (i + j + k + 1 + s)
        # Interpolate just the sorted sector. The reflection centre in
        # AdaptiveCore is 7,000,000 so these values fit in 23 bits.
        for x in range(h + 1):
            for y in range(h + 1):
                z = (1 + s) * h - x - y
                if not 0 <= z <= h:
                    continue
                u, v, w = i * h + x, j * h + y, k * h + z
                if u > v or v > w:
                    continue
                raw = ((h - x) * a + (h - y) * b + (h - z) * c) if s else x * a + y * b + z * c
                val = 7000000 + raw // h
                assert raw % h == 0 and 0 <= val < 2**23
                assert rows[u][v] in (None, val)
                rows[u][v] = val
        A, B, C, *g = map(int, words.split())
        assert len(g) == 105 and all(0 <= v < 2**20 for v in g)
        key = (i * h, j * h, k * h, s, h)
        # The low bit is zero at a leaf. It is followed by three 17-bit
        # slopes and three vectors of 35 labels each, in 24-bit lanes.
        leaves[key] = ((A + B * 2**17 + C * 2**34) << 1) + sum(
            v << (52 + 24 * m) for m, v in enumerate(g)
        )
    vertices = []
    for i, row in enumerate(rows):
        assert all(v is not None for v in row[i:])
        vertices.append(sum(v << (24 * m) for m, v in enumerate(row[i:])))
    assert len(leaves) == m
    return vertices, leaves, (t, q, e)


def subtree(leaves, i, j, k, s, h, above=None):
    """Return the packed subtree, bit length and number of checked leaves."""
    if i > j or j > k:
        return 0, 0, 0
    if above is None:
        above = leaves.get((i, j, k, s, h))
    if above is not None and (h == 1 or i < j < k):
        return above, 2572, 1
    # Subdivide through ties even if the data already have a valid parent
    # witness. This permits checking the boundary vertices one at a time.
    assert h > 1
    d = h // 2
    a, b = (1 - s) * d, s * d
    x, dx, cx = subtree(leaves, i + a, j + b, k + b, s, d, above)
    y, dy, cy = subtree(leaves, i + b, j + a, k + b, s, d, above)
    z, dz, cz = subtree(leaves, i + b, j + b, k + a, s, d, above)
    w, dw, cw = subtree(leaves, i + b, j + b, k + b, 1 - s, d, above)
    py, pz, pw = 64 + dx, 64 + dx + dy, 64 + dx + dy + dz
    assert pw + dw < 2**21
    header = 1 + (py << 1) + (pz << 22) + (pw << 43)
    return header + (x << 64) + (y << py) + (z << pz) + (w << pw), pw + dw, cx + cy + cz + cw


def roots_of(leaves):
    roots = []
    for i in range(60):
        row = []
        for m in range(178 - 3 * i):
            j, s = i + m // 2, m % 2
            row.append(subtree(leaves, i * 16, j * 16, (177 - i - j - s) * 16, s, 16))
        roots.append(row)
    print(sum(map(len, roots)), "roots and", sum(x[2] for r in roots for x in r), "checked leaves.")
    return roots


def num(v):
    # Avoid quadratic conversion of long literal numerals by the Lean parser.
    if v.bit_length() <= 5600:
        return hex(v)
    h = (v.bit_length() // 8) * 4
    return "(" + num(v & ((1 << h) - 1)) + " + (" + num(v >> h) + " <<< " + str(h) + "))"


def tree(lo, hi, values):
    if lo + 1 == hi:
        return values[lo]
    mid = (lo + hi) // 2
    return f"(if x < {mid} then {tree(lo, mid, values)} else {tree(mid, hi, values)})"


def fn(values):
    if len(values) == 1:
        return "(fun _ : Nat => " + values[0] + ")"
    return "(fun x : Nat => " + tree(0, len(values), values) + ")"


def generate(vertices, roots, spec):
    t, q, e = spec
    vals = (
        f"def cfg : Spec := ⟨{t}, {q}, {e}⟩\n" + "def vals : Nat → Nat := fun i => (" + fn([num(v) for v in vertices]) + ") i <<< (24*i)\n"
    )
    yield (
        "PulseTTVertices",
        "import Odd.PulseCore\n"
        + HEADER
        + vals
        + """
theorem anchored : loop (anchors vals) 950 = true := by decide +kernel
end E612.Odd.Pulse.TT
""",
    )
    parts, count, modules, rows = [], 0, [], []

    def chunk():
        module = f"PulseTTPart{len(modules)}"
        modules.append(module)
        source = (
            "import Odd.PulseTTVertices\n"
            + HEADER
            + "\n".join(parts)
            + "\nend E612.Odd.Pulse.TT\n"
        )
        return module, source

    for i, row in enumerate(roots):
        start, proof = 0, []
        while start < len(row):
            end, amount = start, 0
            while end < len(row) and amount + row[end][2] <= 300 and end - start < 25:
                amount += row[end][2]
                end += 1
            assert end > start
            name = f"tiles_{i}_{start}"
            bank = fn([num(x[0]) for x in row[start:end]])
            parts.append(
                f"theorem {name} : Span cfg vals {i} {start} {end} :=\n"
                f"  part cfg vals {i} {start} {end - start} {bank} (by decide +kernel)\n"
            )
            count += amount
            if count >= 1950:
                yield chunk()
                parts, count = [], 0
            start = end
            proof.append(name)
        p = proof[0]
        for nxt in proof[1:]:
            p = f"(join {p} {nxt})"
        rows.append(f"theorem slopeRow{i} : Span cfg vals {i} 0 {len(row)} := {p}\n")
    if parts:
        yield chunk()
    p = "(empty cfg vals)"
    for i in range(len(roots)):
        p = f"(append {p} slopeRow{i})"
    imports = "".join(f"import Odd.{m}\n" for m in modules)
    yield (
        "PulseTTTable",
        imports
        + HEADER
        + "\n".join(rows)
        + f"""
theorem allRows : Rows cfg vals 60 := {p}
end E612.Odd.Pulse.TT
""",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("t", type=int, choices=(8, 9))
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "verify"
        subprocess.run(
            [os.environ.get("CXX", "g++"), "-O3", "-std=c++17", HERE / "pulse.cpp", "-o", exe],
            check=True,
        )
        with (HERE / f"pulse{args.t}.txt").open() as points:
            subprocess.run([exe], stdin=points, check=True)
            points.seek(0)
            with tempfile.TemporaryFile(mode="w+") as labels:
                subprocess.run([exe, "--labels"], stdin=points, stdout=labels, check=True)
                points.seek(0)
                labels.seek(0)
                vertices, leaves, spec = load_points(points, labels)
    assert spec[0] == args.t
    for name, source in generate(vertices, roots_of(leaves), spec):
        name = name.replace("TT", f"T{args.t}")
        source = source.replace("TT", f"T{args.t}")
        path = ODD / f"{name}.lean"
        if args.check:
            if path.read_text() != source:
                raise SystemExit(f"Certificate mismatch in {name}")
            print(f"Checked {name}")
        elif not path.exists() or path.read_text() != source:
            path.write_text(source)


if __name__ == "__main__":
    main()
