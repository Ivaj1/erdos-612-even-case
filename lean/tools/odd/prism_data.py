"""Reproduce the proof blocks for the two two-sided transfer bounds.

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
from pulse_data import load_points, roots_of, generate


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
            [os.environ.get("CXX", "g++"), "-O3", "-std=c++17", HERE / "prism.cpp", "-o", exe],
            check=True,
        )
        with (HERE / f"joint{args.t}.txt").open() as points:
            with tempfile.TemporaryFile(mode="w+") as labels:
                subprocess.run([exe, "--labels"], stdin=points, stdout=labels, check=True)
                points.seek(0)
                labels.seek(0)
                vertices, leaves, spec = load_points(points, labels)
    assert spec[0] == args.t
    for name, source in generate(vertices, roots_of(leaves), spec):
        name = name.replace("Pulse", "Prism").replace("TT", f"T{args.t}")
        source = source.replace("Pulse", "Prism").replace("TT", f"T{args.t}")
        if name.endswith("Vertices"):
            source = f"""import Odd.PrismCore
import Odd.JointT{args.t}Vertices

namespace E612.Odd.Prism.T{args.t}
abbrev cfg := Joint.T{args.t}.cfg
abbrev vals := Joint.T{args.t}.vals
end E612.Odd.Prism.T{args.t}
"""
        path = ODD / f"{name}.lean"
        if args.check:
            if path.read_text() != source:
                raise SystemExit(f"Certificate mismatch in {name}")
            print(f"Checked {name}")
        elif not path.exists() or path.read_text() != source:
            path.write_text(source)


if __name__ == "__main__":
    main()
