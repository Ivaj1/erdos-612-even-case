"""Recompute 155 exploratory pair tests. The output is outside the Lean proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = HERE.parents[2]/"out/odd-v8/pair-scan.csv"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    inputs = [(r, t, t+(4*r+2)//3+15) for t in range(5, 10)
              for r in range(17, 76 if t == 9 else 41)]
    inputs.sort(reverse=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'scan'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17',
                        HERE/'pair_scan.cpp', '-o', exe], check=True)

        def scan(data):
            r, t, cap = data
            line = subprocess.check_output([exe, *map(str, data)], text=True)
            if not line.startswith(f'{r},{t},{cap},'):
                raise RuntimeError(data)
            return t, r, line

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = sorted(pool.map(scan, inputs))
    result = ('r,t,U,peak,iterations,visits,checks\n' + ''.join(line for _, _, line in rows))
    if args.check:
        if EXPECTED.read_text() != result:
            raise SystemExit("Scan differs from stored CSV")
        print(len(rows), "external scans reproduced.")
    else:
        print(result, end='')


if __name__ == '__main__':
    main()
