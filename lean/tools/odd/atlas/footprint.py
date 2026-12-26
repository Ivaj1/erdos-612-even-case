"""Measure outstanding finite witnesses. Run from lean/ with Python 3.10+.

With --sample, read 'grid 193 195 --emit' on stdin and compute exact
difference counts. This experiment is independent of the graph proof.
"""
import argparse
import csv
from pathlib import Path
import sys
from query import DATA, index, spans


def compare():
    old = DATA.parent/'odd-v18'
    for name in ['positive.bits', 'known.bits', 'certificates.csv', 'blocks.csv']:
        assert (DATA/name).read_bytes() == (old/name).read_bytes()
    before, after = (int.from_bytes((folder/'kernel.bits').read_bytes(), 'little')
                     for folder in (old, DATA))
    delta = 0
    for t, lo, hi, label in spans():
        if label in {'Short', 'Credit7', 'Cross', 'Strip'}:
            delta |= ((1 << (hi-lo+1))-1) << index(lo, t)
    assert before & delta == 0 and before | delta == after
    assert (before.bit_count(), delta.bit_count(), after.bit_count()) == (6795205, 110003, 6905208)
    print('v18 and v19 have identical answer bits, known bits and external manifests.')
    print('Kernel positions', before.bit_count(), '+', delta.bit_count(), '=', after.bit_count())


def measure():
    with (DATA/'certificates.csv').open() as f:
        rows = {(int(a['r']), int(a['t'])): a for a in csv.DictReader(f)}
    total = checks = count = peak = 0
    for t, lo, hi, label in spans():
        if label != 'C11':
            continue
        for r in range(lo, hi+1):
            row = rows[r, t]
            u, n = int(row['U']), 3*r*t
            m = n-t+u
            size = 4*n*n+u*(m+1)*(m+2)//2
            total += size
            peak = max(peak, size)
            count += 1
            checks += int(row['checks'])
    assert count == 260
    print('Remaining C11', count, 'checks', checks, 'dense bytes', total, 'peak', peak)
    with (DATA/'blocks.csv').open() as f:
        rows = list(csv.DictReader(f))
    size = sum(int(a['cells']) for a in rows)
    checks = sum(int(a['comparisons']) for a in rows)
    print('Blocks', len(rows), 'prices', size, 'dense bytes', 4*size, 'comparisons', checks)


def sample():
    rows = cells = first = second = nonzero = 0
    for line in sys.stdin.buffer:
        row = list(map(int, line.split()))
        if not row:
            continue
        diff = [b-a for a,b in zip(row, row[1:])]
        rows += 1
        cells += len(row)
        nonzero += len(row)-row.count(0)
        first += len(diff)-diff.count(0)
        second += sum(a != b for a,b in zip(diff, diff[1:]))
    print('193..195 diagonal rows', rows, 'cells', cells, 'nonzero', nonzero,
          'nonzero first differences', first, 'nonzero second differences', second)
    assert (rows, cells, nonzero, first, second) == (5253, 3680728, 3559694, 2934066, 2744411)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sample', action='store_true')
    args = parser.parse_args()
    compare()
    measure()
    if args.sample:
        sample()
