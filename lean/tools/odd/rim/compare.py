"""Differential test on all the original ranks, against the private v14 table."""
from pathlib import Path
import json

root = Path(__file__).resolve().parents[4] / 'out'
before, after = root/'odd-v14', root/'odd-v15'

if not __debug__:
    raise SystemExit("Run without -O to keep checks enabled.")


def bits(folder, plane):
    text = (folder/f'{plane}.bits').read_bytes()
    assert len(text) == 863360
    return int.from_bytes(text, 'little')


def interval(column, left, right):
    return ((1 << (right-left+1))-1) << (column+left-19)


def check():
    old = json.loads((before/'catalog.json').read_text())
    new = json.loads((after/'catalog.json').read_text())
    assert old['columns'] == new['columns']
    assert old['total'] == new['total'] == 6906875
    assert (before/'certificates.csv').read_bytes() == (after/'certificates.csv').read_bytes()
    change = interval(322,11433,14060) | interval(463175,99981,103275)
    assert change.bit_count() == 5923
    for plane in ('known', 'positive', 'kernel'):
        a = bits(before, plane)
        b = bits(after, plane)
        assert (a & change) == 0
        assert (a ^ b) == change
        print(plane, a.bit_count(), '->', b.bit_count(), 'all changes at the two new intervals')
    print('The C11 manifest is identical to v14.')


if __name__ == '__main__':
    check()
