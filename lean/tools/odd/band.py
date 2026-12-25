"""Produce or compare the rank band certificates."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import tables

ROOT = Path(__file__).resolve().parents[2]
CASES = [(30,6,34,19,30),(28,7,35,19,22)]


def generate():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'dilate'
        for s,t,cap,lo,hi in CASES:
            subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++17',
                        f'-DLOWER={lo}', f'-DUPPER={hi}', ROOT/'tools/odd/band.cpp','-o',exe],check=True)
            tables.CAPS[s] = [None]*(t-3)+[cap]
            text = tables.generate(exe,s).decode()
            text = text.replace('import Odd.Load','import Odd.DilateLoad\nimport Odd.Band')
            text = text.replace('tools/odd/tables.py','tools/odd/band.py')
            tag = f'{s}_{t}'
            text = text.replace(f'table{tag}.Checked',f'Table.Band.Checked table{tag} {lo} {hi}')
            text = text.replace(f'table{tag}.row',f'Table.Band.row table{tag} {lo} {hi}')
            yield ROOT/'Odd'/f'BandT{t}.lean',text


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    a = p.parse_args()
    for path, text in generate():
        if a.check:
            if path.read_text()!=text:
                raise SystemExit(f'Mismatch in {path.name}')
            print(f'Checked {path.name}')
        else:
            path.write_text(text)
