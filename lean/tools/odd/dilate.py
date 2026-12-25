"""Produce or compare the factored dilation certificates."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import tables

ROOT = Path(__file__).resolve().parents[2]
CASES = [(20,5,20),(39,5,30)]


def generate():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'dilate'
        subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++17',
                        ROOT/'tools/odd/dilate.cpp','-o',exe],check=True)
        for s,t,cap in CASES:
            tables.CAPS[s] = [None]*(t-3)+[cap]
            text = tables.generate(exe,s).decode()
            text = text.replace('import Odd.Load','import Odd.DilateLoad\nimport Odd.Dilate')
            text = text.replace('tools/odd/tables.py','tools/odd/dilate.py')
            tag = f'{s}_{t}'
            text = text.replace(f'table{tag}.Checked',f'Table.Dilate.Checked table{tag}')
            text = text.replace(f'table{tag}.row',f'Table.Dilate.row table{tag}')
            yield ROOT/'Odd'/f'DilateS{s}T{t}.lean',text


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
