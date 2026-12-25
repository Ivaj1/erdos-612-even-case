"""Generate one Lean certificate per multiplier using the relaxed pair test."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import tables

ROOT = Path(__file__).resolve().parents[2]
CAPS = {6: 25, 7: 30, 8: 36, 9: 41}


def generate(multipliers):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'pair'
        subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++17', '-DCERTIFICATE',
                        ROOT/'tools/odd/pair_scan.cpp','-o',exe],check=True)
        for t in multipliers:
            tables.CAPS[18] = [None]*(t-3)+[CAPS[t]]
            text = tables.generate(exe, 18).decode().replace('import Odd.Load','import Odd.FourLoad\nimport Odd.DirectCheck')
            text = text.replace('tools/odd/tables.py','tools/odd/eighteen.py')
            tag = f'18_{t}'
            text = text.replace(f'table{tag}.Checked',f'Table.Four.Checked table{tag}')
            text = text.replace('oddCertificate%', 'fourCertificate%')
            text = text.replace(f'table{tag}.row',f'Table.Four.row table{tag}')
            statement = f'''theorem rank18_{t} : Claim 18 ({t}*(3*18-1)) :=
  Table.Four.via_table (by decide) (by decide) checked{tag} rfl rfl rfl

'''
            text = text.replace('end E612.Odd',statement+'end E612.Odd')
            yield ROOT/'Odd'/f'EighteenT{t}.lean',text


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    p.add_argument('--t', type=int, nargs='+', default=list(CAPS))
    a = p.parse_args()
    for path, text in generate(a.t):
        if a.check:
            if path.read_text()!=text:
                raise SystemExit(f'Mismatch in {path.name}')
            print(f'Checked {path.name}')
        else:
            path.write_text(text)
