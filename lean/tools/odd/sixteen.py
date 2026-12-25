"""Generate the five remaining tables at the first rank beyond the exceptions."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import tables

ROOT = Path(__file__).resolve().parents[2]
CAPS = {5: 18, 6: 23, 7: 28, 8: 32, 9: 38}


def generate():
    with tempfile.TemporaryDirectory() as tmp:
        src = (ROOT / 'tools/odd/generate.cpp').read_text()
        code = Path(tmp) / 'gen.cpp'
        code.write_text(src.replace('r > 12', 'r > 16'))
        exe = Path(tmp) / 'gen'
        subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++17',code,'-o',exe],check=True)
        for t, cap in CAPS.items():
            tables.CAPS[16] = [None]*(t-3)+[cap]
            text = tables.generate(exe, 16).decode().replace('import Odd.Load','import Odd.FourLoad\nimport Odd.DirectCheck')
            text = text.replace('tools/odd/tables.py','tools/odd/sixteen.py')
            tag = f'16_{t}'
            text = text.replace(f'table{tag}.Checked',f'Table.Four.Checked table{tag}')
            text = text.replace('oddCertificate%', 'fourCertificate%')
            text = text.replace(f'table{tag}.row',f'Table.Four.row table{tag}')
            statement = f'''theorem rank16_{t} : Claim 16 ({t}*(3*16-1)) :=
  Table.Four.via_table (by decide) (by decide) checked{tag} rfl rfl rfl

'''
            text = text.replace('end E612.Odd',statement+'end E612.Odd')
            yield ROOT/'Odd'/f'SixteenT{t}.lean',text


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
