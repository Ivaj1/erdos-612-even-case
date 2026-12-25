"""Regenerate the three direct positive tables for t=11."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import tables

ROOT = Path(__file__).resolve().parents[2]
CAPS = {13: 42,14: 43,15: 46}


def generate():
    with tempfile.TemporaryDirectory() as tmp:
        src = (ROOT / 'tools/odd/generate.cpp').read_text()
        code = Path(tmp) / 'gen.cpp'
        code.write_text(src.replace('r > 12', 'r > 15'))
        exe = Path(tmp) / 'gen'
        subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++17',code,'-o',exe],check=True)
        for r, cap in CAPS.items():
            tables.CAPS[r] = [None]*8+[cap]
            text = tables.generate(exe, r).decode().replace('import Odd.Load','import Odd.Load\nimport Odd.Larger')
            text = text.replace('tools/odd/tables.py','tools/odd/exceptional.py')
            tag = f'{r}_11'
            text = text.replace(f'table{tag}.Checked',f'Table.Larger.Checked table{tag}')
            statement = f'''theorem exceptional{r} : Claim {r} (11*(3*{r}-1)) :=
  Table.Larger.via_table (by decide) (by decide) checked{tag} rfl rfl rfl

'''
            text = text.replace('end E612.Odd',statement+'end E612.Odd')
            yield ROOT/'Odd'/f'Exceptional{r}.lean',text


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
