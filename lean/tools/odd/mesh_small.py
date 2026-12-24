"""Generate exact tables for ranks 13 through 15 in the third update."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import tables

ROOT = Path(__file__).resolve().parents[2]

CAPS = {13: [14,18,21,24,29,34], 14: [14,18,22,26,31,34], 15: [14,18,23,27,31,35]}


def generate():
    with tempfile.TemporaryDirectory() as tmp:
        src = (ROOT / 'tools/odd/generate.cpp').read_text()
        code = Path(tmp) / 'gen.cpp'
        code.write_text(src.replace('r > 12', 'r > 15'))
        exe = Path(tmp) / 'gen'
        subprocess.run([os.environ.get('CXX','g++'), '-O3', '-std=c++17',code,'-o',exe],check=True)
        for r, caps in CAPS.items():
            tables.CAPS[r] = [None,*caps]
            text = tables.generate(exe, r).decode().replace('import Odd.Load','import Odd.Load\nimport Odd.Thirty')
            text = text.replace('tools/odd/tables.py','tools/odd/mesh_small.py')
            for t in range(4,10):
                tag = f'{r}_{t}'
                text = text.replace(f'table{tag}.Checked',f'Table.Thirty.Checked table{tag}')
                statement = f'''theorem mesh{tag} : Claim {r} ({t}*(3*{r}-1)) :=
  Table.Thirty.via_table (by decide) (by decide) checked{tag} rfl rfl rfl

'''
                text = text.replace('end E612.Odd',statement+'end E612.Odd')
            yield ROOT/'Odd'/f'MeshSmall{r}.lean',text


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
