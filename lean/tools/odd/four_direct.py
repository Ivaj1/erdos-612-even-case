"""Regenerate the finite t=4 tables below the reduced-shift chart."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import tables

ROOT=Path(__file__).resolve().parents[2]
CAPS=[13,13,13,14,14,15,15,15,16,16,16,17,17,17,18,18,19,19,19,19,19,20,21,21]
STOPS=[16,25,31,36,40]


def generate():
    with tempfile.TemporaryDirectory() as tmp:
        src=(ROOT/'tools/odd/generate.cpp').read_text()
        code=Path(tmp)/'gen.cpp'
        code.write_text(src.replace('r > 12','r > 39'))
        exe=Path(tmp)/'gen'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',code,'-o',exe],check=True)
        for lo,hi in zip(STOPS,STOPS[1:]):
            block=[]
            for r in range(lo,hi):
                tables.CAPS[r]=[None,CAPS[r-16]]
                text=tables.generate(exe,r).decode()
                if block:
                    text=text[text.index('noncomputable def'):]
                else:
                    text=text.replace('import Odd.Load','import Odd.FourLoad\nimport Odd.DirectCheck')
                    text=text.replace('tools/odd/tables.py','tools/odd/four_direct.py')
                text=text.replace('oddCertificate%', 'fourCertificate%')
                tag=f'{r}_4'
                for fn in ['Checked','row']:
                    text=text.replace(f'table{tag}.{fn}',f'Table.Four.{fn} table{tag}')
                statement=f'''theorem direct{r} : Claim {r} (4*(3*{r}-1)) :=
  Table.Four.via_table (by decide) (by decide) checked{tag} rfl rfl rfl
'''
                block.append(text.replace('end E612.Odd\n',statement))
            block.append('end E612.Odd\n')
            yield ROOT/'Odd'/f'FourDirect{lo}.lean','\n'.join(block)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    for path,text in generate():
        if a.check:
            if path.read_text()!=text:
                raise SystemExit(f'Mismatch in {path.name}')
            print(f'Checked {path.name}')
        else:
            path.write_text(text)
