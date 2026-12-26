"""Generate the shared lattice from the tracked v18 search. Run from lean/."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
OUTPUT=HERE.parents[2]/'.lake/slab'
PLANS=[(193,195)]

def data(a,b,folder):
    grid=(HERE.parent/'strip/grid.cpp').read_text()
    src=folder/'grid.cpp'
    src.write_text(grid.split('int main(')[0]+(HERE/'emit.cpp').read_text())
    exe=src.with_suffix('')
    sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',src,'-o',exe],check=True)
    return sp.run([exe,str(a),str(b)],stdout=sp.PIPE,check=True).stdout

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    OUTPUT.mkdir(exist_ok=True,parents=True)
    records=[]
    for a,b in PLANS:
        path=OUTPUT/f'{a}-{b}.grid'
        if args.check or not path.is_file():
            with tempfile.TemporaryDirectory() as td:
                raw=data(a,b,Path(td))
            if path.is_file():
                if raw!=path.read_bytes():raise ValueError('different price array')
            else:
                with path.open('xb') as f:f.write(raw)
        raw=path.read_bytes()
        if len(raw)!=3*(14*b)**2:raise ValueError('length')
        records.append(f'{hashlib.sha256(raw).hexdigest()}  {path.name}\n')
        print(path.name,len(raw),records[-1].split()[0])
    checks=HERE/'inputs.sha256'
    if args.record:checks.write_text(''.join(records))
    if checks.read_text()!=''.join(records):raise ValueError('unexpected grid digest')

if __name__=='__main__':main()
