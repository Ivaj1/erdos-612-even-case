"""Generate the reduced-shift charts from the older interpolation vertices."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from mesh_data import generate, HERE, ROOT

# t -> U, first rank, number of proof blocks
DATA = {4:(13,40,1),5:(18,157,2),6:(24,162,4),7:(26,995,5)}


def source(t):
    cap,rank,parts=DATA[t]
    if t <= 5:
        n,_,_,d,l,verts,*_=json.loads((HERE/f'grid{61 if t==4 else 91}.json').read_text())
    else:
        fields=list(map(int,(HERE/f'packed{t}.txt').read_text().split()))
        _,n,_,_,d,l,*verts=fields
    h=3*((cap-t+1)//2-2)+1
    inp=' '.join(map(str,[t,n,cap,rank,d,l]+verts))
    with tempfile.TemporaryDirectory() as tmp:
        cpp=Path(tmp)/'relax.cpp'
        cpp.write_text((HERE/'mesh_relax.cpp').read_text().replace(
            '3*(U-t-2)+1','3*((U-t+1)/2-2)+1'))
        exe=Path(tmp)/'relax'
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',cpp,'-o',exe],check=True)
        text=subprocess.check_output([exe],input=inp,text=True)
    for name,s in generate(text,parts,True,0):
        name=name.replace('WindowT','HalfT')
        s=s.replace('WindowT','HalfT').replace('tools/odd/mesh_data.py','tools/odd/half_data.py')
        s=s.replace(f' from packed{t}.txt','')
        s=s.replace(f',{rank},{3*(cap-t-2)+1}⟩',f',{rank},{h}⟩')
        s=s.replace('import Odd.MeshParallel','import Odd.HalfBound')
        s=s.replace('Mesh.Fast.claim','Mesh.Half.claim')
        yield ROOT/'Odd'/f'{name}.lean',s


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('t',type=int,choices=DATA)
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    for path,data in source(a.t):
        if a.check:
            if path.read_text()!=data:
                raise SystemExit(f'Mismatch in {path.name}')
            print(f'Checked {path.name}')
        else:
            path.write_text(data)
