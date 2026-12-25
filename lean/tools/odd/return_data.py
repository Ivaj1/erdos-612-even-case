"""Generate the entry/exit certificates and the kernel proofs for their interiors."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from mesh_data import generate, HERE, ROOT

# t -> cap, minimum rank, shift, exterior charge, long step, pieces
DATA = {5:(18,40,4,3900,7,2),6:(24,81,7,10062,9,4),7:(26,279,7,11200,19,5)}


def source(t):
    cap,rank,h,x,step,parts=DATA[t]
    if t == 5:
        n,_,_,d,l,verts,*_=json.loads((HERE/'grid91.json').read_text())
    else:
        fields=list(map(int,(HERE/f'packed{t}.txt').read_text().split()))
        _,n,_,_,d,l,*verts=fields
    inp=' '.join(map(str,[t,n,cap,rank,d,l]+verts))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'return'
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',HERE/'return.cpp','-o',exe],check=True)
        text=subprocess.check_output([exe,str(h),str(x),str(step)],input=inp,text=True)
    for name,s in generate(text,parts,True,0):
        name=name.replace('WindowT','ReturnT')
        s=s.replace('WindowT','ReturnT').replace('tools/odd/mesh_data.py','tools/odd/return_data.py')
        s=s.replace(f' from packed{t}.txt','')
        s=s.replace(f',{rank},{3*(cap-t-2)+1}⟩',f',{rank},{h}⟩')
        if name.endswith('Table'):
            s=s.split('theorem tail')[0]+f'end E612.Odd.ReturnT{t}\n'
        yield ROOT/'Odd'/f'{name}.lean',s


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--t',type=int,nargs='+',default=list(DATA))
    args=p.parse_args()
    for t in args.t:
        for path,text in source(t):
            if args.check:
                if path.read_text()!=text:
                    raise SystemExit(f'Mismatch in {path.name}')
                print(f'Checked {path.name}')
            else:
                path.write_text(text)
