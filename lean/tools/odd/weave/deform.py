"""Reconstruct the piecewise linear surface used for the t=9 interval.
Only vertices belonging exclusively to unit triangles are moved. Changes
are specified once, for i < j < k. Odd permutations reverse the sign.
"""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'catalog'))
from vertices import export,generate,N


def moves(path):
    table={}
    for line in path.read_text().splitlines():
        i,j,d=map(int,line.split())
        if not 0<=i<j<N-i-j or (i,j) in table or d==0:
            raise ValueError('vertex index')
        table[i,j]=d
    return table


def perturb(table,xyz):
    if len(set(xyz))!=3:
        return 0
    i,j,k=sorted(xyz)
    sign=1 if (xyz.index(i)+1)%3==xyz.index(j) else -1
    return sign*table.get((i,j),0)


def surface(tmp,changes,path,lean_file=None,write=False):
    table=moves(changes)
    def adjust(xyz):
        return perturb(table,xyz)
    chart=tmp/'altered'
    with (HERE.parent/'joint9.txt').open() as source,chart.open('w') as out:
        out.write(next(source))
        for row in source:
            x,y,z,s,*v=map(int,row.split())
            h=N//(x+y+z+1+s)
            if h==1:
                for k in range(3):
                    b=[x+s,y+s,z+s]
                    b[k]+=1-2*s
                    v[k]+=adjust(b)
            print(x,y,z,s,*v,file=out)
    export(9,path)
    with path.open('rb') as f:
        vals=[int.from_bytes(f.read(3*((N-i)//2+1-i)),'little') for i in range(N//3+1)]
        if f.read(1):
            raise ValueError('long vertex table')
    for (i,j),v in table.items():
        shift=24*(j-i)
        changed=((vals[i]>>shift)%2**24)+v
        if not 0<=changed<2**23:
            raise ValueError('height')
        vals[i]+=v<<shift
    with path.open('wb') as f:
        for i,v in enumerate(vals):
            f.write(v.to_bytes(3*((N-i)//2+1-i),'little'))
    if lean_file:
        _,source=next(generate(vals,[],(9,37000,14000000)))
        source=source.replace("import Odd.PulseCore","import Odd.WeaveLower").replace(
            "E612.Odd.Pulse.TT","E612.Odd.Weave.Rated.U9")
        source=''.join(line for line in source.splitlines(True) if not line.startswith('def cfg : Spec'))
        if write:
            lean_file.write_text(source)
        elif lean_file.read_text()!=source:
            raise ValueError('changed vertex table differs from Lean')
    return chart
