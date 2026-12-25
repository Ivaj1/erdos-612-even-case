"""Match the exact Lean surface definition before exporting its packed rows."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pulse_data import generate, N


def export(t, path):
    rows = [[None]*((N-i)//2+1) for i in range(N//3+1)]
    with (HERE.parent / f'joint{t}.txt').open() as f:
        root, n, den, m, t0, q, e = map(int,next(f).split())
        if (root,n,den,t0)!=(178,N,65536,t):
            raise ValueError("surface parameters")
        for line in f:
            i,j,k,s,a,b,c = map(int,line.split())
            h = N//(i+j+k+1+s)
            for x in range(h+1):
                for y in range(h+1):
                    z=(s+1)*h-x-y
                    if not 0<=z<=h:
                        continue
                    u,v,w=i*h+x,j*h+y,k*h+z
                    if not u<=v<=w:
                        continue
                    raw=((h-x)*a+(h-y)*b+(h-z)*c) if s else x*a+y*b+z*c
                    value=7000000+raw//h
                    if raw%h or not 0<=value<2**23 or rows[u][v] not in (None,value):
                        raise ValueError("interpolation")
                    rows[u][v]=value
    vertices = [sum(v<<(24*j) for j,v in enumerate(row[i:])) for i,row in enumerate(rows)]
    _,source=next(generate(vertices,[],(t,q,e)))
    source=source.replace("Pulse","Joint").replace("TT",f"T{t}")
    if source!=(HERE.parents[2]/'Odd'/f'JointT{t}Vertices.lean').read_text():
        raise ValueError("Lean surface mismatch")
    with Path(path).open('wb') as f:
        for i,v in enumerate(vertices):
            f.write(v.to_bytes(3*(len(rows[i])-i),'little'))


if __name__=='__main__':
    export(int(sys.argv[1]),sys.argv[2])
