"""Reproduce three rank assignments and scores. The kernel checks all
six-layer contacts, centred mass, orientation and the final inequalities."""
import sys,tempfile,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'jump'))
from study import build
sys.path.insert(0,str(here.parent/'port'))
from witness import profile,test

def emit(exe,t,L,J,Q,D,M,S,name):
    H=85 if t==8 else 192
    text=subprocess.check_output([exe,*map(str,[t,L,J,Q,D,9999])],text=True)
    info,runs=text.splitlines()
    initial=int(info.split()[-2])
    a,u=profile(t,initial,[(*map(int,p.split(',')),1,1) for p in runs.split()])
    n=len(a)-2
    vals=[]
    for x,y in zip(a,a[1:]):
        assert (y-x)*(2*x+y)*(2*y+x)>=0
        vals.append(min(abs(y-x),abs(2*x+y),abs(2*y+x)))
    entries=[]
    assert sum(a[1:-1])==M
    W=0
    for i in range(n):
        options=[r for r in range(L,H+1) if test(r,t,*(a[i:i+3]+u[i:i+3]))]
        slope=vals[i]-vals[i+1]
        r=max(options,key=lambda r:slope*r)
        v=(r-53)*slope
        W+=v if t==8 else min(v,0)
        entries.append(f'({r},{a[i+2]+H*t},{u[i+2]})')
    assert W==S
    first=f'({a[0]+H*t},{u[0]})'
    cells=',\n  '.join(','.join(entries[i:i+6]) for i in range(0,n,6))
    print(name,'steps',n,'mass',M,'score',W,'first',first)
    return f"""def {name} : List Port.Step := [
  {cells}]

theorem {name}_ok :
    test {H} {t} {L} {str(t==8).lower()} {first} {name} ({M}) ({S}) = true := by decide +kernel
"""
def generate():
    with tempfile.TemporaryDirectory() as tmp:
        exe=build(Path(tmp)/'ray.cpp',(here/'ray.cpp').read_text())
        entries=[emit(exe,*args) for args in [
            (8,46,85,20,300,5,1646,'upper8'),
            (8,46,85,20,450,-2,-468,'lower8'),
            (9,42,60,21,300,-7,-2049,'lower9')]]
    return """import Odd.TileTaper

/-! Generated from tools/odd/tile/rays.py. The rank at each move is
checked using the exact six-layer realization test. -/
namespace E612.Odd.Sector.Taper
set_option maxHeartbeats 21000000
set_option maxRecDepth 24000
set_option Elab.async false

"""+'\n'.join(entries)+'\nend E612.Odd.Sector.Taper\n'
if __name__=='__main__':
    s=generate()
    file=here.parents[2]/'Odd/TileSamples.lean'
    if sys.argv[1:]==['--write']:file.write_text(s)
    if file.read_text()!=s:raise ValueError(file)
