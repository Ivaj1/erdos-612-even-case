"""Integer recheck and Lean export of the sparse price obstructions.
Uses only the stored nonnegative multipliers. No LP solver is needed.
Values at the vertices are scaled by their allowed radii."""
import argparse,csv,math
from collections import defaultdict
from pathlib import Path
here=Path(__file__).resolve().parent
out=here.parents[3]/'out/odd-v24'
def check(t,K,A,B,sc,sh,rows):
    T=(12 if t==8 else 14)*K
    S=16*sc*K
    net=defaultdict(int)
    def price(r,x,z,coeff):
        C=sc*r-sh
        i,u=divmod(sc*K*x,C);j,v=divmod(sc*K*z,C)
        if i+j>=T:return
        def put(a,b,w):
            if a==b:return
            a,b,sgn=(a,b,1) if a>b else (b,a,-1)
            h=2*max(0,T-a-b)
            if t==9:h=min(h,max(0,27*K-2*a-b))
            net[a*(T+1)+b]+=sgn*coeff*w*h
        if u+v<=C:
            put(i,j,C-u-v);put(i+1,j,u);put(i,j+1,v)
        else:
            put(i,j+1,C-u);put(i+1,j,C-v);put(i+1,j+1,u+v-C)
    def ok(x,z):
        if t==8:return 2*(x+z)<d
        return x+z+9<14*r and x+2*z<d and 2*x+z<d
    rhs=0
    for r,x,z,p,q,w,m in rows:
        L=z+p-q;R=x+w-q;d=t*(3*r-1);y=d+q-x-z
        assert A<=r<=B and min(p,q,w,L,x,y,z,R,m)>0
        assert x*q+y*p<=2*r*p*q and z*q+y*w<=2*r*w*q and ok(x,L) and ok(R,z)
        def contact(X,Y,Z,P,Q,W):
            n=(Y-1)//Q+1; k=2*r-n
            return k>=0 and Y+max(0,X-k*P)+max(0,Z-k*W)<=n*Q
        assert r>=2 and max(L,x,y,z,R)<=2*d
        assert contact(L,x,y,d+L+x,p,q) and contact(x,y,z,p,q,w) and contact(y,z,R,q,w,d+R+z)
        price(r,x,L,-m*r);price(r,R,z,m*r)
        rhs+=m*S*(r*(p+q+w-3*t)+t-q)
    loss=sum(map(abs,net.values()))
    if -rhs<=loss:raise ValueError((t,K,A,B,loss,rhs))
    return len(net),loss,rhs

def render():
    header="""import Odd.JumpDual
/-! Exact obstructions for the specified moving meshes only.
Generated from tools/odd/jump/weights.csv by obstruction.py. -/
namespace E612.Odd.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 8000
"""
    body=[]
    certificates={}
    with (here/'weights.csv').open() as f:
        reader=csv.reader(f)
        next(reader)
        for row in reader:
            v=list(map(int,row));certificates.setdefault(tuple(v[:6]),[]).append(v[6:])
    for key,rows in certificates.items():
        t,K,A,B,sc,sh=key
        n,loss,rhs=check(*key,rows)
        print(*key,len(rows),n,loss,rhs)
        name=f't{t}k{K}r{A}'
        params='⟨'+','.join(map(str,key))+'⟩'
        body.append(f'def {name} : List Step := [\n'+',\n'.join(
            '  ⟨'+','.join(map(str,r))+'⟩' for r in rows)+']\n')
        body.append(f'theorem no_{name} : ¬ ∃ H, Fits {params} H := by\n  exact impossible {name} (by decide +kernel)\n')
    return header+'\n'+'\n'.join(body)+'\nend E612.Odd.Jump\n'
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args()
    target=here.parents[2]/'Odd/JumpWitness.lean'
    value=render()
    if args.record:target.write_text(value)
    if target.read_text()!=value:raise ValueError('Lean witness mismatch')
