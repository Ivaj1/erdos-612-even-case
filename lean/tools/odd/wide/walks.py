"""Read the exact dual data directly out of Lean. No floats, LP or imports of
Lean proof outputs. Cross-check all active ranks, reflections and cancellations."""
from collections import Counter
from pathlib import Path
from fractions import Fraction
import math,re,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'tile'))
from radial import test,radial,probes

def recover(columns, ranks):
    """Find the primitive positive integer dependence, using the walks alone."""
    n=len(columns)
    rows=[[Fraction(col[r]) for col in columns] for r in sorted(ranks)]
    assert len(rows)==n
    # In both ledgers the kernel has dimension one and its last coordinate
    # is nonzero. Fix that coordinate to 1, then solve the other n-1.
    for i in range(n-1):
        j=next(k for k in range(i,n) if rows[k][i])
        rows[i],rows[j]=rows[j],rows[i]
        pivot=rows[i][i]
        rows[i]=[x/pivot for x in rows[i]]
        for k in range(n):
            if k!=i and (a:=rows[k][i]):
                rows[k]=[x-a*y for x,y in zip(rows[k],rows[i])]
    assert not any(rows[-1])
    rational=[-row[-1] for row in rows[:-1]]+[Fraction(1)]
    unit=math.lcm(*(v.denominator for v in rational))
    answer=[int(v*unit) for v in rational]
    assert min(answer)>0 and math.gcd(*answer)==1
    return answer

def verify(t,L,H,count,length):
    text=(here.parents[2]/'Odd'/f'Radial{t}.lean').read_text()
    tokens=re.findall(r'⟨(\d+),\((\d+),(\d+)\),unpack (\d+) 0x([0-9a-f]+)⟩',text)
    if len(tokens)!=count:raise ValueError('row count')
    ledger=Counter()
    columns=[]
    weights=[]
    refs=set(probes(t,L,H))
    seen=set()
    combined=W=size=0
    used=set()
    for e,(scale,a,p,n,packed) in enumerate(tokens):
        scale,a,p,n=map(int,(scale,a,p,n))
        z=int(packed,16)
        x=y=(a-H*t,p)
        cost=total=0
        column=Counter()
        assert scale>0
        for j in range(n):
            r=(z>>18)&255
            u=((z>>5)&8191)-H*t,z&31
            z >>= 26
            assert L<=r<=H
            used.add(r)
            for b,c in [(x,u),(u,x)]:
                if not test(r,t,b[0],y[0],c[0],b[1],y[1],c[1]):
                    raise ValueError((t,e,j,r,b,y,c))
            seen.add((x,y,u))
            def skew(a,b):return radial(a,b)-radial(b,a)
            change=skew(x,y)-skew(y,u)
            ledger[r]+=scale*change
            column[r]+=change
            cost+=y[0]
            x,y=y,u
            total+=1
        assert x==y and z==0 and total==n
        columns.append(column)
        weights.append(scale)
        combined+=scale*cost
        W+=scale
        size+=n
    assert recover(columns,used)==weights
    print(f'Recovered {len(columns)} primitive positive weights from the paths over the rationals.')
    if combined>=0 or any(ledger.values()) or size!=length:raise ValueError('dual failure')
    print(f't={t} reference={H} paths={len(tokens)} steps={size} ranks={min(used)}..{max(used)} '
          f'occupied={len(used)} distinct forward triples={len(seen)} outside v25 either orientation='
          f'{sum(u not in refs and u[::-1] not in refs for u in seen)}')
    print(f'All {len(ledger)} rank coefficients vanish. Exact weighted centred mass {combined}')
    print('Weighted mean mass per path',Fraction(combined,W))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python without -O')
    verify(8,46,85,40,7151)
    verify(9,42,192,15,2028)
