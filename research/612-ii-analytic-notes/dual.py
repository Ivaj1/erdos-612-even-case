"""Independent check of the triangle slopes via separating multipliers.
The mesh and numerical tests use only integers and rational numbers.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from math import lcm

def labels(n):
    H=n-2
    for q in range(9,40):
        for p in range(1,41-q):
            for w in range(1,42-p-q):
                m=p+q+w-27
                if m<({9:8,10:4,11:2,12:1,13:1}.get(q,-11)):continue
                if m>14:continue
                a=q-w
                b=q-p
                left=p*(4*q-45-p)
                right=w*(4*q-45-w)
                c=1+max(0,left,left-b*(p+a))
                d=1+max(0,right,right-a*(w+b))
                yield a,b,H*m-max(q-9,0),p,w,H*p*(2*q-27)+c,H*w*(2*q-27)+d

def separated(F,G):
    if max(F)<=0 or max(G)<=0:return True
    u,v=1,0
    for x,y in zip(F,G):
        if x>0:
            if y>=0:return False
            if x*u+y*v>0:u,v=-y,x
    return all(u*x+v*y<=0 for x,y in zip(F,G))

def audit():
    data=json.loads(Path(__file__).with_name("compact700.json").read_text())
    n=data["rank"]
    assert n==700
    H=n-2
    T=data["triangles"]
    S=data["scale"]
    P=data["points"]
    V=[(Q(x+y,z),Q(y,z),Q(v,S)) for x,y,z,v in P]
    assert len(V)==150 and len(T)==274
    for x,y,v in V:
        assert 0<=y<=x and 0<=v
        assert 6*v+x+y<=14 and 12*v+2*x+y<=27
        assert x>y or v==0
    area=Q(0)
    tests=list(labels(n))
    count=0
    for i,j,k in T:
        x,y,v=V[i]
        a,b,h=V[j]
        c,d,g=V[k]
        det=(a-x)*(d-y)-(b-y)*(c-x)
        assert det>0
        area+=det
        dx=((h-v)*(d-y)-(g-v)*(b-y))/det
        dy=((a-x)*(g-v)-(c-x)*(h-v))/det
        assert Q(-19,100)<=dx<=Q(49,100)
        assert Q(-49,100)<=dy<=Q(19,100)
        M=lcm(dx.denominator,dy.denominator)
        X,Y=int(H*M*dx),int(H*M*dy)
        patch=[(P[s][0]+P[s][1],P[s][1],P[s][2]) for s in (i,j,k)]
        for a,b,c,p,w,h,g in tests:
            if a*X-b*Y+c*M>=0:continue
            F=[H*(p*y-b*x)+h*t for x,y,t in patch]
            G=[H*(w*x-a*y)+g*t for x,y,t in patch]
            assert separated(F,G),(i,j,k,p,a+w,w)
            count+=1
    assert area==Q(195,2)
    print("Dual audit",len(tests),"labels,",count,"separations, double area",area)
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    audit()
