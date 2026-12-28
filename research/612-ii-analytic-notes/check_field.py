"""Check the fixed triangular potential for t=9 with integer arithmetic.
No solver or word data are used. See the accompanying proof for the reduction.
"""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys

def ray(p,q,w,H):
    h=2*q-27
    a,b=q-w,q-p
    # A strict enlargement of p(B+h) - b A >= 0 in normalized coordinates.
    shift=1+max(0,p*(2*h+9-p)+max(0,-b*(p+a)))
    return (-b*H,(2*p-q)*H,p*h*H+shift)

def controls(H):
    for m in range(-11,15):
        for q in range(7,26+m):
            if q==7 or q==8: continue
            if m<{9:8,10:4,11:2,12:1,13:1}.get(q,-11):continue
            for p in range(1,27+m-q):
                w=27+m-q-p
                a,b=q-w,q-p
                c=H*m-max(0,q-9)
                if H*(min(-19*a,49*a)+min(-19*b,49*b))+100*c>=0:
                    continue
                f=ray(p,q,w,H)
                a1,b1,c1=ray(w,q,p,H)
                g=(b1-a1,b1,c1)
                # mirror in the physical coordinates A = D + B, B
                assert g[0]==w*H and g[1]==(2*w-q)*H
                yield (a*H,b*H,c,f,g,p,q,w)

def meets(T,f,g):
    u=[a*f[0]+b*f[1]+t*f[2] for a,b,t,_ in T]
    if max(u)<=0:return False
    v=[a*g[0]+b*g[1]+t*g[2] for a,b,t,_ in T]
    if max(v)<=0:return False
    for i in range(3):
        if u[i]>=0 and v[i]>0:return True
        if u[i]>0:
            for j in range(3):
                if u[j]<0 and u[i]*v[j]>u[j]*v[i]:return True
    return False

def solve(T,scale):
    (x,y,t,u),(X,Y,T1,v),(a,b,d,w)=T
    r,s,k=Y*d-b*T1,b*t-y*d,y*T1-Y*t
    det=x*r+X*s+a*k
    assert det>0
    P=u*t*r+v*T1*s+w*d*k
    Q=u*t*(T1*a-d*X)+v*T1*(d*x-t*a)+w*d*(t*X-T1*x)
    return P,P-Q,scale*det

def boundary(E,V):
    sides=[[],[],[],[]]
    for (i,j),c in E.items():
        assert c==1
        if (j,i) in E:continue
        x,y,t,v=V[i]
        a,b,d,w=V[j]
        if y==b==0:s,l,h=0,Fraction(x,t),Fraction(a,d)
        elif 2*x+3*y==27*t and 2*a+3*b==27*d:s,l,h=1,Fraction(y,t),Fraction(b,d)
        elif x+2*y==14*t and a+2*b==14*d:s,l,h=2,Fraction(y,t),Fraction(b,d)
        else:
            assert x==a==0
            s,l,h=3,Fraction(-y,t),Fraction(-b,d)
        assert l<h
        sides[s].append((l,h))
    for side,begin,end in zip(sides,[0,0,1,-7],[Fraction(27,2),1,7,0]):
        for l,h in sorted(side):
            assert l==begin
            begin=h
        assert begin==end

def check(path):
    data=json.loads(Path(path).read_text())
    V=data["points"]
    triangles=data["triangles"]
    n=data["rank"]
    S=data["scale"]
    assert type(S)==type(n)==int and S>0 and n>=500
    assert len({(Fraction(x,t),Fraction(y,t)) for x,y,t,_ in V})==len(V)
    for x,y,t,v in V:
        assert all(type(j)==int for j in [x,y,t,v])
        assert t>0 and min(x,y,v)>=0
        assert x or not v
        assert 6*t*v<=S*(14*t-x-2*y)
        assert 12*t*v<=S*(27*t-2*x-3*y)
    E=Counter()
    H=n-2
    C=list(controls(H))
    checks=0
    for j,(i,k,l) in enumerate(triangles):
        assert all(type(m)==int and 0<=m<len(V) for m in [i,k,l])
        T=[V[i],V[k],V[l]]
        E.update([(i,k),(k,l),(l,i)])
        A,B,U=solve(T,S)
        assert -19*U<=100*A<=49*U and -19*U<=100*B<=49*U,(j,float(A/U),float(B/U))
        for a,b,c,f,g,p,q,w in C:
            if A*a+B*b+U*c<0:
                checks+=1
                assert not meets(T,f,g),(j,p,q,w,T)
    assert len({i for e in E for i in e})==len(V)
    assert len(V)-len({tuple(sorted(e)) for e in E})+len(triangles)==1
    boundary(E,V)
    print("OK",n,"vertices",len(V),"triangles",len(triangles),
          "controls",len(C),"separations",checks)
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("compact700.json"))
