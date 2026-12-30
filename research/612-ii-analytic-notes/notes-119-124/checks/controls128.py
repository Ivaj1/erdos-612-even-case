"""Exact arithmetic for Note CXXI. No search or optimization is used."""
from fractions import Fraction as F

templates = [
    dict(a=6, r=57, base=41, slope=-6,
         t=[[15,19,1],[14,20,1],[12,20,2],[10,21,2],[9,21,3],[8,21,4],[7,22,4],[6,23,4]], Y=[[0,0,0,1,1,0,0],[1,0,0,-3,0,1,0],[-2,0,0,3,-2,2,0],[1,-1,0,-1,1,-2,0],[0,1,-1,0,0,0,0],[1,0,1,2,0,0,1],[-1,0,0,0,0,0,-2],[0,0,0,-2,0,0,1]],
         h=[-180685,6150,3824,44020,258761,13263,89936], b=[-3597,114,71,885,5174,264,1789],
         U=[[1000,0,0,0,0,0,0],[182,1000,0,0,0,0,0],[-27,27,1000,0,0,0,0],[-157,0,0,1000,0,0,0],[-1361,0,0,1970,1000,0,0],[-192,0,0,535,278,1000,0],[-365,-27,-26,-99,26,0,1000]]),
    dict(a=7, r=58, base=-62, slope=7,
         t=[[17,23,1],[17,22,2],[14,23,3],[11,24,3],[10,24,4],[8,26,4],[8,24,6],[8,23,7]], Y=[[1,0,1,0,0,0,0],[0,-2,0,0,0,0,-1],[-1,3,1,0,0,0,-1],[1,-1,-1,0,-1,0,1],[-2,0,0,-1,1,0,0],[3,0,0,0,0,1,0],[-1,-1,-1,1,0,-3,0],[-1,1,1,0,0,2,0]],
         h=[-44682,-18188,-297702,48291,-40204,135735,-309885], b=[-918,-382,-6056,978,-835,2769,-6307],
         U=[[1000,0,0,0,0,0,0],[1228,1000,0,0,0,0,0],[675,-803,1000,0,0,0,0],[1149,-21,-372,1000,0,0,0],[1051,-21,-93,668,1000,0,0],[-577,-99,-493,118,0,1000,0],[-236,311,907,0,0,0,1000]]),
]
M=1000
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def unit(i,n):return [int(j==i) for j in range(n)]
def v(d,r,z):
    u=d['base']+d['slope']*r
    return [e+dot(row,z) for e,row in zip([u,-u]+[0]*6,d['Y'])]
def pick(d,r):
    e=[];z=[]
    for a,b,row in zip(d['h'],d['b'],d['U']):
        x=F(a+b*(r-d['r'])+dot(row,e),M)
        c=(x+F(1,2))//1
        e.append(c-x);z.append(c)
    return v(d,r,z)
def forms(d,r,n):
    a=d['a']; T=d['t']; deg=2*a*(3*r-1)
    Q=4*a-3
    D=Q-6+sum((2*q-p-w)*m for m,(p,q,w) in zip(n,T))
    G=sum((6*a-p-q-w)*m for m,(p,q,w) in zip(n,T))
    assert D+(3*a-1)*G==3*a*(r-a)-(3*a-1)*(a-6)
    x=D+a;l=a;out=[]
    for m,(p,q,w) in zip(n,T):
        assert 1<=w<=p and p+w<=q
        y=deg+p-x-l
        out.extend([m,p*r-x,y-1,2*r*p*q-q*x-p*y-(p-1)*(q-p)])
        x-=m*(q-w);l+=m*(q-p)
        y=deg+w-x-l
        out.extend([w*r-l,2*r*w*q-q*l-w*y-(w-1)*(q-w)])
    assert x==l+Q-6
    out.extend([deg+1-3*a-2*D,D+4*a-1-3*a*a,6*r-x,2*r*6*Q-Q*x-6*(deg+6-x-l)-5*(Q-6)])
    return out

def check(d):
    R=d['r']
    def keys(r,e):
        nums=[h+b*(r-R)+dot(row,e) for h,b,row in zip(d['h'],d['b'],d['U'])]
        return [M*x for x in forms(d,r,v(d,r,[F(x,M) for x in nums]))]
    origin=keys(R,[0]*7);step=keys(R+1,[0]*7)
    cols=[keys(R,unit(i,7)) for i in range(7)]
    assert len(origin)==52
    A=[x-y for x,y in zip(step,origin)]
    B=[2*(M+y)-sum(abs(col[i]-y)for col in cols)for i,y in enumerate(origin)]
    assert min(A)>=0 and min(B)>0 and all(v.denominator==1 for v in A+B)
    print('t, forms, minimum slope, minimum margin',2*d['a'],len(origin),min(A),min(B))
def word(d,r):
    a=d['a'];Q=4*a-3;P=3*a;W=P-1;deg=2*a*(3*r-1)
    n=pick(d,r);T=d['t']
    assert min(forms(d,r,n))>=0
    seq=[row for m,row in zip(n,T) for _ in range(m)]
    G=sum(6*a-p-q-w for p,q,w in seq)
    edge=seq+[[6,Q,6]]+[item[::-1] for item in seq[::-1]]
    D=sum(q-p for p,q,w in edge)
    x=D+a;l=a;out=[]
    for p,q,w in edge:
        z=l+q-p
        out.extend([x,deg+q-x-z,z])
        x,l=x+w-q,z
    assert x==a and l==a+D
    out.append(a)
    k,rem=divmod(deg+1-3*a-2*D,W)
    assert not rem and k==4*a-13+2*G>=0
    for _ in range(k):
        out.extend([deg+1-a-l,l+W,a])
        l+=W
    assert len(out)==6*sum(n)+4+3*k
    return n,out,k

def validate(w,r,t,expected):
    d=t*(3*r-1);N=len(w)
    assert N>0 and 1<=min(w)<=max(w)<=2*d
    u=[w[i-1]+w[i]+w[(i+1)%N]-d for i in range(N)]
    assert min(u)>=1
    h=[-(-x//y)for x,y in zip(w,u)]
    assert max(h)<=2*r
    for i in range(N):
        tax=sum(max(0,w[j]-(2*r-h[i])*u[j])for j in (i-1,(i+1)%N))
        assert w[i]+tax<=h[i]*u[i]
    assert sum(w)==r*t*N-expected
    return sum(h[i]+h[i-1]==2*r+1 for i in range(N))

for d in templates:
    check(d)
    for r in [d['r'],d['r']+1,103,500,1000]:
        n,W,k=word(d,r)
        t=2*d['a']
        c=validate(W,r,t,1)
        for factor in (2,3,7):
            assert validate([factor*x for x in W],r,factor*t,factor)==c
        print('r, t, counts, bridges, length, critical pairs',r,t,n,k,len(W),c)
