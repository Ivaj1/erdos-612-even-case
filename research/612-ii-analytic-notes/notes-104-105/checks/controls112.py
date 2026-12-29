"""Exact independent controls. Uses only the standard library and explicit examples."""
from collections import Counter

def c(a,b):return -(-a//b)
def accept(a,t,R):
 d=(3*R-1)*t;n=len(a)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1 or min(a)<1:return False
 m=[c(x,p) for x,p in zip(a,u)]
 if max(m)>2*R:return False
 for i in range(n):
    if a[i]+sum(max(0,a[j]-(2*R-m[i])*u[j]) for j in (i-1,(i+1)%n))>m[i]*u[i]:return False
 return True



def word(r,seq,H=5,t=10):
    d=t*(3*r-1);v=3*t//2-1;j=d+1-3*H
    out=[]
    for i,(_,a,b,m) in enumerate(seq):
        L=H;X=a+H
        for p,q,w in m:
            z=L+q-p;Y=d+q-X-z
            out.extend((X,Y,z))
            X,L=X+w-q,z
        assert X==H and L==H+b
        out.append(H)
        k,e=divmod(j-b-seq[(i+1)%len(seq)][1],v);assert not e and k>=0
        for _ in range(k):
            out.extend([d+1-H-L,L+v,H]);L+=v
    return out

witnesses={
    10:[[36,58,58,[[9,18,2],[8,17,4],[6,17,6],[4,17,8],[2,18,9]]],[6,64,64,[[11,17,2],[9,17,4],[7,17,5],[5,17,7],[4,17,9],[2,17,11]]]],
    11:[[18,57,57,[[10,17,2],[8,17,4],[5,18,5],[4,17,8],[2,17,10]]],[24,81,81,[[11,17,2],[9,18,3],[7,18,4],[6,17,6],[4,18,7],[3,18,9],[2,17,11]]]],
    12:[[12,97,97,[[13,16,1],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[1,16,13]]],[-12,57,57,[[12,16,2],[8,17,3],[4,20,4],[3,17,8],[2,16,12]]]],
    13:[[15,98,101,[[13,16,1],[10,18,2],[9,17,3],[7,18,4],[5,18,6],[4,18,7],[3,18,9],[2,16,12],[1,16,13]]],[24,97,97,[[13,16,1],[11,17,2],[9,17,3],[7,18,4],[6,17,6],[4,18,7],[3,17,9],[2,17,11],[1,16,13]]],[3,101,100,[[13,16,1],[12,16,2],[9,18,3],[7,18,4],[5,19,5],[4,18,7],[3,19,8],[2,16,12],[1,16,13]]]],
    14:[[24,98,98,[[13,16,1],[10,17,2],[9,17,3],[8,17,4],[5,19,5],[4,17,8],[3,17,9],[2,17,10],[1,16,13]]],[18,88,88,[[13,16,2],[10,17,2],[8,17,3],[6,18,4],[4,18,6],[3,17,8],[2,17,10],[2,16,13]]]],
    15:[[18,98,108,[[11,17,2],[11,16,2],[7,19,3],[6,18,4],[4,19,5],[3,18,7],[3,17,10],[2,16,12],[1,16,13]]],[24,122,118,[[13,16,1],[13,16,2],[10,17,2],[8,18,3],[7,18,4],[6,17,6],[5,17,7],[3,19,7],[2,18,9],[2,16,12],[1,16,13]]]],
    16:[[42,116,116,[[11,17,1],[9,18,2],[9,17,3],[8,17,4],[6,18,5],[5,18,6],[4,17,8],[3,17,9],[2,18,9],[1,17,11]]]],
}


from fractions import Fraction as F
def data(a,r,t):
    d=t*(3*r-1);n=len(a)
    u=[a[i-1]+x+a[(i+1)%n]-d for i,x in enumerate(a)]
    if min(a)<1 or max(a)>2*d or min(u)<1:return
    k=[(x+p-1)//p for x,p in zip(a,u)]
    if max(k)>2*r:return
    e=[]
    for i,x in enumerate(a):
        C=2*r-k[i]
        y,z=[a[j]-C*u[j] for j in (i-1,(i+1)%n)]
        if max(y,z,0)>k[i]*u[i]-x:return
        e.append(y+z+x-k[i]*u[i])
    return u,k,e

def audit(a,r,t):
    d=(3*r-1)*t;n=len(a)
    u,k,e=data(a,r,t)
    assert max(e)<=0 and accept(a,t,r)
    g=[F(x,p)-r for x,p in zip(a,u)];W=[max(0,x) for x in g]
    total=roof=0
    for i in range(n):
        j=lambda x:(i+x)%n
        y,p,q,h,f=[u[j(x)] for x in range(-2,3)]
        T=q-p-h;v=W[i]
        l=min(v,W[j(-2)]);w=min(v,W[j(2)])
        S=max(-g[i],0)-max(W[j(-1)],W[j(1)])
        assert S>=0
        c=2*T*v+(y-q+p)*l+(f-q+h)*w-2*q*S
        L=min(l,w);H=max(l,w)
        upper=2*T*(v-H)+(max(T,0)-1)*(H-L)-L-2*q*S
        assert c<=upper
        total+=c;roof+=upper
    assert total==2*(3*r-1)*(r*t*n-sum(a))
    last=components=positive=0;weighted=0;heights=sorted(set(map(abs,g))-{0})
    for level in heights:
        step=level-last;last=level
        hi={i for i in range(n) if g[i]>=level}
        lo={i for i in range(n) if -g[i]>=level}
        assert all((i-1)%n in lo and (i+1)%n in lo for i in hi)
        assert hi.isdisjoint(lo)
        score=sum(u[i] for i in hi)-sum(u[i] for i in lo)
        weighted+=step*score
        loose={i for i in lo if (i-1)%n not in hi and (i+1)%n not in hi}
        aggregate=-sum(u[i] for i in loose)
        starts=[i for i in hi if (i-2)%n not in hi]
        if hi and not starts:
            assert n==2*len(hi) and score<0
            continue
        for j in starts:
            seq=[u[j-1]];i=j
            while i in hi:
                seq.extend([u[i],u[(i+1)%n]])
                i=(i+2)%n
                assert len(seq)<=n+1
            b=sum(seq[1::2])-sum(seq[::2])
            aggregate+=b;components+=1
            if b>0:
                positive+=1
                m,s=divmod(len(seq)-3,6)
                assert not s and b+4*m+3<=3*t
                for x in range(m+1):
                    i=6*x
                    assert seq[i+1]-seq[i]-seq[i+2]>=b+2*m
        assert aggregate==score
    assert 2*weighted==total
    print('cycle',r,t,n,'deficit',r*t*n-sum(a),'bill/roof',total,roof,
          'open components across distinct levels',components,'positive',positive)
def chain(r,m=4):
    t=9;d=27*r-9
    y=25*r+13-47*m
    a=[2*d,r-21]
    for i in range(m+1):
        x=r+1+47*(m-i)
        z=r+1+47*i
        a.extend([x,y,z])
        if i<m:a.extend([x-22,y-1,z+25])
    a.extend([r-21,2*d])
    return a
def flagged(a,r,t):
    u,k,e=data(a,r,t)
    n=len(a);slots=[]
    for j,E in enumerate(e):
        if E<=0:continue
        c=2*r-k[j]
        assert (2*r+c)*(E+1)<=t*(3*r-1)+1 and E<=2*r-1
        if k[j]<=r:assert E<=t-2 and E<=c
        slots.append((j-2,5))
        if c<E:slots.extend([(j-2,4),(j-1,4)])
        if 2*c<E:slots.append((j-1,3))
    return [(j%n,l) for j,l in slots]

def due(n,slots):
    def step(i):
        return min([i+n+1]+[i+(s-i)%n+l for s,l in slots])
    def packed(i):
        t=i;b=0
        while True:
            t=step(t)
            if t>i+n:return b
            b+=1
    m=1+max(packed(i) for i in range(n))
    def P(i):
        s=0
        for _ in range(m):s+=i;i=step(i)
        return s
    a=[P(i+1)-P(i) for i in range(n)]
    assert min(a)>=0 and sum(a)==m*n
    assert all(sum(a[(i+j)%n] for j in range(l))>=n+1 for i,l in slots)
    h=[0]
    for x in a*(n+1):h.append(h[-1]+x)
    h=[x//(n+1) for x in h]
    b=[x-y for x,y in zip(h[1:],h)]
    assert sum(b)==m*n
    for i,l in slots:
        for k in range(n+1):
            assert sum(b[(i+k*n+j)%len(b)] for j in range(l))>=1
    return m-1,b

for r,w in witnesses.items():
    a=word(r,w)
    audit(a,r,10)
    assert not flagged(a,r,10)
    assert sum(a)-10*r*len(a)==-int(r!=12)

for m in [1,4]:
    a=chain(5000,m)
    audit(a,5000,9)
    u,k,e=data(a,5000,9)
    assert u[2:-2]==[2,24,2,1,26,1]*m+[2,24,2]
    assert all((v>5000)==(i%2==1) for i,v in enumerate(k[2:-2]))
    print('long component',len(a)-4,'gain',sum(u[3:-2:2])-sum(u[2:-2:2]))
a=[846,0,30,50,346,50,30,345,0,846]
a[1]=423+2-a[2]-a[3];a[-2]=423+21-a[-3]-a[-4]
assert data(a,16,9)[0][2:-2]==[2,3,23,3,2,21]
assert accept(a,9,16)
print('six-layer tie',a)

examples=[
(16,9,[846,361,61,3,361,71,361,3,61,361,846]),
(12,10,[700,235,109,11,235,115,235,11,109,235,700]),
(16,9,[846,113,89,231,113,92,846]),
(12,10,[700,105,89,166,106,90,700]),
(16,9,[846,24,22,391,23,23,846]),
(12,10,[700,5,9,346,10,5,700])]
for r,t,a in examples:
    n=len(a)
    slots=flagged(a,r,t)
    packing,b=due(n,slots)
    assert slots and not accept(a,t,r) and packing==1
    s=[x+min(y,2*t*(3*r-1)-x) for x,y in zip(a*(n+1),b)]
    assert accept(s,t,r)
    repairs=[]
    for j in range(n):
        if a[j]>=2*t*(3*r-1):continue
        v=a[:];v[j]+=1
        if accept(v,t,r):repairs.append(j)
    print('pair-only',r,t,'marked intervals',slots,'one-site repairs',repairs)
    assert repairs==[j for j in range(n) if all((j-i)%n<k for i,k in slots)]
    audit(s,r,t)
print('All controls passed.')
