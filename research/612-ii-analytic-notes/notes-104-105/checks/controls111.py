"""Exact, independent controls for note CIV. Run with asserts enabled."""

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

def current(r,t,a):
    d=t*(3*r-1);n=len(a)
    u=[a[i-1]+x+a[(i+1)%n]-d for i,x in enumerate(a)]
    return [c(x,v) for x,v in zip(a,u)]

def blocks(r,t,a):
    k=current(r,t,a)
    n=len(a)
    cuts=[i for i in range(n) if max(k[i-1],k[i])<=r]
    assert cuts
    for i,j in zip(cuts,cuts[1:]+[cuts[0]+n]):
        v=(k+k)[i:j]
        assert len(v)%2==1 and all((x>r)==bool(h%2) for h,x in enumerate(v))
        yield a[i-1],(a+a)[i:j],a[j%n]


def open_data(r,t,L,s,R):
    d=t*(3*r-1)
    a=[L]+s+[R]
    assert s and min(a)>0 and max(a)<=2*d
    u=[sum(a[i:i+3])-d for i in range(len(s))]
    assert min(u)>0
    k=[(x+p-1)//p for x,p in zip(s,u)]
    assert max(k)<=2*r and max(k[0],k[-1])<=r
    for i,x in enumerate(s):
        bill=sum(max(0,s[j]-(2*r-k[i])*u[j]) for j in [i-1,i+1] if 0<=j<len(s))
        assert x+bill<=k[i]*u[i]
    return u,k,sum(s)-r*t*len(s)

def hop(L,x,z,R):return max(0,z-L)+max(0,x-R)
def jump(r,t,L,x,z,R):
    a=max(x,z)
    return max(a-r*t,(2*r-1)*t+c(a,r)-L-R)
def joint(r,t,L,x,z,R):
    return min(hop(L,x,z,R),jump(r,t,L,x,z,R))

def glue(r,t,a,b):
    L,s,R=a
    Y,v,G=b
    _,k,l=open_data(r,t,L,s,R)
    _,q,j=open_data(r,t,Y,v,G)
    w=s[:-1]+[max(s[-1],Y),max(R,v[0])]+v[1:]
    u,m,price=open_data(r,t,L,w,G)
    assert m[len(s)-1]<=k[-1] and m[len(s)]<=q[0]
    assert price==l+j+hop(s[-1],R,Y,v[0])

def diagnostic(r,t,L,s,R):
    u,k,a=open_data(r,t,L,s,R)
    x,z=s[0],s[-1];d=t*(3*r-1)
    g=max(x,z)
    left=max(L,d+c(g,r)-g-R)
    _,_,b=open_data(r,t,left,[g],R)
    assert hop(L,x,left,g)+b+hop(g,R,z,R)==jump(r,t,L,x,z,R)
    assert sum(u)-t*len(s)==3*a-(x-L)-(z-R)
    return a

for r,w in witnesses.items():
    v=word(r,w)
    assert accept(v,10,r)
    B=list(blocks(r,10,v))
    t=sum(diagnostic(r,10,*b)for b in B)
    assert t==-int(r!=12)
    for a in B:
        for b in B:glue(r,10,a,b)
    print('Ten: rank, length, balance, pair tests',r,len(v),t,len(B)**2)

def test_bend(r,t,x,z,q):
    d=t*(3*r-1);Y=d-x
    y=d+q-x-z
    p=diagnostic(r,t,1,[x,y,z],z)
    y2=diagnostic(r,t,z,[z,y,x],1)
    assert p==y2==q-t
    assert diagnostic(r,t,1,[x,y,z,z,y,x],1)==2*p
    a=diagnostic(r,t,x,[1],Y)
    b=diagnostic(r,t,Y,[1],x)
    f=diagnostic(r,t,x,[Y],x)
    return -a-b-f-2*(p+y2)

for r in (11,12,16,93,2000):
    for t in (6,7,8,9,10,11,15,21,613):
        assert test_bend(r,t,3*t,3*t//2,2*t-1)==2
assert test_bend(12,10,27,13,18)==3
for r in (16,17,80,120,221,500,2000):
    assert test_bend(r,9,27,13,16)==6
    if r>=221:
        n=(r-5)//72
        x=1+12*n
        d=27*r-9;Y=d-x
        s=[]
        for i in range(n):s.extend((x-12*i,d-12*n,1+12*(i+1)))
        a=diagnostic(r,9,1,s,1)
        u,k,_=open_data(r,9,1,s,1)
        assert u==[2,14,2]*n
        e=diagnostic(r,9,x,[1],Y)
        q=diagnostic(r,9,x,[Y],x)
        bend=-2*e-q-2*a
        assert bend==8+2*n and 36*bend>r
        print('Nine: rank, iterations, bend bound',r,n,bend)

def med(r,L,x):return sorted((0,3*x-27*r+4,27*r-4-3*L))[1]

def crest(r,m):
    a=[5*r+9]
    for k in range(m):
        a.extend((11*r-18*k,11*r+18*k,5*r+1,11*r-4-18*k,11*r+4+18*k,5*r+9))
    u,k,e=open_data(r,9,a[0],a[1:-1],a[-1])
    assert u==([18,10,6,10,18,4]*m)[:-1]
    assert all((v>r)==(i%2==1) for i,v in enumerate(k))
    changed=a[:]
    changed[2]-=2;changed[3]+=4;changed[4]-=2
    u2,k2,e2=open_data(r,9,changed[0],changed[1:-1],changed[-1])
    assert u2[:5]==[16,12,6,12,16] and max(k2[:5])<=r and e2==e
    P=[0]
    for x in a:P.append(P[-1]+x-9*r)
    errors=[];margin=[]
    for i in range(1,len(a)):
        L,x=a[i-1:i+1]
        M=med(r,L,x)
        errors.append(3*P[i]+4*i+M+6*r)
        for j in range(i+1,len(a)):
            z,R=a[j-1:j+1]
            n=j-i;balance=P[j]-P[i]
            energy=3*balance-(x-L)-(z-R)+16*n
            assert min(L,x,27*r-L-x)>4*(11*r//10)+energy
            margin.append(M-med(r,z,R)-3*balance-4*(n-1))
            H=[max(0,z-L,x-R),max(x-9*r,z-9*r,18*r-4-L-R),
               max(x+z-18*r,9*r-4-L,9*r-4-R)]
            assert all(H[h]-4*((n-1-h)//3)>balance for h in range(min(n,3)))
    assert set(errors)=={35,38} and min(margin)==1
    print('Nine: rank, length, subintervals, minimum margin',r,len(a)-2,len(margin),min(margin))
for m in (1,2,7,35):
    crest(400*m,m)
    crest(551*m+63,m)
print('All checks passed.')
