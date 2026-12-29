"""Independent rational checks for the inequalities of LXIII."""
from fractions import Fraction as Q

for t,C in ((7,10),(8,12),(9,Q(27,2))):
    d=[]
    for q in range(6,(3*t+1)//2):
        m0=1-Q(max(0,q-t),16)
        a=3*t-2*q-Q(q+t-4,16)
        h0=(Q(3*t,2)-Q(t-3,32))/q-1
        lower=m0+a*(h0 if a>=0 else 1)
        need=Q(2,5)*(3*t+1-q-C)
        assert lower>=need and lower>=0
        d.append((lower-need,q))
    print("T",t,"least spare in 2J at low q",min(d))

# For q>=15, the scale in the argument of F can exceed r-1.
# The column with such a bound uses r >= 100.
def slope(s):
    ends=(Q(1,8),Q(1,2),Q(3,5),Q(3,4),1,Q(9,7),Q(3,2),Q(9,4),Q(5,2),3,Q(15,4),100)
    return next(Q(b,1000) for a,b in zip(ends,(400,340,314,262,227,197,167,130,108,63,11,0)) if s<=a)

pairs=0
for q in range(11,19):
    for p in range(1,20-q):
        for w in range(1,21-p-q):
            k=21-p-q-w
            e=2*q-21
            cap=Q(e+Q(max(0,e+7-q),99),e+k)
            assert (q-w)*slope(p*cap)+(q-p)*slope(w*cap)>=k
            pairs+=1
print("Red slope sums for",pairs,"ordered triples agree")

def F(r,A):
    n=r-1
    return min(Q(a*A+b*n,140000) for a,b in (
        (56000,0),(47600,1050),(43960,2870),(36680,7238),
        (31780,10913),(27580,15113),(23380,20513),(18200,28283),
        (15120,35213),(8820,50963),(1540,72803),(0,78578)))
def P(r,A,B):
    if B>A: return -P(r,B,A)
    n=r-1
    D=A-B
    I=min(max(A+5*B,Q(26*A+73*B-27*n,20)),A+3*B+2*n,A+4*B+n)
    G=max(0,min(max((Q(1318,100)*n-I)/16,(Q(1527,100)*n-I)/21),(Q(1423,100)*n-I)/17))
    G=max(G,min(Q(88,1000)*n,(Q(1445,100)*n-I)/16))
    Z=min(max(0,F(r,A)-F(r,B)-Q(19,1000)*max(0,D-Q(7*n,2))),G)
    H=Q(75*r,7)-14-A-B
    bank=max(0,H/11,H/10-Q(r-14,110))
    wing=max(0,Q(D,3)+(r-Q(1,3))*Q(8267368,157080000)*(21*r-7-2*A-B-95))
    return min(Q(D,3)+(r-Q(1,3))*Z,(r-3)*bank,wing)
def sector(r,x,y):
    return 7*(x+y)<=75*r and x+y+max(x,y)<=21*r-7

# Samples include the position where a fourth upper bound on I matters.
for r in (100,101,120,149,150,151,200,500,1000,5000):
    count=0
    for p,q,w in ((12,9,1),(11,9,2),(9,11,1),(8,12,1),(7,12,1),(6,13,1),(3,11,2)):
        u=(2*q-21)*r+7-q
        for L in (1,r//3,r//2,3*r//4,r,3*r//2,2*r,3*r):
            z=L+q-p
            if q>p:
                x=p*(z+u)//(q-p)
            else:
                x=min(75*r//7-L,75*r//7-z+q-w,(21*r-7-L)//2,(21*r-7-z)//2+q-w)
            y=21*r-7+q-z-x
            R=x+w-q
            if min(L,x,y,z,R)<=0 or not sector(r,x,L) or not sector(r,R,z):continue
            if q*x+p*y>2*r*p*q or q*z+w*y>2*r*w*q:continue
            count+=1
            assert P(r,R,z)-P(r,x,L)<=r*(p+q+w-21)+7-q
            assert P(r,L,x)==-P(r,x,L)
    assert count>0
    print('Rank',r,'rational sample transfers',count)

# Negative control at multiplier ten, note XVII.

types=[[11,17,1],[12,16,1],[9,18,1],[9,17,2],[7,18,2],[8,17,3],[7,17,3],[6,18,3],[5,19,3],[5,18,4],[5,17,5]]
slopes=[36,97,114,166,180,207,220,239,254,284,292]

def params(r):
    U=[(v*r+500)//1000 for v in slopes]
    n=[h-g for g,h in zip([0]+U,U)]
    v=[2*q-p-w for p,q,w in types]
    D=sum(i*j for i,j in zip(n,v))
    t=(5*(r+2-D)+3)%7-3
    n[0]+=t
    n[1]-=t
    D+=3*t
    assert (15*r-12-D)%7==0
    a=(15*r-12-D)//7
    gain=sum((30-p-q-w)*h for (p,q,w),h in zip(types,n))
    assert min(n)>=1 and a>=2 and a-2*gain<=6
    return n,D,a,gain
def example(r):
    repeats,D,a,gain=params(r)
    arm=[tuple(t) for t,m in zip(types,repeats) for _ in range(m)]
    out=(15,15,1)
    left=a//2
    steps=[out]*left+arm+[(w,q,p) for p,q,w in arm[::-1]]+[(1,15,15)]*(a-left)
    X=5+D+14*left
    B=5
    d=30*r-10
    vals=[B]
    for p,q,w in steps:
        y=d+p-X-B
        z=B+q-p
        vals.extend([X,y,z])
        X+=w-q
        B=z
    N=len(vals)
    assert X==5 and B+vals[1]==30*r-14
    val=lambda i: vals[i%N]
    u=lambda i: val(i-1)+val(i)+val(i+1)-d
    k=lambda i: (val(i)-1)//u(i)+1
    for i in range(N):
        assert 1<=val(i)<=2*d and u(i)>=1 and 1<=k(i)<=2*r
        assert val(i)+sum(max(0,val(j)-(2*r-k(i))*u(j)) for j in (i-1,i+1))<=k(i)*u(i)
    for j,t in enumerate(steps):
        assert tuple(u(3*j+l) for l in (1,2,3))==t
    assert u(0)==1
    excess=sum(vals)-10*r*N
    assert 3*excess==a-2*gain-9 and excess<=-1
    return N,a,D,gain,excess

print('Multiplier ten',500,example(500))
