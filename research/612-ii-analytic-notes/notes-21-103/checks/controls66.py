from fractions import Fraction as Q

def check(r,t,a):
    n=len(a)
    d=t*(3*r-1)
    assert all(1<=s<=2*d for s in a)
    u=[a[i-1]+x+a[(i+1)%n]-d for i,x in enumerate(a)]
    assert min(u)>0
    k=[(x+v-1)//v for x,v in zip(a,u)]
    assert max(k)<=2*r
    for i,v in enumerate(k):
        assert a[i]+sum(max(0,a[j]-(2*r-v)*u[j]) for j in (i-1,(i+1)%n))<=v*u[i]
    return u,k,sum(a)-r*t*n

pts=[Q(0),Q(1,2),1,Q(3,2),2,Q(5,2),3,Q(10,3),4,Q(9,2),5,Q(11,2),100]
slopes=[424,308,241,182,143,111,77,65,46,25,11,0]
def f(r,A):
    return sum(Q(v,1000)*max(0,min(A,b*r)-a*r) for a,b,v in zip(pts,pts[1:],slopes))

def wall(r,B):
    n=r-5
    return min(130*B,80*B+50*n,55*B+100*n,40*B+145*n,32*B+177*n)

def tabs(r,A,B):
    assert A>=B
    K=Q(3*r-1,3)
    U=Q(A-B,3)+K*(f(r,A)-f(r,B))
    T=Q(A-B,3)+K*max(0,Q(11832*r-32100-600*A-30*wall(r,B),6000))
    V=Q(r-1,40)*max(0,135*r-187-10*(A+B))
    return U,T,V

def P(r,A,B):
    return min(tabs(r,A,B)) if A>=B else -min(tabs(r,B,A))

def test(r,p,q,w,x,B):
    d=27*r-9
    z=B+q-p
    R=x+w-q
    y=d+q-x-z
    a=[B,x,y,z,R,d,d]
    u,k,ex=check(r,9,a)
    assert u[1:4]==[p,q,w] and 2*max(B+x,z+R)<d
    cost=r*(p+q+w-27)+9-q
    return P(r,R,z)-P(r,x,B)-cost,u,k,ex

# Independent point checks for the concave slopes (both orientations)
def rate(y):
    return next(Q(s,1000) for v,s in zip(pts[1:],slopes) if y<=v)
count=0
for q in range(14,25):
    for p in range(1,26-q):
        for w in range(1,27-q-p):
            E=2*q-27
            cap=Q(E,q-p-w)
            assert (q-w)*rate(p*cap)+(q-p)*rate(w*cap)>=27-p-q-w
            count+=1
print('Ordered red slopes',count)

# The two clipping contacts for the seven-letter example
for r in (16,17,18,19,20,21,22,23,24,25,32,64,100,500,10000,10**9):
    x=13*r-15
    B=r//3
    gap,u,k,ex=test(r,13,14,1,x,B)
    assert gap==2*r+2+Q((r-1)*min(0,5*r-37-10*B),40) and gap>0
    assert gap==2*r+2 or r<22
    assert ex==31*r+B-41
    for a,b in [(x,B),(x-13,B+1)]:
        assert P(r,a,b)==tabs(r,a,b)[-1]
    print('Seven',r,'surplus',ex,'transfer fails by',gap)

# Regression check on the family of note XVII with multiplier ten.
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
