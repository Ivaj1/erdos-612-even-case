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

from pathlib import Path
from ast import literal_eval

# Only read the explicit width words. Recompute excesses, classes and prices.
def data(name,r):
    code=Path(name+(".lean" if name=="BankSharp" else "Word.lean")).read_text().splitlines()
    def row(prefix):
        return literal_eval(next(v.split(":=")[1] for v in code if v.startswith("def "+prefix+" ")))
    a=row('digits')
    u,k,f=check(r,9,a)
    assert u==row("loads") and k==row("draws")
    print(name,"rank",r,"period",len(a),"surplus",f)
    return a,u

def rate(r):return Q(2*(r+1),r*r)
def sector(r,A,B):return A+B<=14*r-9 and A+B+max(A,B)<=27*r-9
def old(r,A,B):return 2*(A+B)<27*r-9

def part(r,x,y,z,p,q,w,full):
    def half(x,p,y):
        h=1-Q(x,r*p)
        return p*h*h+Q(2*x+2*y-27*r+9,r)*h
    share=1 if full and x<=13*r else Q(1,2)
    J=share*(half(x,p,y)+half(y,q,x))+half(y,q,z)+2*(1+Q(1,r))*(w-Q(z,r))
    return J/rate(r)

def pilot(r,A,B,P):
    d=27*r-9
    e=Q(1,r)
    D,U,Z=d*e,(d+1-A-B)*e,B*e
    K=U*(D-3*Z)
    j=6
    while K>(2 if j<27-P else 3)*j*(j+1):
        j+=1
    raw=lambda v:max(P,27-v)+3*v+K/v+4*(1+e)-2*D-(2+e)*U-4*e*Z
    assert 6<=j<=19 and raw(j)==min(map(raw,range(6,20)))
    return Q(r-1,4)*max(0,raw(j))

def prices(r,A,B):
    d=27*r-9
    e=Q(1,r)
    D,H,Z=d*e,Q(d,2)-A-B,B*e
    values=[Q(r-1,10)*max(0,H+2-Q(27,2)+max(0,Z-2)),
        Q(r-1,14)*max(0,H-14*Z),Q(r-1,4)*max(0,H+2-Q(81,5)+4*e),
        Q(r-1,4)*max(0,H+5+4*e-3*D/5-(6+4*e)*Z),
        pilot(r,A,B,(d+1)//2+1-A-B),
        pilot(r,A,B,min(14*r-7-A-B,27*r-25-2*A-B,(27*r-A-2*B)//2))]
    return [max(values[:j]) for j in [3,4,5,6]]

def bank(r,A,B):
    if old(r,A,B):return prices(r,A,B)[-1]
    if B>r:return Q(0)
    y=27*r-8-A-B
    U=[Q(2)/rate(r),(2-Q(B,r))**2/rate(r)]
    for q in range(7,20):
        x=A+q-1
        Y=2*r*q-y
        if q*B<=Y:
            p=(q*x-1)//Y+1
            U.append(part(r,x,y,B,p,q,1,True))
    return max(0,min(U))

def audit(name,r,i,n,test,goal):
    a,u=data(name,r)
    d=27*r-9
    j=i+3*n
    assert all(test(r,a[h+1],a[h]) for h in range(i,j+1,3))
    c=0
    for h in range(i,j,3):
        p,q,w=u[h+1:h+4]
        m=p+q+w-27
        diff=a[h+4]-a[h+3]-a[h+1]+a[h]
        assert diff==p+w-2*q and 9*m-5*diff>=31
        c+=r*m+9-q
    assert c==goal
    a1,b1=a[i+1],a[i]
    a2,b2=a[j],a[j+1]
    print("internal cost",c,"ends",(a1,b1),(a2,b2))
    if name in ('Spray','Pilot'):
        vals=[x+c+y for x,y in zip(prices(r,a1,b1),prices(r,a2,b2))]
        print('previous to enlarged stocks',*(str(x) for x in vals))
        assert (vals[:2]==[Q(-151,42),Q(361,135)] if r==18 else vals[1:3]==[Q(-64,25),Q(3236,625)])
    else:
        assert not test(r,a[i-2],a[i-3]) and not test(r,a[j+4],a[j+3])
        def paid(t,step,full):
            v=[t+k*step for k in range(3)]
            return part(r,*[a[k] for k in v],*[u[k] for k in v],full)
        C=[c+paid(i-2,1,f)+paid(j+3,-1,f) for f in (False,True)]
        print('single, flex',*(str(x) for x in C))
        if name=='Break':assert C[0]==-Q(51504,1001)
        if name=='Rim':assert C[0]==Q(13525,3003)
        if name=='Loan':assert C==[-Q(389,330),Q(2141,165)]
    if test==sector:
        D=bank(r,a1,b1)+bank(r,a2,b2)+c
        print('guarantee for every entry',D)
        assert D==Q(9397,6006)

audit("Spray",18,0,26,old,-38)
audit("Pilot",25,0,36,old,-16)
audit("Break",32,3,47,old,-87)
audit("Rim",32,3,49,sector,-33)
audit("Loan",32,3,49,sector,-33)
a,u=data("Match",32)
assert part(32,*a[1:4],*u[1:4],True)==bank(32,405,23)==Q(207595,12012)
for name in ("Short","Long","Other"):
    a,u=data(name,203)
    assert sector(203,a[1],a[0]) and sector(203,a[4],a[3])
    assert 9*(sum(u[1:4])-27)-5*(a[4]-a[3]-a[1]+a[0])==31


# Simultaneous discharging on the new example
def budget(r,A,B):
    solo=max(0,r-3-Q(B,2))
    both=solo+Q(r-1,2)*max(0,27*r-9-2*A-B-23)
    old_entry=prices(r,A,B)[-1] if old(r,A,B) else 0
    return min(both,max(solo,old_entry))

a,u=data("Beam",32)
assert len(a)==157
assert all(sector(32,a[j+1],a[j]) for j in range(3,151,3))
assert not sector(32,a[1],a[0]) and not sector(32,a[154],a[153])
assert (a[4],a[3])==(a[150],a[151])==(406,21)
cost=sum(32*(sum(u[i+1:i+4])-27)+9-u[i+2] for i in range(3,150,3))
assert cost==-35
a1=part(32,*a[1:4],*u[1:4],True)
a2=part(32,*a[153:150:-1],*u[153:150:-1],True)
assert a1==a2==Q(377,22)
assert a1+cost+a2==-Q(8,11)
assert 2*bank(32,406,21)+cost==-Q(11447,2048)
assert 2*budget(32,406,21)+cost==2
print("Fork",cost,2*bank(32,406,21)+cost,a1+cost+a2,2*budget(32,406,21)+cost)

# The five affine lower bounds on Z in the exceptional family
for q,A,B,D in [(12,3,17,9),(13,1,97,27),(14,1,123,28),(15,3,45,10),(16,25,159,32)]:
    p=27-q
    def endpoint(e):
        Z=(A+B*e)/D
        V=Q(27,2)+(q-Q(9,2))*e-Z
        return p*(1+e)*(p*(1-e)+2*(q+1)-29+15*e-Z)-V*V
    f0=endpoint(Q(0))
    f1=endpoint(Q(1,16))
    fm=endpoint(Q(1,32))
    assert min(f0,f1)>0 and 2*fm>=f0+f1
    print("central excess",q,"endpoint gaps",f0,f1)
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

# Exact accounting on the witness from LXI.
def quota(r):return max(0,2*min(r-4,3*r-78))
def slack(r,A,B):return 27*r-9-2*A-B+3*max(0,B-2*r+6)
def checkbill(r,name,i,k):
    a,u=data(name,r)
    j=i+3*k
    assert all(sector(r,a[s+1],a[s]) for s in range(i,j+1,3))
    M=[sum(u[s+1:s+4])-27 for s in range(i,j,3)]
    E=sum(max(0,h) for h in M)
    L=sum(max(0,-h) for h in M)
    g=slack(r,a[i+1],a[i])+slack(r,a[j],a[j+1])+2*(3*r-1)*(E-L-7)
    fee=sum(r*(sum(u[s+1:s+4])-27)+9-u[s+2] for s in range(i,j,3))
    c=budget(r,a[i+1],a[i])+fee+budget(r,a[j],a[j+1])
    assert 3*fee==(3*r-1)*(E-L)+(a[j+1]-a[j])-(a[i+1]-a[i])
    assert (g-32)%3==0
    pledge=lambda B:max(0,r-3-Q(B,2))
    assert g-32==6*(fee+pledge(a[i])+pledge(a[j+1]))<=6*c
    print('earn loss net quota gap paid',E,L,E-L,quota(r),g,c)
    return E,L,quota(r),g,c
assert checkbill(32,'Beam',3,49)==(22,15,36,44,2)
for r in (16,25,26,30,31,32,38,39,500,1010):
    print('rank',r,'covered loss',quota(r)//25)
    if r>=26:
        assert 25*(20*r-29)<=2*(3*r-1)*(min(2*r+118,4*r+41)-r-38-quota(r)//2)

from math import floor
def bval(r,A,B):
    return (A-B-3*budget(r,A,B))/Q(3*r-1)
def tag(r,A,B):
    b=bval(r,A,B)
    return floor(b)-floor(-b)
def check_holes(a,r,show=False):
    u,_,surplus=check(r,9,a)
    n=len(a)
    def state(i,reflect=False):
        return (a[i%n],a[(i+1)%n]) if reflect else (a[(i+1)%n],a[i%n])
    marks=[i for i in range(n) if sector(r,*state(i))]
    assert marks
    holes=[]
    for i,j in zip(marks,marks[1:]+[n+marks[0]]):
        assert j-i>=3
        if j==i+3:continue
        V,U=state(i,True),state(j)
        G=sum(u[t%n]-9 for t in range(i+1,j+1))
        assert G>=-7 and -G<=bval(r,*U)+bval(r,*V)
        assert tag(r,*V)<=7 and tag(r,*U)<=7
        assert -2*G<=tag(r,*V)+tag(r,*U)
        assert (G-(V[0]-V[1])-(U[0]-U[1]))%3==0
        holes.append((i,j-i,G,tag(r,*V),tag(r,*U)))
    if show:print('rank',r,'gap = (index, length, mass, left, right)',holes)
    return holes
for r in (16,19,32,119,500,1010):
    d=27*r-9
    a=[13*r-4,r-5,13*r+1,13*r+9,r-6,13*r-11,d,d]
    assert check(r,9,a)[2]==36*r-34
    assert check_holes(a,r,True)[0]==(0,4,-7,7,7)
a,u=data('Beam',32)
assert tag(32,406,21)==7
check_holes(a,32,True)
print('All new controls passed')

def F(r,A):
    return min(360*A,240*A+40*r,180*A+100*r,120*A+250*r,72*A+442*r,30*A+694*r,919*r)
def share(d,e,m):
    return min(d,max(-m,-2*m-e))
def bill(r,word,n,contact):
    a=word
    u=[a[i-1]+x+a[(i+1)%len(a)]-(27*r-9) for i,x in enumerate(a)]
    if contact: assert check(r,9,a)[0]==u
    assert all(v>0 for v in u)
    assert all(x*u[(i+1)%len(a)]+a[(i+1)%len(a)]*u[i]<=2*r*u[i]*u[(i+1)%len(a)]
        for i,x in enumerate(a))
    M=N=0
    for i in range(0,3*n+1,3):
        L,x,y,z,R=a[i:i+5]
        p,q,w=u[i+1:i+4]
        assert sector(r,x,L) and sector(r,R,z)
        m=p+q+w-27
        d,e=x-L,z-R
        assert d>=0
        assert 2*m>=-d-e+4 and 26*m>=-11*(d+e)
        if i==3*n:break
        assert e<=0
        T=lambda a,b:max(0,a+b-9*r)
        assert F(r,R)-F(r,x)+180*max(0,T(R,z)-T(x,L))<=360*m
        M+=m
        N+=max(0,-m)
    assert e>=0 and d+e>0
    sigma=share(d,e,m)
    assert sigma+share(e,d,m)==-2*m
    v=2*M-tag(r,a[1],a[0])
    print('rank',r,'length',len(a),'crossing',d,e,m,'M,N',M,N,'v',v,'share',sigma)
    return v,sigma,Q(-2*m*d,d+e)

a,u=data("BankSharp",32)
assert check(32,9,a)[2]==811
assert bval(32,402,28)==Q(329,95)
assert bill(32,a,24,True)==(1,1,Q(12,11))

a=[3,195,238,4,182,250,5,169,262,6,156,274,7,143,286,8,130,296,12,116,305,17,103,313,22,90,321,26,79,325,35,66,328,45,54,329,56,43,423,423]
assert bill(16,a,11,False)==(-1,1,Q(9,11))
def violations(r,a):
    u=[a[i-1]+x+a[(i+1)%len(a)]-(27*r-9) for i,x in enumerate(a)]
    k=[(x+v-1)//v for x,v in zip(a,u)]
    assert max(k)<=2*r
    return [(i,h) for i,x in enumerate(a)
            if (h:=x+sum(max(0,a[j]-(2*r-k[i])*u[j]) for j in (i-1,(i+1)%len(a)))-k[i]*u[i])>0]
print('pair-only example, failed contacts (index, overrun)',violations(16,a))
assert violations(16,a)==[(19,1),(30,4),(33,5),(36,5)]
print('Crossing controls passed')
def ceiling(x,p):return (x-1)//p+1
def fits(r,q,x,z,p):
    return p>=1 and (q-p)*ceiling(x,p)<=(2*q-27)*r+9-q+z
def exact(r,q,x,L,R,z):
    p,w=L+q-z,R+q-x
    y=27*r-9+q-x-z
    if not (sector(r,x,L) and sector(r,R,z) and min(L,x,y,z,R,p,q,w)>0):return False
    ix,iy,iz=ceiling(x,p),ceiling(y,q),ceiling(z,w)
    return (max(ix,iy,iz)<=2*r and x+max(0,y-(2*r-ix)*q)<=ix*p and
            z+max(0,y-(2*r-iz)*q)<=iz*w and
            y+max(0,x-(2*r-iy)*p)+max(0,z-(2*r-iy)*w)<=iy*q)
assert fits(17,13,87,76,8) and fits(17,13,76,87,7)
assert not exact(17,13,87,71,81,76)
def lowest(r,q,x,z):
    assert q>=14
    return next(p for p in range(1,q+1) if fits(r,q,x,z,p))
def normal(r,U,V,Q,reverse=False):
    x,b=U[:],V[:];n=len(Q)
    step=lambda i:exact(r,Q[i],x[i],b[i],x[i+1],b[i+1])
    assert all(map(step,range(n)))
    while True:
        old=x[:],b[:]
        for i in (range(n-1,0,-1) if reverse else range(1,n)):
            l,q=Q[i-1:i+1]
            if min(l,q)<14:continue
            b[i]=max(1,b[i+1]-q+lowest(r,q,x[i],b[i+1]))
            x[i]=max(b[i],x[i-1]-l+lowest(r,l,b[i],x[i-1]))
            assert step(i-1) and step(i)
        assert all(x[i]<=old[0][i] and b[i]<=old[1][i] for i in range(n+1))
        if (x,b)==old: break
    assert all(1<=v<=u for u,v in zip(x,b))
    def mass(x,b):
        return sum(b[i]+q-b[i+1]+q+x[i+1]+q-x[i]-27 for i,q in enumerate(Q))
    assert mass(U,V)==mass(x,b)
    for i in range(1,n):
        l,q=Q[i-1:i+1]
        if min(l,q)<14 or x[i]==b[i]:continue
        assert x[i]<x[i-1] and b[i]<=b[i+1] and x[i]+b[i]<=x[i-1]+b[i-1]
        assert x[i]+l-x[i-1]<=7
        assert b[i]==1 or b[i]+q-b[i+1]<=(14 if q==14 else 13)
        if l<=q: assert b[i]-b[i-1]<=b[i+1]-b[i]
        if q<=l: assert x[i]-x[i+1]<=x[i-1]-x[i]
    return x,b
for name,n in [('BankSharp',24),('Beam',24)]:
    a,u=data(name,32);i=0 if name=='BankSharp' else 3
    X=a[i+1:i+3*n+2:3];B=a[i:i+3*n+1:3];T=u[i+2:i+3*n:3]
    x,b=normal(32,X,B,T)
    assert (x,b)==normal(32,X,B,T,True)
    print('same centres, two orders agree, width reduction',sum(X+B)-sum(x+b))
print('Normalisation controls passed')
X=[150,145,140,135,130];B=[40,45,50,55,60]
for backwards in (False,True):
    assert normal(32,X,B,[16]*4,backwards)==([150,136,123,110,130],[40,32,41,50,60])
A0,B0=normal(32,X,B,[16]*4)
assert sum(X+B)-sum(A0+B0)==78
print('Strict example, weight decrease',sum(X+B)-sum(A0+B0))
def phase(r,x,z):
 return sum(fits(r,q,x,z,p) for q in range(14,27) for p in range(1,28-q))+sum(not fits(r,q,z,x,w) for q in range(14,27) for w in range(1,(28-q)//2+1))
def demo(r,X,B,dirs):
    states=[(X,B)]
    levels=[];a=[B,X]
    for p,q,w in dirs:
        x,L=states[-1]
        R=x+w-q; z=L+q-p
        assert x>L and R>z and 14<=q and w<=p and p+q+w<=28
        assert exact(r,q,x,L,R,z)
        a.extend([27*r-9+q-x-z,z,R])
        levels.append(phase(r,x,z))
        states.append((R,z))
    return states,levels,a

r=5000;d=27*r-9
moves=[(8,14,4),(7,15,4),(6,16,3),(5,17,3)]*6
def compressed(m):
    states,levels,widths=demo(r,16000,8000,m)
    assert states[-1]==(15712,8216)
    assert set(levels)=={65}
    assert sum(sum(v)-27 for v in m)==-36
    assert check(r,9,widths+[d,d])[2]==113850
    print(len(m),'steps, end',states[-1],'level',levels[0],'mass -36, surplus 113850')
    return states
states=compressed(moves)
X=[x for x,b in states];B=[b for x,b in states]
assert normal(r,X,B,[q for p,q,w in moves])==(X,B)
ordered=[moves[0]]+sorted(moves[1:-1],key=lambda m:m[1])+[moves[-1]]
compressed(ordered)
assert len(set(ordered[1:-1]))==4
print('Sorting controls passed')
def halve(r,x,L,R,z,q):
    assert q>=118 and exact(r,q,x,L,R,z)
    P=(x+R)//2; T=(L+z)//2
    if R>x:
        u=(L+q-z+9)//2+T-L
    elif z<L:
        u=q+9-((R+q-x+9)//2+P-R)
    else:
        u=(q+9)//2
        if q%2==0 and (x+R)%2:
            if (L+z)%2:P+=1
            else:u+=1
    v=q+9-u
    assert 63<=min(u,v)<=max(u,v)<q
    if L<=x and z<=R: assert T<=P
    assert exact(r,u,x,L,P,T) and exact(r,v,P,T,R,z)
    def price(a,b,c,d,j): return 3*j-27+(c-d)-(a-b)
    t1=price(x,L,P,T,u);t2=price(P,T,R,z,v)
    assert t1>0 and t2>0 and price(x,L,R,z,q)==t1+t2
    if u>=118:halve(r,x,L,P,T,u)
    if v>=118:halve(r,P,T,R,z,v)
    return P,T,u,v,t1,t2
case=(1000,799,12889,688,13000,118)
assert not exact(1000,63,799,12889,743,12944)
for v in [case,(32,230,140,117,251,118),(32,398,35,285,144,118),
          (32,180,100,100,180,471),(32,60,40,300,80,701)]:
    print('surgery',v,'becomes',halve(*v))
def budget76(r,x,L,R,z,h,k,l,H):
    assert min(h,k,l)>=0 and h+k+l>=1 and H>=5*h+6*k+54*l
    assert L<=x and z<=R and sector(r,x,L) and sector(r,R,z)
    assert x-R<=H+2*h+2*k+4*l and z-L<=H-5*h-4*k+l
    plan=[(14,7,0)]*h+[(15,8,2)]*k+[(63,58,55)]*l
    free=H-5*h-6*k-54*l
    plan[-1]=tuple(v+free for v in plan[-1])
    a,b=x,L;cost=0
    for i,(q,alpha,beta) in enumerate(plan):
        if i==len(plan)-1: P,T=R,z
        else:
            T=max(1,z-sum(v[2] for v in plan[i+1:]))
            P=max(T,a-alpha)
        assert a-P<=alpha and T-b<=beta
        assert a>=b and P>=T and exact(r,q,a,b,P,T)
        cost+=b+q-T+q+P+q-a-27
        a,b=P,T
    assert (a,b)==(R,z) and cost==3*H+R-z-x+L
    print('alternative',h,k,l,H,'mass',cost)
budget76(32,398,35,285,144,0,0,2,108)
budget76(32,398,35,285,144,1,2,2,127)
budget76(32,280,117,340,11,2,1,0,16)
print('Surgery controls passed')
