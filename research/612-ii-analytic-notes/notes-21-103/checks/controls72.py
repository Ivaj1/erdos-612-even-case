"""Direct checks for multiplier ten with a variable separator. Python 3."""
if not __debug__:raise RuntimeError("Enable assertions")
t,P,m=10,15,14
directions=[[11,17,1],[12,16,1],[10,17,1],[11,16,2],[9,17,2],[8,17,3],[7,17,3],[6,18,3],[5,19,3],[6,17,4],[5,18,4],[5,17,5]]
slope=[270,432,199,806,129,86,75,56,49,33,9,304]
base=[63267,97999,47993,188332,30889,20653,17984,13620,11610,7926,2045,70771]

def cuts(z):
    Z=z[-1]
    c=[0]+[Z-e for e in z[:-1]]+[Z]
    c[2]=3*Z-z[1]-2*z[2]
    c[4]=Z+z[1]+z[2]-z[3]
    return c

def symbolic():
    # scaled affine forms for constant, r-240, H-5, and 12 rounding errors
    M=1000
    class Form(tuple):
        def __add__(self,v):return Form(a+b for a,b in zip(self,form(v)))
        __radd__=__add__
        def __mul__(self,k):return Form(k*a for a in self)
        __rmul__=__mul__
        def __neg__(self):return self*(-1)
        def __sub__(self,v):return self+-v
        def __rsub__(self,v):return v+-self
    def var(i,k=M):return Form(k if i==j else 0 for j in range(15))
    def form(v):return var(0,v*M) if isinstance(v,int) else v
    r=240+var(1)
    H=5+var(2)
    d=10*(3*r-1)
    c=cuts([var(0,b)+var(1,s)+var(j+3,1) for j,(s,b) in enumerate(zip(slope,base))])
    n=[b-a for a,b in zip(c,c[1:])]
    D=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    G=sum(a*(3*t-p-q-w) for a,(p,q,w) in zip(n,directions))
    forms=[d+1-3*H-2*D,(2*r-H)*P-(d+1-D-2*H),134+2*D+28*G-30*r+3*H]
    raw=forms[:]
    X=D+H
    B=H
    for a,(p,q,w) in zip(n,directions):
        forms.append(a-1)
        R=X-(q-w)*a;Z=B+(q-p)*a
        raw.extend([a-1,p*((2*q-30)*r+10-p-q+B)+q-(q-p)*X,w*((2*q-30)*r+10-w-q+R)+q-(q-w)*Z])
        for j in (0,a-1):
            x=X-(q-w)*j
            L=B+(q-p)*j
            y=d+p-x-L;z=L+q-p
            forms.extend([x-1,2*d-x,r*p-x,z-1,2*d-z,r*w-z,y-1,2*d-y,2*r*p*q-q*(x+p-1)-p*y,2*r*w*q-q*(z+w-1)-w*y])
        X-=a*(q-w);B+=a*(q-p)
    assert X==B
    def lower(v):return v[0]+min(0,12*v[2])-500*sum(map(abs,v[3:]))
    A=[(v[1],lower(v)) for v in raw]
    line=10*r-D-H-B
    assert (line[1],lower(line))==(609,139049)
    assert A[:3]==[(16146,3864462),(6927,1385769),(318,530)]
    assert [[min(x) for x in zip(*A[3+j::3])] for j in range(3)]==[[7,10],[916,1468],[383,625]]
    print("40 short affine tests passed")
    assert lower(forms[2])==530 and forms[2][1:3]==(318,3000)
    assert all(v[1]>=0 and lower(v)>=0 for v in forms)
    print("affine bounds",len(forms),"slope and margin minima scaled by",M,min(v[1] for v in forms),min(map(lower,forms)))
symbolic()

def make(r,full=True):
    c=cuts([(b+s*(r-240)+500)//1000 for s,b in zip(slope,base)])
    n=[v-u for u,v in zip(c,c[1:])]
    assert min(n)>=1
    d=t*(3*r-1)
    D=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    G=sum(a*(3*t-p-q-w) for a,(p,q,w) in zip(n,directions))
    H=5+2*((5*(r+2-D))%7)
    k=(d+1-3*H-2*D)//m
    assert 2*D+3*H+m*k==d+1 and k>=0
    assert d+1-H-(D+H)<=(2*r-H)*P and d-H+P<=2*r*P
    net=1-t+k*(2*P+1-3*t)-2*G
    assert -14000*net>=1530+318*(r-240)+3000*(H-5)
    assert net<0 and net%3==0
    X=D+H
    B=H
    left=[]
    for a,(p,q,w) in zip(n,directions):
        for j in (0,a-1):
            x=X-(q-w)*j
            L=B+(q-p)*j
            y=d+p-x-L;z=L+q-p
            assert 1<=x<=min(2*d,r*p) and 1<=z<=min(2*d,r*w)
            assert 1<=y<=2*d
            assert q*(x+p-1)+p*y<=2*r*p*q and q*(z+w-1)+w*y<=2*r*w*q
        if full:
            for j in range(a):
                x=X-(q-w)*j;L=B+(q-p)*j
                left.extend((x,d+p-x-L,L+q-p))
        X-=a*(q-w);B+=a*(q-p)
    assert X==B
    length=6*c[-1]+3*k+1
    print("rank",r,"H",H,"D",D,"G",G,"k",k,"length",length,"balance",net//3,"full" if full else "endpoints")
    if not full:return
    b=D+H
    A=left+left[::-1]+[H]
    for _ in range(k):
        A.extend((d+1-H-b,b+m,H));b+=m
    assert b+D+H==d+1-H
    assert len(A)==length and sum(A)-r*t*length==net//3
    assert 1<=min(A)<=max(A)<=2*d
    u=[A[i-1]+A[i]+A[(i+1)%length]-d for i in range(length)]
    assert min(u)>0 and sum(u)-t*length==net
    for i,x in enumerate(A):
        j=(x-1)//u[i]+1
        assert j<=2*r and x+sum(max(0,A[l]-(2*r-j)*u[l]) for l in (i-1,(i+1)%length))<=j*u[i]
for r in (240,241,242,250,267,305,500,501,573,999,1000,1057,10007,20177):make(r)
for r in (10**7+7,10**15+13):make(r,False)
print("direct controls passed")
