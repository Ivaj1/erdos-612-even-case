"""Checks for Note LXXXV. Python 3 standard library only."""
from fractions import Fraction as Q
def sector(r,x,y):
    return min(x,y)>=1 and x+y<=14*r-9 and 2*x+y<=27*r-9 and x+2*y<=27*r-9

def contact(r,x,p,*neighbours):
    j=(x+p-1)//p
    return j<=2*r and x+sum(max(0,y-(2*r-j)*q) for y,q in neighbours)<=j*p

def step(r,x,L,p,q,w,active=True):
    R,z=x-q+w,L+q-p
    y=27*r-9+q-x-z
    assert min(x,L,z,y,R,p,q,w)>0 and L<=x and z<=R
    assert sector(r,x,L) and sector(r,R,z)
    assert contact(r,x,p,(y,q)) and contact(r,z,w,(y,q))
    assert contact(r,y,q,(x,p),(z,w))
    assert q*x<=p*(2*r*q-y) and q*z<=w*(2*r*q-y)
    m=p+q+w-27
    if active:
        assert contact(r,x,p,(L,1),(y,q)) and x<=(2*r-L)*p
    return R,z,m

m=[4896,3744,2880,2448,2304,1584,1152,864]
c=[0,576,1152,1476,1620,2700,3708,4860]
def G(r,L):return min(a*L+b*r for a,b in zip(m,c))/Q(576)
def arrival(k):
    r,x,L=1000*k,13094*k-12,812*k-1
    H=0
    for p,q,w,n in [(14,13,1,307*k-1),(11,15,1,70*k),(10,16,2,40*k),(10,15,2,90*k)]:
        for i in range(n):
            x,L,t=step(r,x,L,p,q,w,False)
            assert t>=0
            H+=t
    assert (x,L,H)==(6700*k,1475*k,347*k-1)
    assert step(r,x,L,9,15,2,False)==(x-13,L+6,-1)
    W=x+G(r,L)
    assert W==Q(1233*r,80)
    for b in range(694*k-9,694*k-1):
        assert 5*b<4*r and 2*(x-L)<=19*b
        def passes(M):
            return 7*576*W+77280*b>=25956*r+1728*M*(r-1)+7392*(x-L)
        assert passes(25) and not passes(30)
        front=104*(x+4*L)-5*max(0,2*(3*r+x)-13*L+14)
        assert 104*(83*r-223)<=5*front+4160*b
    print("arrival",k,r,x,L,H,W)
for k in (4,11,91,500):arrival(k)
