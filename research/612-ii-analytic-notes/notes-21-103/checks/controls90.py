"""Checks for Note LXXXIII. Python 3 standard library only."""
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
def sharp(k):
    x,L=4500*k,250*k
    r=1000*k
    W=x+G(r,L)
    M=0
    for _ in range(k):
        for p,q,w in [(11,14,1)]*3+[(16,13,1)]:
            x,L,t=step(r,x,L,p,q,w)
            M+=t
            assert M<=0
            assert x+G(r,L)>=W-Q(7,2)*M
    assert (x,L,M)==(4449*k,256*k,0)
    assert x+G(r,L)==W
    print("sharp",r,x,L,W)
for k in (1,9,37,500):
    sharp(k)
br=[Q(c[i+1]-c[i],m[i]-m[i+1]) for i in range(7)]
assert br==[Q(1,2),Q(2,3),Q(3,4),1,Q(3,2),Q(7,3),4]
print("crossings",*br)
assert G(30,Q(199,5))-G(30,35)==Q(96,5)<48
print("old 48 by 24/5 displacement",G(30,Q(199,5))-G(30,35))
print("corner W and d per rank",Q(7005+G(1000,610),1000),Q(7005-610,1000))
