"""Ivaj. Note LXXVIII. Illustration, not used by the Lean proof."""
from fractions import Fraction as Q

def score(r,x,L):
    return 14*(x+4*L)-max(0,x+3*r-6-14*L)-max(0,x+r-2-13*L)

def sufficient(r,x,L,b):
    s=score(r,x,L)
    return (2*x<=15*r and 672*r<=5*s and
            200*(x-L)+441*r+360<=1900*b and
            14*(703*r-1900)<=50*s+3850*b)

def window(r,x,L,p,q,w):
    y=27*r-9+p-x-L
    z=L+q-p
    R=x+w-q
    def sector(i,j):
        return min(i,j)>=1 and i+j<=14*r-9 and i+j+max(i,j)<=27*r-9
    assert sector(x,L) and sector(R,z)
    assert x>=L and R>=z
    widths=(x,y,z)
    excess=(p,q,w)
    for i,(l,u) in enumerate(zip(widths,excess)):
        j=(l+u-1)//u
        assert j<=2*r and j>=1
        assert l+sum(max(0,widths[a]-(2*r-j)*excess[a]) for a in range(3)
                     if abs(i-a)==1)<=j*u
    return R,z


def coin(r,x,L):
    return 41*(x+5*L)-3*max(0,x+3*r+8-14*L)

def cover(r,x,L,b):
    t=coin(r,x,L)
    return (r>=80 and 2*x<=15*r and 9512*r<=25*t and
            1458*r-4269<=2*t+697*b and
            (2*(x-L)+6*r-165<=19*b or 200*(x-L)+441*r+360<=1900*b))


def branch(r,A,B):
    return min(14*r-48-A-B,27*r-54-2*A-B,(27*r-82-A-2*B)//2)

def pool(r,x,L):
    return (11*r+19*max(0,4*r-x)+max(0,2*x-11*r)+13*L-
            Q(12,7)*max(0,x+L-12*r-1)-
            Q(1,4)*max(0,min(10*r,32*(x-5*r),15*L-x-5*r-8,12*L+x-14*r-8)))

def ramp(r,x,L):
    return pool(r,x,L)+Q(3,20)*max(0,min(2*x-13*r-r//5-2,4*(x-6*L-6*r+18)))

def route(r,A,B,h,n):
    x,L=A,B
    for _ in range(h):
        x,L=window(r,x,L,14,13,1)
    assert 2*A+B==2*x+L+25*h
    assert min(A+14*B,14*r+44)<=x+14*L
    for _ in range(n):
        X,Y=window(r,x,L,12,14,1)
        assert ramp(r,x,L)<=ramp(r,X,Y)
        x,L=X,Y
    assert window(r,x,L,10,15,1)==(x-14,L+5)
    assert ramp(r,x,L)==pool(r,x,L)
    return x,L

for k in [2,3,7,10,26,50]:
    r=200*k
    x,L=route(r,2560*k,160*k,76*k,19*k)
    assert (x,L)==(1401*k,122*k)
    b=152*k+branch(r,2560*k,160*k)-9
    assert cover(r,x,L,b)
    assert 100*pool(r,x,L)+2030*b>=3678*r-28000
    print("New lower bound on twice the budget",r,x,L,b)

for k in [2,3,7,10]:
    r=1000*k
    x,L=route(r,13088*k-12,824*k-1,404*k-1,95*k)
    assert (x,L)==(7005*k,610*k)
    assert not cover(r,x,L,808*k-2)
    assert 100*pool(r,x,L)+2030*(808*k-9)>=3678*r-28000
    print("Longer arrival",r,x,L,808*k-9,808*k-2)

for r in [80,81,100,150,500,700,721,2000]:
    x,L=3*r-60,3*r-76
    assert window(r,x,L,6,14,6)==(3*r-68,3*r-68)
    assert 100*pool(r,x,L)>=3678*r-28000
    print("Crossing without an arrival",r,x,L,pool(r,x,L))
