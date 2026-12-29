"""Ivaj. Note LXXVII. Illustration, not used by the Lean proof."""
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

for k in (40,41,53,60,320,500):
    r=2*k
    x,L=13*r-9,r-1
    for _ in range(k-3):
        x,L=window(r,x,L,14,13,1)
    for _ in range(2):
        x,L=window(r,x,L,13,14,1)
    assert (x,L)==(14*k+1,k+4)
    assert not sufficient(r,x,L,r-9) and cover(r,x,L,r-9)
    assert window(r,x,L,9,16,1)==(x-15,L+7)
    print("Covered",r,x,L,r-9,Q(coin(r,x,L),41))

for k in (2,3,7,10,26,50):
    r=200*k
    x,L=2560*k,160*k
    for _ in range(76*k):
        x,L=window(r,x,L,14,13,1)
    for _ in range(19*k):
        x,L=window(r,x,L,12,14,1)
    assert (x,L)==(1401*k,122*k)
    assert not sufficient(r,x,L,152*k) and not cover(r,x,L,152*k)
    assert window(r,x,L,10,15,1)==(x-14,L+5)
    print("Outside both criteria",r,x,L,152*k,Q(coin(r,x,L),41))
