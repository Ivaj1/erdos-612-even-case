"""Ivaj. Note LXXVI. Illustration, not used by the Lean proof."""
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

for k in (2,5,10):
    r=2500*k
    x,L=13*r-9,r-1
    for _ in range(1061*k-3):
        x,L=window(r,x,L,14,13,1)
    for _ in range(136*k+2):
        x,L=window(r,x,L,13,14,1)
    assert (x,L)==(18000*k+1,1575*k+4)
    h=1197*k-1
    assert sufficient(r,x,L,2*h-7) and 2*h<r-9
    assert window(r,x,L,10,15,1)==(x-14,L+5)
    print("New family",r,x,L,h,Q(score(r,x,L),14))
for k in (40,100,500):
    r=2*k
    assert not sufficient(r,14*k+1,k+4,2*k-9)
    print("Earlier family outside this test",r,Q(score(r,14*k+1,k+4),14))
