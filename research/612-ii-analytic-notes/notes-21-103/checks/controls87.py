"""Ivaj. Note LXXX. Illustrations independent of the Lean proof."""
from fractions import Fraction as Q

def P(r,x,L):
    return 104*(x+2*r)*L+max(0,(2*x+6*r)**2-441*r*r)

def tax(r,x):
    d=sum(j for a,j in [(12,2),(36,7),(66,17),(90,58),(108,80),(135,60)]
          if 12*x>a*r)
    return 104*(x+2*r)+26*r*d

def debit(r,x,h):
    def fee(a):
        return max(0,12*(x+h)-a*r)-max(0,12*x-a*r)
    return 624*(2*(x+2*r)*h+h*h)+26*r*sum(
        j*fee(a) for a,j in [(12,2),(36,7),(66,17),(90,58),(108,80),(135,60)])

def price(r,x,L):
    return min(x+2*L,Q(68*x+187*L-9*(r+8),77),Q(17*x+68*L-5*(r+8),22),
               Q(578*x+3757*L-280*(r+8),858))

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



def audit(r,x,L,steps):
    M=N=0
    H=0
    for p,q,w in steps:
        M+=p+q+w-27
        N+=max(0,27-p-q-w)
        H=max(H,M)
    A,B=x,L
    h=H
    for p,q,w in steps:
        R,z=window(r,x,L,p,q,w)
        m=p+q+w-27
        assert P(r,x,L)<=P(r,R,z)+tax(r,x)*m
        lhs=12*P(r,x,L)-debit(r,x,h)
        rhs=12*P(r,R,z)-debit(r,R,h-m)
        assert lhs+624*m*m+1248*(h-m)*(x+m-R)<=rhs
        assert h>=max(0,m) and x+m-R>=2
        if not m:
            assert price(r,x,L)<=price(r,R,z)
        h-=m
        x,L=R,z
    assert 12*P(r,A,B)-debit(r,A,H)+624*(M+2*N)<=12*P(r,x,L)-debit(r,x,h)
    return x,L,H

for k in (2,3,7):
    r=1000*k
    x,L,H=audit(r,13088*k-12,824*k-1,[(14,13,1)]*(404*k-1)+[(12,14,1)]*(95*k))
    assert (x,L,H)==(7005*k,610*k,404*k-1)
    assert window(r,x,L,10,15,1)==(x-14,L+5)
    assert 100*(2*H-7)>19*r-900
    assert 3*price(r,x,L)<35*r-100
    print("LXXVIII outside low budget",r,x,L,H,price(r,x,L))

for r in (300,500,2000):
    for p,q,w,x,L in [(6,15,5,443*r//100,367*r//100),(5,16,5,409*r//100,401*r//100)]:
        assert 3*price(r,x,L)>=35*r-100
        assert 2*q-p-w>=19
        R,z,H=audit(r,x,L,[(p,q,w)])
        assert price(r,R,z)>=price(r,x,L)+8
        print("High negative window",r,(p,q,w),price(r,x,L),price(r,R,z))

def intervals(r,b):
    return [(0,100*r+50*b),(233*r-340*b-4600,142*r+131*b+2000),
            (301*r-314*b-4400,216*r+37*b+700),(464*r-448*b-6000,314*r+68*b+1100)]
def count(r,b,d):
    return sum(max(0,min(h,100*d)-l) for l,h in intervals(r,b))

for r in (300,500,2000,10000):
    for b in ((19*r-900)//100+1,(33*r-1000)//100):
        assert 19*r-900<100*b<=33*r-1000
        T=Q(160*r-102*b-1362,12)
        size=count(r,b,20*r)
        assert T>=Q(126*r-348,12)
        assert size<=950*b
        print("Four bands",r,b,T,size,950*b)
        for l,h in intervals(r,b):
            if h-l>=1900:
                d=h//100
                if l<=100*(d-19):
                    assert count(r,b,d)-count(r,b,d-19)>=1900
