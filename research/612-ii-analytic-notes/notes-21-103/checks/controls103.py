"""Arithmetic spot checks only. The interval statements and all sums are proved in Lean."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('Assertions must be enabled.')

def price(d):
    return max(48-Q(114,25)*d,(1130-70*d)/27,Q(25))

def meters(d,a):
    b=a+2
    v=4419-141*b
    limits=[0,1530,2940,3751,v,4871-137*b,5251,max(5251,5379-132*b),min(8500,7921-308*b)]
    def length(x,y):return min(1000*d,y)-min(1000*d,x)
    F=sum(Q(c)*length(x,y) for c,x,y in zip([2420,1630,840,1960,1100,50,1960,1000],limits,limits[1:]))
    B=2320*(length(0,3751)+length(4013-145*b,min(v,4431+22*b))+length(v,5251))
    B+=365*(length(231-46*b,1041+26*b)+length(1604-66*b,2337+9*b)+length(3026-86*b,3751)+length(4871-137*b,5251))
    return Q(F,10**6),Q(B,10**6)

def example(c):
    r=1000*c
    x,L=6395*c,1435*c
    p,q,w=9,15,2
    a=price(Q(x-L,r))-Q(2*x+13*L,r)
    assert -4<=a<=-1
    F0,B0=meters(Q(x-L,r),a)
    for i in range(c):
        y=27*r-9+p-x-L
        z=L+q-p
        R=x+w-q
        assert x+y+z==27*r-9+q
        assert x+L<=14*r-9 and 2*x+L<=27*r-9 and x>=L>0
        assert R+z<=14*r-9 and 2*R+z<=27*r-9 and R>=z>0
        assert (y+q-1)//q+max((x+p-1)//p,(z+w-1)//w)<=2*r
        x,L=R,z
    h=Q(2*x+13*L,r)
    d=Q(x-L,r)
    assert price(d)-h<=a
    F,B=meters(d,a)
    assert F0-F<=Q(51*(-c)+(-26+78)*c,r)
    assert B0-B>=Q(51*c,r)
    print('r, windows, shift, head use, available drop',r,c,a,F0-F,B0-B)

for c in [10,100,1000]:example(c)
for a,d in [(Q(-4),Q(153,100)),(Q(-20477,10000),Q(5251,1000)),(Q(-1),Q(17,2))]:
    F,B=meters(d,a)
    cap=price(d)-a+F+B-meters(Q(17,2),a)[0]
    assert cap<=Q(401,10)
    print('shift, cut, expression, upper bound',a,d,cap,Q(401,10))
print('entry and target',Q(356*51-235*14,370),Q(401,10))
