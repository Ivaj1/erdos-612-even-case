"""Checks for Note LXXXII. Python 3 standard library only."""
from fractions import Fraction as Q
def shell(r,x,y,show=False):
 a,b,c=72*r-216,99*r-66,100*r-20
 Z,U,V=12*x+30*y,12*x+42*y,12*x+78*y
 def one(c,X):return min(25*X,13*X+12*c)
 def two(b,c,X):return max(25*one(b,X),one(25*c,min(25*X,21*X+4*b)))
 def three(a,b,c,X):return max(625*one(a,X),two(25*b,25*c,min(25*X,19*X+6*a)),25*one(25*c,min(25*X,17*X+8*a)))
 ans=[15625*(12*x+6*y),625*one(c,Z),25*two(b,c,U),three(a,b,c,V)]
 if show:print(ans)
 return max(ans)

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
    assert shell(r,x,L)-shell(r,R,z)<=2343750*m+1565700*max(0,-m)
    if active:
        assert contact(r,x,p,(L,1),(y,q)) and x<=(2*r-L)*p
    return R,z,m

def rays(k,e):
    r=165*k+e
    x,L=2222*k+14*e-3,11*k-e-3
    assert 2*x+L==27*r-9
    M=0
    for p,q,w,n in [[13,14,1,24],[12,14,1,62],[11,14,2,10],[8,16,2,5],[10,14,3,9],[7,16,3,9],[6,16,4,11],[5,16,5,5]]:
        if p==12:
            z=159*k+e-3
            assert (x,L,M)==(1910*k+14*e-3,35*k-e-3,24*k)
            assert 2*((x+11)//12)>r-3+L
            assert step(r,x,z-2,p,q,w,False)==(x-13,z,0)
            x,L=x-13*(n*k+e),z
            assert (x,L)==(1104*k+e-3,159*k+e-3)
            continue
        for _ in range(k*n):
            x,L,m=step(r,x,L,p,q,w,False)
            M+=m
    assert x==L==511*k+e-3 and M==-6*k
    print("rays",r,"unavailable gap",62*k+e,"net of two pieces",M)

def mixed(r,x,L,ps):
    start=x,L
    M=0
    for p in ps:
        x,L,m=step(r,x,L,p,13 if p==14 else 14,1)
        M+=m
    h,n,g=map(ps.count,[13,12,14])
    assert x+13*L<=26*r and 2*start[0]+13*start[1]-2*x-13*L==13*h+37*g
    return x,L,M

def sharp(k):
    r=100*k
    n=k//20
    x,L=534*k,59*k-6
    v=shell(r,x,L)
    for _ in range(n):
        x,L,m=step(r,x,L,9,15,1)
        assert m==-2
    share=Q(shell(r,x,L)-v,2343750*2*n)
    assert share==Q(5187,15625)
    print("equality",r,n,share)

for k,e in ((20,0),(20,40),(82,164)):
    rays(k,e)
for k in (20,100,1000):
    sharp(k)
a=mixed(1000,10200,730,[14,12,13]*5)
b=mixed(1000,10200,730,[13]*5+[12]*5+[14]*5)
assert a==b
print("mixed",b)
