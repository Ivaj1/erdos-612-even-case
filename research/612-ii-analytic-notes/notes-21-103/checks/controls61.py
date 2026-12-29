"""Exact auxiliary arithmetic, independent of Lean. No classification data."""
from fractions import Fraction as Q
def det(r,d,side,line):
    e=1/r
    a=(r-3)/8
    b=a+d
    A,B=(7*r-14,r-5) if not side else (4*r-8,4*r-14)
    K=a*A+b*B+(A-B)/3
    c=4*(1+e)*d-3-4*e
    l=line*(c-Q(27,100))
    m=line*(c+Q(6,5))
    C=2+e+4*(1+e)*a
    B=18-6*e-m
    U=9+15*e
    D=-32+16*e-4*(1+e)*(e*K-a*(18-5*e))+l+m
    return r**4*(4*(2+C*e)*B*U-(18+D-C*U-B*e)**2)
def expansion(f):
    # Return coefficients of f, known a priori to have degree at most six.
    a=[f(Q(x)) for x in range(8)]
    c=[Q(0)]*7
    p=[Q(1)]
    for i in range(7):
        for j,u in enumerate(p):
            c[j]+=u*a[0]
        p=[(u-i*v)/(i+1) for u,v in zip([0]+p,p+[0])]
        a=[b-x for x,b in zip(a,a[1:])]
    assert a==[0]
    return c
margins=[]
for start,d in [(6,Q(9,10)),(10,Q(5,6))]:
    for side in (0,1):
        for line in (0,1):
            v=expansion(lambda x:det(start+x,d,side,line))
            margins.append(v)
bound=[13690,-583,7692,4292,706,28,-Q(1,4)]
mins=list(map(min,zip(*margins)))
assert all(a>=b for a,b in zip(mins,bound))
assert 13690>583*5 and 28>Q(5,4)
print("Lowest coefficient at each degree",*mins)
def price(r,A,B):
    if B>A:return -price(r,B,A)
    M=r-2
    H=9*r-23+2*(r>=13)
    def F(x):
        return min(84*x,48*x+24*M,33*x+44*M,21*x+68*M,9*x+98*M)*Q(1,300)
    a=Q(r-3,8)
    b=a+(Q(9,10) if r<=9 else Q(5,6))
    K=max(a*u+b*v+Q(u-v,3) for u,v in [(7*r-14,r-5),(4*r-8,4*r-14)])
    G=min(F(A)-F(B),max(0,Q(H-A-3*B,11)))
    return min(Q(A-B,3)+(r-Q(1,3))*G,max(0,K-a*A-b*B))
def test(r,p,q,w,x,z):
    y=18*r-6+q-x-z
    L=z+p-q
    R=x+w-q
    assert min(p,q,w,L,R,x,y,z)>=1 and max(x+L,R+z)<9*r-3
    assert q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w
    c=r*(p+q+w-18)+6-q
    delta=c+price(r,x,L)+price(r,z,R)
    print("rank",r,"step",(p,q,w),"cost",c,"margin",delta)
    return delta
assert test(6,3,13,3,15,16)>=0
assert test(8,10,8,1,60,6)>=0
assert test(12,7,10,1,70,10)>=0
assert test(6,3,11,3,9,9)>=0
assert test(5,3,12,4,14,19)<0
assert test(4,4,11,4,12,12)<0
assert test(3,4,11,4,8,8)<0
