"""Arithmetic checks for Note LXXIII. Only Python's standard library is needed.
All proofs, including these particular examples, are independent of this script.
"""
from fractions import Fraction as Q
def income(r,A):
    return (-8360*A+8360*max(0,A-4*r)+440*max(0,2*A-11*r)
            -220*max(0,2*A-21*r)-154*max(0,4*A-45*r))

def mark(r,A,B):
    return 0<min(A,B) and A+B<=14*r-9 and A+B+max(A,B)<=27*r-9

def step(r,x,L,triple):
    p,q,w=triple
    y=27*r-9+p-x-L
    z=L+q-p
    R=x+w-q
    assert mark(r,x,L) and mark(r,R,z)
    assert min(p,q,w,y)>0 and x+y+z==27*r-9+q and y+z+R==27*r-9+w
    i,j,k=(x+p-1)//p,(y+q-1)//q,(z+w-1)//w
    assert max(i,j,k)<=2*r
    assert x+max(0,y-(2*r-i)*q)<=i*p
    assert y+max(0,x-(2*r-j)*p)+max(0,z-(2*r-j)*w)<=j*q
    assert z+max(0,y-(2*r-k)*q)<=k*w
    m=p+q+w-27
    assert income(r,x)-income(r,R)<=440*(13*(z-L)+37*m)
    return R,z,m



knots=[(1,3600),(3,625),(6,400),(9,280),(13,216),(18,154),(24,350)]
def F(r,x):
 n=r-2 if r>=50 else r-1
 return Q(sum(c*((k*n)**2-max(0,k*n-4*x)**2) for k,c in knots),420000*n)
def price(r,x,L):return F(r,x)-F(r,L)

def arrival(k):
    r=2*k
    x,L=13*r-9,r-1
    H=0
    for _ in range(k-3):
        x,L,m=step(r,x,L,(14,13,1))
        assert m==1
        H+=m
    for _ in range(2):
        x,L,m=step(r,x,L,(13,14,1))
        assert m==1
        H+=m
    assert (x,L,H)==(14*k+1,k+4,k-1)
    assert step(r,x,L,(9,16,1))==(14*k-14,k+11,-1)
    P=price(r,x,L)
    assert P*420000*(r-2)==1022820*k*k-3383640*k+3170820
    assert P>H
    print("r",r,"peak",x,L,"height",H,"P",P)

def pack(a,two):
    if two:
        k=95*a+2
        rays=[[9,1,3,1012,113],[6,2,5,485,158],[8,2,9,903,221],[6,3,6,557,275],[7,3,8,786,339],[6,4,9,656,420]]
        factor=a
    else:
        k=430*a+1
        rays=[[6,2,4,420,122],[7,2,6,589,170],[5,3,5,368,220],[7,3,11,721,308],[7,4,11,881,508]]
        factor=5*a
    arrival(k)
    total=0
    spans=[]
    for i,(p,w,h,u,v) in enumerate(rays):
        n=h*factor-(i==0)
        x,z=u*factor,v*factor
        for _ in range(n):
            L=z-(15-p)
            R,z2,m=step(2*k,x,L,(p,15,w))
            assert x>=L and R>=z==z2 and 0>m==p+w-12
            x,z=R,L
            total-=m
        spans.extend([(x,u*factor,0),(z,v*factor,1)])
    spans.sort()
    assert k+4<=spans[0][0] and spans[-1][1]<=14*k+1
    assert all(prev[1]<=nxt[0] for prev,nxt in zip(spans,spans[1:]))
    if two:
        assert spans[0][0]==k+4 and spans[6][0]==420*a
        assert all(t[2]==(i<6) for i,t in enumerate(spans))
        assert all(spans[i][1]==spans[i+1][0] for i in range(6))
    assert total==(96*a-2 if two else 435*a-4)>k-1
    print("two functions" if two else "one function",total,"versus",k-1,"intervals",spans)

if __name__=="__main__":
    assert __debug__
    arrival(40)
    pack(1,False)
    pack(4,True)
    pack(5,True)
