"""Arithmetic checks for Note LXXII. Only Python's standard library is needed.
All proofs, including these particular examples, are independent of this script.
"""
from fractions import Fraction as Q
def pool(r,x,L):
    out = 11*r+19*max(0,4*r-x)+max(0,2*x-11*r)+13*L - Q(12,7)*max(0,x+L-12*r-1)
    return out-Q(1,4)*max(0,min(10*r,32*(x-5*r),15*L-x-5*r-8,12*L+x-14*r-8))

def shift(r,Z,k):
    left=27*r-9-Q(6,7)*max(0,3*r-11)
    G=Z+37*(k+3)
    d=max(63, 10+max((G-left)//11,(G-left-Q(37*r+7,8))//7))
    t=27*r-d-25*(k+3)+1
    i,j=divmod(t+3*r-3,26)
    b=4*i-3*r+3+min(3,j)
    g=Q(37,25)*t+min(Q(12,325)*(25*min(t-12*r+36,2*t-33*r+60,3*t-50*r+10)-13*t),Q(12000-300*r,175),Q(732+222*b-198*r,25))
    return G,d,t,b,g

def test(r,x,y,k):
    Z=pool(r,x,y)
    G,d,t,b,g=shift(r,Z,k)
    return 2*G<75*r and 2*x+y<t and Z<g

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


if __name__=="__main__":
    assert __debug__
    ts=[[8,16,2],[7,17,2],[10,14,3],[9,15,3],[8,15,3],[8,15,3],[7,16,3],[7,16,3],[6,17,3],[7,15,4],[7,15,4],[6,16,4],[6,16,4],[6,15,5],[6,15,5],[6,15,5],[5,16,5],[5,16,5]]
    x,L=465,112
    cuts=[(x,L,0)]
    for tag in ts[:-1]:
        R,z,m=step(80,x,L,tag)
        assert m<=0 and R>z and pool(80,x,L)-pool(80,R,z)<=37*m
        cuts.append((R,z,cuts[-1][2]+m))
        x,L=R,z
    assert len(cuts)==18 and cuts[-1]==(262,257,-15)
    assert step(80,x,L,ts[-1])==(251,268,-1)
    sigma=min(x-L,max(1,2-(268-251)))
    assert sigma==1
    for i,(X,Y,m) in enumerate(cuts[:3]):
        k=15+m+sigma//2
        Z=pool(80,X,Y)
        G,d,t,b,g=shift(80,Z,k)
        ok=test(80,X,Y,k)
        print(f"X={X} Y={Y} k={k} Z={Z} G={G} d={d} t={t} b={b} lower={g} paid={ok}")
        assert (X,Y,k,Z,t,ok)==[(465,112,15,Q(8863,4),1617,True),
                                 (451,120,14,Q(9085,4),1641,True),
                                 (436,130,13,2370,1660,False)][i]
        assert 22*((3*80-3+b)//4)+b<=t<22*((3*80-2+b)//4)+b+1
