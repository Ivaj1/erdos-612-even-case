"""Exact checks accompanying Note LXXIV. Lean proofs are independent."""
from fractions import Fraction as Q

def profile(rho, X, Y):
    assert X>=6*rho and X<=6*rho+2*Y and 14*Y<=X+3*rho
    assert 2883647*(5*X+14*Y)<=121863591*rho
    x,y=X,Y
    cuts=[]
    k=0
    for q in (15,16,17,18):
        p=25-q
        a,b=q-1,q-p
        E=2*q-27
        assert b*x<=p*(E*rho+y)
        u=(x+E*rho-a*y)/(a*(b+1))
        assert u>=0
        x,y=x-a*u,y+b*u
        assert a*y==x+E*rho
        k+=u
        cuts.append(k)
    e,f,g,h=cuts
    assert 84*e==3*rho+X-14*Y
    assert 10080*f==513*rho+115*X-1694*Y
    assert 537600*g==33123*rho+5945*X-90874*Y
    assert 9400320*h==653769*rho+101515*X-1595822*Y
    return cuts

def capacity(rho,X,Y,x,y):
    ts=profile(rho,X,Y)
    H=X-x
    V=10*(y-Y)-H
    assert min(H,V)>=0 and x>=6*rho and y<=rho
    k=min([ts[-1]]+[(H+sum(ts[:i]))/(14+i) for i in range(4)]
          +[(V+19*sum(ts[:i]))/(36+19*i) for i in range(4)])
    old=0
    for q,t in zip((15,16,17,18),ts):
        new=min(k,t)
        if old<new:
            p=25-q
            a,b,E=q-1,q-p,2*q-27
            assert b*X<=p*(E*rho+Y)
            X-=a*(new-old)
            Y+=b*(new-old)
            assert a*Y<=X+E*rho
        old=new
    assert old==k and 0<=X-x<=10*(y-Y)
    return k

def checks():
    assert profile(Q(1),Q(7),Q(1,2))==[Q(1,28),Q(157,3360),Q(9767,179200),Q(188821,3133440)]
    assert 2177751*118<259097218<2177751*119
    for r in map(Q,(80,118,119,120,240,1000)):
        u=r+2
        k=capacity(u,7*r-2,r/2+1,6*u,u)
        A=(1833663*r-23024434)/27417600
        B=(566463*r-491314)/9400320
        assert k==min(A,B)==(A if r<119 else B)
        print(f"r={r} A={A} B={B} k={k}")

if __name__=="__main__":
    assert __debug__
    checks()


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




def bad_relaxation():
    seq=[[15,12,1],[15,12,1],[14,13,1],[14,13,1],[14,13,1],[14,13,1],[14,13,1],[14,13,1],[14,13,1],[11,15,1],[12,14,1],[12,14,2],[12,14,2],[10,15,2],[11,14,2],[11,14,2]]
    x,L,H=374,27,0
    for triple in seq:
        x,L,m=step(30,x,L,triple)
        H+=m
        assert x>=L and H<=11
    assert (x,L,H)==(180,35,11) and step(30,x,L,(8,16,2))==(166,43,-1)
    X,Y=Q(x-3),Q(L-3)
    assert 4*(Q(184,5)-Y)<X-129<=10*(Q(184,5)-Y)
    X,Y=Q(129),Q(184,5)
    cost=0
    for p,q,w,tt in [(6,17,2,3),(6,16,3,8),(5,16,4,8)]:
        a,b=q-w,q-p
        E=2*q-27
        assert b*X<=p*(E*32+Y)
        X-=a*Q(tt,5)
        Y+=b*Q(tt,5)
        assert Y<=X and a*Y<=w*(E*32+X)
        cost+=(27-p-q-w)*Q(tt,5)
    assert (X,Y)==(80,77) and cost==Q(38,5)>H-Q(7,2)
    r=30
    T=max(81*r-245,13*(6*(5*r-7)//7)+12*(3*(5*r-7)//7-10))
    D=x-L
    W=x+4*L
    b=2*H-7
    assert 2*W>max(21*r,25*r-130) and r<=L and 2*x<=15*r
    assert 2*(3*r-6+x)<13*(L+6)
    assert 6*r-12<x and 2<=b and 2*D<=19*b+6 and T==2198<=5*W+40*b
    print("r=30, relaxed capacity at least",cost,"real net loss plus crossing share at most",Q(b,2))
if __name__=="__main__":
    bad_relaxation()
