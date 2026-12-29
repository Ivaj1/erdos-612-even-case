"""Independent arithmetic illustrations of Note LXXI, never used in the proofs."""
from fractions import Fraction as Q
def tag80(B):
    A=995
    assert 2*(A+B)>=2151 and (2*A+B)<=2151 and A+B<=1111
    v=Q(A-B-3*max(0,77-Q(B,2)),239)
    return v//1-(-v//1)

def payment(r,A,h):
    return 120*h+sum(c*(max(0,12*(A+h)-s*r)-max(0,12*A-s*r))
        for c,s in [(1,12),(1,20),(1,27),(3,40),(6,66),(19,90)])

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

def walk(x,L,ts):
    r=80
    cuts=[(x,L,0)]
    for tag in ts:
        x,L,m=step(r,x,L,tag)
        cuts.append((x,L,cuts[-1][2]+m))
    H=max(v for A,B,v in cuts)
    X,Y=None,None
    for A,B,v in cuts:
        h=H-v
        U,V=A+h,12*(A+10*B)-payment(r,A,h)
        assert X==None or (U+2<=X and Y<=V)
        X,Y=U,V
    return cuts

if __name__=="__main__":
    assert __debug__
    ts=[[8,16,2],[7,17,2],[10,14,3],[9,15,3],[8,15,3],[8,15,3],[7,16,3],[7,16,3],[6,17,3],[7,15,4],[7,15,4],[6,16,4],[6,16,4],[6,15,5],[6,15,5],[6,15,5],[5,16,5],[5,16,5]]
    run=walk(465,112,ts[:-1])
    assert len(run)==18 and run[-1]==(262,257,-15)
    assert all(1<=B<A for A,B,_ in run)
    assert step(80,262,257,ts[-1])==(251,268,-1)
    print("r=80, 17 steps, net cost -15, crossing 5 to -17 with cost -1")
    for B,H in [(100,10),(105,12),(100,18),(99,18)]:
        assert tag80(B)==7 and 2*(H-15)-7<1
        g=12*(465+1120)-12*(995+10*B)+payment(80,995,H)
        f=440*(13*(112-B)+37*H)-(income(80,995)-income(80,465))
        print("B",B,"H",H,"endpoint slack",g,"wing slack",f)
        if B==100 and H==10: assert g==0
        if B==105: assert f<0
        if B==100 and H==18: assert f==22000
        if B==99: assert f==27720
    # The correction has positive price and returns two units of the first loss.
    path=walk(110,8,[(5,16,1),(8,14,7)])
    A,B,m=path[-1]
    assert m==-3 and (110-A)*5>=3*15 and (B-8)*5>=3*11
    print("partial refund",path)
