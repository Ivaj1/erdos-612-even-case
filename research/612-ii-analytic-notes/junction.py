"""An exact contact word exceeding both the static and the moving tests.
All indices, widths, excesses and charges follow the accompanying notes.
This is a counterexample to automatic coverage, not to the graph claim.
"""
from fractions import Fraction as Q
def seam_example():
    r=4000
    d=27*r-9
    blocks=[(14,13,1,250),(13,14,1,45),(9,16,1,15),(10,15,2,69),(8,16,2,45),
            (9,15,3,27),(8,15,3,34),(7,16,3,29),(7,15,4,40),(6,16,4,31),(5,16,4,5),(5,16,5,60),(4,16,6,60)]
    labels=[(p,q,w) for p,q,w,n in blocks for _ in range(4*n)]
    x,L=107*r//10,4*r//5
    seq=[2*d,L]
    deficit=0
    first=None
    max_deficit=0
    min_y=10*d
    outer_loss=0
    total=0
    def lit(A,B):
        return A+B+9<14*r and max(A,B)+A+B<d
    def slack(A,B):
        return max(0,min(2*(14*r-24-A-B),27*r-39-2*A-B,27*r-39-A-2*B))
    initial=(x,L)
    for p,q,w in labels:
        z=L+q-p
        R=x+w-q
        y=d+q-x-z
        m=p+q+w-27
        assert lit(x,L) and lit(R,z)
        assert q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w,(p,q,w,x,y,z)
        assert R-z<x-L
        if m<0:
            if first is None:
                first=(x,L)
                v=Q(slack(x,L)-slack(*initial),12)-Q(total,r)
                base=Q(2*(3*r-1),3*r)
                guaranteed=base*(Q(13*r,100)-Q(475,52))
                assert v>guaranteed
                assert v>base*(Q(r,40)-4-Q(11,3)-Q(121,26))
                assert v>base*(Q(6*r,125)-Q(431,39))
            min_y=min(y,min_y)
            deficit-=m
            max_deficit=max(max_deficit,-m)
        elif first is None:
            assert m>0
            outer_loss+=max(0,Q(slack(R,z)-slack(x,L),12)-Q(r*m+9-q,r))
        total+=r*m+9-q
        seq+=[x,y,z]
        x,L=R,z
    seq+=[x,2*d]
    n=len(seq)
    u=[seq[i-1]+seq[i]+seq[(i+1)%n]-d for i in range(n)]
    assert min(seq)>0 and max(seq)<=2*d and min(u)>0
    assert u[2:-2]==[k for tri in labels for k in tri]
    for i,A in enumerate(seq):
        k=(A+u[i]-1)//u[i]
        assert k<=2*r
        assert A+sum(max(0,seq[j]-(2*r-k)*u[j]) for j in (i-1,(i+1)%n))<=k*u[i],(i,A,k,u[i])
    assert sum(seq)>9*r*n and total<0
    assert (p,q,w)==(4,16,6) and m==-1 and max_deficit==2
    assert min_y>19*r-32 and deficit==1296
    C=(Q(3*(r-6)*(275*r-6700),700)-54*r)/(2*(3*r-1))
    assert deficit>C
    net=Q(slack(*initial)+slack(x,L),12)+Q(total,r)
    assert net>0 and outer_loss>=v
    print("r, layers, surplus:",r,n,sum(seq)-9*r*n)
    print("Initial, first negative and final cuts:",initial,first,(x,L))
    print("Total deficit, available width, minimum y:",deficit,C,min_y)
    print("Signed loss, guaranteed central margin:",v,guaranteed)
    print("Path cost, with reserves:",Q(total,r),net)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run Python without -O")
    seam_example()
