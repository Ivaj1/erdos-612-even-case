"""Private reproducibility controls for Note LXXXIX. Python 3."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions for these checks.")

def example(k):
    r=1000*k
    x,L=13133*k-12,734*k-1
    assert 2*x+L==27*r-25
    reserve=F(r-3)-F(L,2)
    need=(x-L-3*reserve)/(3*r-1)
    assert need==F(7,2)
    tag=need//1-(-need)//1
    assert tag==7
    H=0
    n=0
    def mark(A,B):
        assert min(A,B)>=1 and A+B<=14*r-9 and A+B+max(A,B)<=27*r-9
    def contact(x,p,neighbors):
        j=(x+p-1)//p
        assert 1<=j<=2*r
        assert x+sum(max(0,z-(2*r-j)*w) for z,w in neighbors)<=j*p
    def window(x,L,p,q,w):
        z=L+q-p
        R=x+w-q
        y=27*r-9+q-x-z
        assert y>=1
        mark(x,L);mark(R,z)
        contact(x,p,[(y,q)])
        contact(y,q,[(x,p),(z,w)])
        contact(z,w,[(y,q)])
        return R,z
    for cnt,p,q,w in [(314*k-1,14,13,1),(23*k,11,15,1),(80*k,12,14,1),
                      (19*k,11,15,1),(12*k,10,16,1),(96*k,10,15,2)]:
        for i in range(cnt):
            x,L=window(x,L,p,q,w)
            H+=p+q+w-27
            n+=1
            assert x>=L and 0<=H<=314*k-1
    assert (x,L,H)==(6309*k,1300*k,314*k-1)
    assert window(x,L,9,15,2)==(x-13,L+6)
    b=2*H-tag
    assert b==628*k-9
    planes=[(17,2,0),(13,2,16),(5,1,32),(17,4,41),(4,1,45),(11,4,75),(2,1,103),(3,2,135)]
    W=x+min(F(a,d)*L+F(c,16)*r for a,d,c in planes)
    assert W==F(28643,2)*k and W>=14*r
    assert 19*b<12*r and 2000*b<1279*r and x-L>5*b
    assert 8*(x+4*L)+44*b>=117*r and 4*(x-L)+3*r<=38*b
    print(k,n,x,L,tag,b,W)

for k in (100,103):example(k)
print("Local windows, arrival and price checked independently.")
