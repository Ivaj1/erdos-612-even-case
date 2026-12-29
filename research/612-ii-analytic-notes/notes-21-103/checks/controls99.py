"""Private reproducibility controls for Note XCII. Python 3."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions for these checks.")

def example(k):
    r=103850*k
    x,L=1366976*k-18,69998*k+5
    assert 2*x+L==27*r-31
    reserve=F(r-3)-F(L,2)
    need=(x-L-3*reserve)/(3*r-1)
    assert 3<need<F(7,2)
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
    for cnt,p,q,w in [(34348*k,14,13,1),(2470*k,11,15,1),(3990*k,14,13,1),(10385*k,12,14,1)]:
        for i in range(cnt):
            x,L=window(x,L,p,q,w)
            H+=p+q+w-27
            n+=1
            assert x>=L and 0<=H<=38338*k
    assert (x,L,H)==(737335*k-18,62310*k+5,38338*k)
    assert window(x,L,10,15,1)==(x-14,L+5)
    b=2*H-tag
    assert b==76676*k-7
    planes=[(17,2,0),(13,2,16),(5,1,32),(17,4,41),(4,1,45),(11,4,75),(2,1,103),(3,2,135)]
    W=x+min(F(a,d)*L+F(c,16)*r for a,d,c in planes)
    assert W==12*r+F(29,2)
    mask=max(0,min(10*r,32*(x-5*r),15*L-x-5*r-8,12*L+x-14*r-8))
    Z=11*r+19*max(0,4*r-x)+max(0,2*x-11*r)+13*L-F(12,7)*max(0,x+L-12*r-1)-F(mask,4)
    assert Z==22*r+29
    assert Z+F(37*b,2)==F(1851603,51925)*r-F(201,2)
    assert 65*b<48*r
    print(k,n,x,L,tag,b,W,Z)

for k in (1,2,5):example(k)
print("Local windows, arrival and price checked independently.")
x=F(616,67);y=F(23,67)
assert x+14*y==14 and 4*x==33+11*y
A=F(12,31)*(x-12*y-F(18,5))
C=2*x+13*y+A+F(37,25)*(27-2*x-y)
assert C==F(1851603,51925)
assert F(8099*37,1675)+F(259,2)<=309
print("Sharp leading coefficient",C,"critical budget",(C-22)/37)
