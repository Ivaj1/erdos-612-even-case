"""Private reproducibility controls for Note XC. Python 3."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions for these checks.")

def example(k):
    r=1000*k
    x,L=13132*k-12,736*k-1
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
    for cnt,p,q,w in [(310*k-1,14,13,1),(23*k,11,15,1),(85*k,12,14,1),
                      (23*k,10,16,1),(31*k,10,15,2),(78*k,11,14,2)]:
        for i in range(cnt):
            x,L=window(x,L,p,q,w)
            H+=p+q+w-27
            n+=1
            assert x>=L and 0<=H<=310*k-1
    assert (x,L,H)==(6301*k,1215*k,310*k-1)
    assert window(x,L,9,15,2)==(x-13,L+6)
    b=2*H-tag
    assert b==620*k-9
    planes=[(17,2,0),(13,2,16),(5,1,32),(17,4,41),(4,1,45),(11,4,75),(2,1,103),(3,2,135)]
    W=x+min(F(a,d)*L+F(c,16)*r for a,d,c in planes)
    assert W==F(27947,2)*k and W<14*r
    assert 626*r<=1045*b and 2000*b<1279*r
    assert W+F(7,4)*b>=(14+F(7,2)*F(313,1045))*r
    print(k,n,x,L,tag,b,W)

for k in (100,103):example(k)
print("Local windows, arrival and price checked independently.")
cost=[(418,0),(220,33),(380,-47),(220,97)]
edges=[F(1,6),F(1,2),F(9,10)]
for i,x in enumerate(edges):
    m,b=cost[i];p,q=cost[i+1];assert m*x+b==p*x+q
assert F(21,4)*220+97==1252 and F(1252,4180)==F(313,1045)<F(3,10)
assert F(179,16)+11*F(313,1045)>=F(289,20)
assert 266*F(254,91)+45<790
assert 266*F(550-189,140)+81<780
assert 266*(364-F(149,6))/117+15<790
print("Cut points and contact constants checked.")
