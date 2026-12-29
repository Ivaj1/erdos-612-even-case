"""Rational comparisons for Ivaj, Note LXXV.
Run with standard Python 3 and assertions enabled. No data input.
The interval construction and the verification of Next are separate.
"""
from fractions import Fraction as Q

def kinds():
    for q in range(14,25):
        for p in range(1,26-q):
            for w in range(1,27-q-p):
                yield p,q,w

def cap(p,q,w):
    # The two alternatives in Sound.room are the limits at infinity and 80.
    s=q-p-w
    e=2*q-27
    v=27-p-q-w
    a,b=q-w,q-p
    assert min(s,v,10*b-a)>0
    def point(r):
        N=r-9 if r else 1
        L=Q(e*r+9-q if r else e,s)
        W=12*r+41 if r else 12
        return 2*(11*p*L-W)/N,2*((p+10*w)*L-W-(a if r else 0))/N
    U,V=map(max,point(80),point(0))
    return U,V,Q(a+b,v),Q(10*b-a,v)

# Each segment carries (left, right, G(left), H(left), G(right), H(right)),
# with H = G + 10*T. All functions are continuous piecewise affine.
def intervals(poly):
    for p,q,w in kinds():
        U,V,t,g=cap(p,q,w)
        for a,b,y,h,z,k in poly:
            if U>=h:
                l=a
                break
            if U>=k:
                l=a+(b-a)*(h-U)/(h-k)
                break
        else:continue
        for a,b,y,h,z,k in reversed(poly):
            if z<=V:
                r=b
                break
            if y<=V:
                r=a+(b-a)*(V-y)/(z-y)
                break
        else:continue
        if l<r:
            yield l,r,t,g

def update(old):
    active=list(intervals(old))
    cuts=sorted({Q(0),Q(1)}|{u for l,r,*_ in active for u in (l,r)})
    parts=[]
    for a,b in zip(cuts,cuts[1:]):
        rates=[(t,g) for l,r,t,g in active if l<=a and b<=r]
        assert rates
        t,g=map(min,zip(*rates))
        assert 0<g<10*t
        if parts and parts[-1][2:]==(t,g):
            a=parts.pop()[0]
        parts.append((a,b,t,g))
    G=Q(0)
    H=10*sum(t*(b-a) for a,b,t,g in parts)
    poly=[]
    for a,b,t,g in parts:
        z=G+(b-a)*g
        k=H+(b-a)*(g-10*t)
        poly.append((a,b,G,H,z,k))
        G,H=z,k
    return poly

def lines(poly):
    prev=Q(0),Q(0),poly[0][3]
    for a,b,y,h,z,k in poly:
        assert (a,y,h)==prev and a<b and 0<=y<=z<=k<=h
        prev=b,z,k
    assert b==1 and k==z

def slope_check(old,new):
    # No call to cap(), intervals() or update(). Directly check the two
    # disjunctions of Sound.room on the intersection of each pair of pieces.
    # An interval of positive length violating either slope is prohibited.
    lines(old)
    lines(new)
    for p,q,w in kinds():
        assert 1<=p and 1<=w and 14<=q and p+q+w<=26
        e=q-p-w
        v=27-p-q-w
        a=q-w
        s=2*q-p-w
        d=10*(q-p)-a
        def bound(A,B):
            return max(Q(2*(A*(2*q-27)-12*e),e),
                       Q(2*(A*(80*(2*q-27)+9-q)-(1001+B)*e),71*e))
        top=bound(11*p,0)
        bot=bound(p+10*w,a)
        if top<0 or bot<0:continue
        for l,r,y,h,z,k in new:
            if v*(z-y)<=d*(r-l) and v*(h-k+z-y)<=10*s*(r-l):
                continue
            for i,j,c,m,f,n in old:
                L=max(i,l)
                R=min(j,r)
                if L>=R or n>top or c>bot:continue
                if m>top:L=max(L, i+(j-i)*(m-top)/(m-n))
                if f>bot:R=min(R, i+(j-i)*(bot-c)/(f-c))
                assert L>=R, (p,q,w,L,R)

def proof():
    assert __debug__ and len(list(kinds()))==286
    old=[(Q(0),Q(1),Q(0),Q(0),Q(0),Q(0))]
    for j in range(1,18):
        new=update(old)
        slope_check(old,new)
        old=new
    T=old[0][3]/10
    assert 15884<1000*T<15885
    assert 5*T>79 and 71*T>1034
    print("17 exact profile updates passed, including independent slope comparisons")
    print("last T(0) =",T)
    print("15884/1000 < T(0) < 15885/1000")

if __name__=="__main__":
    proof()
