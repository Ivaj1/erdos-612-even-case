"""CXI. Check every t >= 32 using affine functions of an unbounded integer.

Do not import the generator. All divisions here check that the slope
divides exactly. The contact test splits by the *actual* ceiling, not
the proposed upper bounds. All arithmetic uses Python integers.
"""
from dataclasses import dataclass


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


@dataclass(frozen=True)
class Line:
    a: int
    b: int = 0

    def __add__(self, z):
        return Line(self.a+z.a, self.b+z.b) if isinstance(z, Line) else Line(self.a+z, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Line(-self.a, -self.b)

    def __sub__(self, z):
        return self+(-z)

    def __rsub__(self, z):
        return -self+z

    def __mul__(self, k):
        assert type(k) is int
        return Line(self.a*k, self.b*k)

    __rmul__ = __mul__

    def __floordiv__(self, k):
        assert k > 0 and self.b % k == 0
        return Line(self.a//k, self.b//k)

    def up(self, k):
        return -((-self)//k)

    def check(self, lo=0, hi=None):
        # Nonnegative on [lo,hi] or [lo,infinity).
        assert self.a+self.b*lo >= 0
        if hi is None:
            assert self.b >= 0
        else:
            assert self.a+self.b*hi >= 0


def region(x, p, m):
    # Integer q >= 0 with (m-1)p(q) < x(q) <= m p(q).
    lo, hi = 0, None
    for z in (x-(m-1)*p-1, m*p-x):
        if z.b > 0:
            lo = max(lo, -(z.a//z.b))
        elif z.b < 0:
            cap = z.a//(-z.b)
            hi = cap if hi is None else min(hi,cap)
        elif z.a < 0:
            return None
    if hi is not None and lo > hi:
        return None
    return lo, hi


def contacts(t, xs):
    assert len(xs) == 41
    I = range(len(xs))
    us = [xs[i-1]+xs[i]+xs[(i+1)%41]-11*t for i in I]
    intervals = 0
    for i,x in enumerate(xs):
        p = us[i]
        (x-1).check()
        (22*t-x).check()
        (p-1).check()
        (8*p-x).check()
        start = 0
        parts = []
        for m in range(1,9):
            where = region(x,p,m)
            if where is None:
                continue
            parts.append(where)
            a = xs[i-1]-(8-m)*us[i-1]
            b = xs[(i+1)%41]-(8-m)*us[(i+1)%41]
            # [a]+ + [b]+ = max(0,a,b,a+b)
            for spend in (0,a,b,a+b):
                (m*p-x-spend).check(*where)
        for lo,hi in sorted(parts):
            assert lo == start
            start = None if hi is None else hi+1
        assert parts and start is None
        intervals += len(parts)
    return intervals


def classify(t):
    # H, 7P-d and 7A-19t-7ell from the residue table in CXI.
    s = (11*t.a)%7
    assert (11*t.b)%7 == 0
    H = [(2,2,2,2,2)]*3+[(2,3,3,3,2),(1,1,2,1,1)]+[(2,1,1,1,1)]*2
    eps = [(-j,)*4 for j in range(3)]+[(-3,-3,-3,4),(3,-4,3,3),(2,)*4,(1,)*4]
    K = [21,25,29,26,23,20,24][s]
    d, ell = 11*t, (t-32)//12
    h,j = H[s][0], H[s][-1]
    A,B = (19*t+7*ell+K)//7, 2*t-ell
    assert 7*A == 19*t+7*ell+K
    a = (6*A+7*(A//2)+7*h-d)//24
    b = (d+10*a-6*A).up(7)
    u = B.up(2)
    # The first numerator dominates twice the second before division.
    (d-5*B-u+j).check()
    v = (d+u-B-j).up(6)
    z = v+j-u
    half = [A,d-b-2*a,2*b,2*a]
    center = half+[d-2*b-a]+half[::-1]
    link = [Line(h)]
    x = A
    for i,e in enumerate(eps[s]):
        P = (d+e)//7
        delta = H[s][i+1]-H[s][i]
        assert P == (d-H[s][i]-(i+2)*delta-min(0,delta)).up(7)
        assert 7*P == d+e and abs(e+7*delta) <= 6
        new_x = x+P-1
        link.extend([d+1-H[s][i]-x,new_x,Line(H[s][i+1])])
        x = new_x
    assert x+B+j == d+1
    short = [B,d+u-B-j,z]
    cycle = center+link+short+short[::-1]+link[::-1]
    loss = 164*t-sum(cycle)
    assert loss == 2*B-2*v+a-t-10
    (loss-1).check()
    (4032*loss-545*t+25360).check()
    assert loss.b == 545
    (33*a+60*A-187*t-54).check()
    (336*loss-95*t+595*ell-19*K-98*h-112*j+4347).check()
    assert (B.b,A.b,a.b,b.b,u.b,v.b) == (7728,11280,2617,406,3864,6748)
    return loss.a, contacts(t,cycle)


if __name__ == '__main__':
    rows = [classify(Line(t,4032)) for t in range(32,32+4032)]
    print("Affine classes",len(rows),"cyclic sites",41*len(rows),
          "nonempty ceiling intervals",sum(k for _,k in rows))
    print("Deficits 32 through 57",*[x for x,_ in rows[:26]])
    first = [i+32 for i,(x,_) in enumerate(rows) if x == 1]
    assert first[:2] == [32,33] and 38 in first and min(x for x,_ in rows) == 1
    print("All deficits equal to one occur at",first)
    print("Delta(t+4032)-Delta(t) = 545. All contacts and both lower bounds passed.")
