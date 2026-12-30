"""Independent coefficient checks of CXII and CXIV. Only the standard library."""
from fractions import Fraction


if not __debug__:
    raise RuntimeError("Enable assertions")


class Form:
    """Linear form on 1, j, m-1-j, slack in the rank bound."""
    def __init__(self, c, j=0, b=0, s=0):
        self.v = (c, j, b, s)

    def __add__(self, other):
        if not isinstance(other, Form):
            other = Form(other)
        return Form(*(x+y for x, y in zip(self.v, other.v)))

    __radd__ = __add__

    def __mul__(self, other):
        assert isinstance(other, (int, Fraction))
        return Form(*(other*x for x in self.v))

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)

    def __rsub__(self, other):
        return other + self*(-1)

    def check(self, lower=0):
        assert self.v[0] >= lower and min(self.v[1:]) >= 0, self.v

    def equals(self, rhs):
        assert (self-rhs).v == (0, 0, 0, 0), (self.v, rhs)


def row(new, r, m, j):
    if new:
        x, y, z = 2*r+16+37*(m-j), 23*r-23-37*m, 2*r+16+37*j
        return [x, y, z, x-15, y-1, z+22]
    x, y, z = 2*r+13+35*(m-j), 23*r-6-35*m, 2*r+35*j
    return [x, y, z, x-12, y-2, z+23]


def rank(new, m):
    return (407*m+23 if new else 256*m)+Form(0, 0, 0, 1)


def bound(x, r, denominator, high):
    x.check(1)
    (2*(27*r-9)-x).check()
    if high:
        (x-denominator*r).check(1)
    else:
        (denominator*(r-1)-x).check()
    p = (x+denominator-1)*Fraction(1, denominator)
    (2*r-p).check()
    return p


def check(new):
    # For the row index j, set m = 1+j+b, with j,b >= 0 independent.
    j = Form(0, 1)
    m = Form(1, 1, 1)
    r = rank(new, m)
    d = 27*r-9
    x = row(new, r, m, j)
    extra = [3, 18, 3, 2, 24, 2] if new else [4, 16, 4, 2, 25, 2]
    shift, sub = (37, 15) if new else (35, 12)
    around = [x[2]-sub]+x+[x[0]-shift]
    price = []
    for i, u in enumerate(extra):
        (sum(around[i:i+3])-d).equals(u)
        price.append(bound(x[i], r, u, i % 2))
    for a, b in zip(price, price[1:]):
        (2*r-a-b).check()
    sum(x).equals(54*r+(24 if new else 23))
    sum(x[i]-extra[i]*r for i in [1, 3, 5]).equals(5*r+16 if new else 7*r+18)
    sum(extra[i]*r-x[i] for i in [0, 2, 4]).equals(3*r-8 if new else 6*r-5)

    # At a genuine row-to-row transition m >= j+2.
    m = m+1
    r = rank(new, m)
    x = row(new, r, m, j)
    y = row(new, r, m, j+1)
    y[0].equals(x[0]-shift)
    y[2].equals(x[-1]+sub)
    (2*r-bound(x[-1], r, 2, True)-bound(y[0], r, extra[0], False)).check()

    # Follow the exterior from the last row to the first, including wraparound.
    m = Form(1, 0, 1)
    r = rank(new, m)
    d = 27*r-9
    first, last = row(new, r, m, 0), row(new, r, m, m-1)
    if new:
        outside = [2*r+16, 23*r+24, 2*r-31, 2*r+37*m+48, first[1]-1, 2*r+1]
        actual = [37*m+50, 18, 37*m+50, 2, 34, 2]
        bounds = [50, 18, 50, 2, 34, 2]
        sum(outside).equals(54*r+34)
        (outside[0]-first[0]).equals(-37*m)
    else:
        outside = [2*r+13, d, d, 2*r-12]
        actual = [last[-1]+2*r+13, d+2*r+13, d+2*r-12, 2*r-12+first[0]]
        sum(outside).equals(58*r-17)
    outside[0].equals(last[0]-shift)
    outside[-1].equals(first[2]-sub)
    around = [last[-1]]+outside+[first[0]]
    price = [bound(last[-1], r, 2, True)]
    for i, a in enumerate(outside):
        u = sum(around[i:i+3])-d
        u.equals(actual[i])
        if new:
            (u-bounds[i]).check()
            # Variable denominators occur only at low positions.
            if i % 2:
                u.equals(bounds[i])
            price.append(bound(a, r, bounds[i], i % 2))
        else:
            (u-a).check()
            a.check(1)
            (2*d-a).check()
            price.append(Form(1))
    price.append(bound(first[0], r, extra[0], False))
    for a, b in zip(price, price[1:]):
        (2*r-a-b).check()
    print("CXIV" if new else "CXII", "all rows, joins, counts, pair bounds and totals: OK")


def identities():
    # The identities are linear in the nine widths and d for each rank,
    # and affine in r treating d as a separate variable. Test a full basis.
    for r in (0, 1):
        for s in range(10):
            a = [int(i == s) for i in range(9)]
            d = int(s == 9)
            u = [sum(a[i:i+3])-d for i in range(7)]
            v = [x-r*y for x, y in zip(a[1:], u)]
            A2 = u[0]+u[6]+2*u[3]
            C = sum(u)-A2+u[3]
            assert a[6]-a[8]-a[0]+a[2] == C-A2
            assert a[7]-a[1] == u[2]+u[5]-u[4]-u[1]
            assert v[0]+v[6]-2*sum(v) == r*(A2+2*C)-4*d-C
    for n in range(1, 101):
        weights = [0]*n
        for start in range(0, 6*n, 6):
            for i, b in enumerate([1, 2, 2, 2, 2, 2, 1]):
                weights[(start+i) % n] += b
        assert weights == [12]*n
    print("Six-layer identities: 20 basis evaluations. Cyclic weights: all periods 1..100.")


if __name__ == "__main__":
    check(False)
    check(True)
    identities()
