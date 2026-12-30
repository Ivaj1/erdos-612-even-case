"""Exact word checks in the audit. No dependency on the supplied controls."""
from itertools import chain

if not __debug__:
    raise RuntimeError("Enable assertions")


def inspect(r, t, a):
    """Check all four subsets of neighbour claims at every position."""
    d = (3*r-1)*t
    assert a and min(a) >= 1 and max(a) <= 2*d
    n = len(a)
    u = [sum(v)-d for v in zip(a[-1:]+a[:-1], a, a[1:]+a[:1])]
    assert min(u) >= 1
    count = [1+(x-1)//p for x,p in zip(a,u)]
    assert max(count) <= 2*r
    for i, (x,p,k) in enumerate(zip(a,u,count)):
        j = (i+1) % n
        assert x*u[j] + a[j]*p <= 2*r*p*u[j]
        l, h = (a[k0]-(2*r-k)*u[k0] for k0 in (i-1,j))
        assert x+max(0,l,h,l+h) <= p*k, (i,x,p,k,l,h)
    E = sum(a)-n*r*t
    assert sum(u)-n*t == 3*E
    return u, E, count


def path(d, left, x, steps):
    """Invert the triple equation with successive prescribed excesses."""
    v = [left,x]
    for e in chain.from_iterable(steps):
        v.append(d+e-v[-1]-v[-2])
    return v


def cliff(k, q):
    r = (26 if q == 15 else 13)*k
    d, h = 27*r-9, r-6
    x = h+(q-4)*k
    v = path(d,h,x,[(4,q,4)]*k)
    assert v[-2:] == [x,h]
    cap = [2*d,2*d,d+1-x-h]
    return r, cap+v+cap[::-1]
