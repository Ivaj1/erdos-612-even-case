"""Evaluate the two families and the wider marking rule from raw widths."""
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("windows.py")))
nine, gaps = tools["nine"], tools["gaps"]


def local(r, a, i, j):
    # Original CXVII rule, with no use of the two-step reserve at j.
    assert a[i] == a[j] < min(a[i+1:j]) and a[j+2] > a[j]
    U = 28*(2*r-1)
    def price(v):
        x = a[v+1]
        m = min(x, r+4-a[v])
        return U*x + 2*m*(2*x-m)
    return 3*U*(sum(a[i+1:j+1])-9*r*(j-i))+price(j)-price(i)


for r in (30, 100):
    d = 27*r-9
    for h in (r-1, r-6):
        x = h+11
        z = d+1-h-x
        a = [2*d,2*d,z,h,x,d+15-2*x,x,h,z,2*d,2*d]
        w, e = nine(r, a)
        value = local(r, a, 3, 7)
        assert (value < 0) == (h == r-1) and e > 0
        assert w == (11 if h == r-1 else 3)
        print("Distance 4, r D W E numerator", r, h, w, e, value)

for k in (5, 6, 7, 10, 23, 59, 333, 1109):
    r = 26*k
    d, h = 27*r-9, r-6
    # Reconstruct symmetrically by prescribing two progressions.
    rise = list(range(h+11, h+11*k+1, 11))
    z = d+1-h-rise[-1]
    a = [2*d,2*d,z,h]
    for x, y in zip(reversed(rise), rise):
        a.extend((x, d+15-x-y, y))
    a.extend(a[3::-1])
    w, e = nine(r, a)
    edges = gaps([x <= h for x in a])
    assert edges == [(3, 3*k+4), (3*k+4, 3*k+11)]
    assert (len(a), w, e) == (3*k+8, 3*k, 196*r-76-16*k)
    i, j = edges[0]
    U, lam = 28*(2*r-1), (2*r-8)//3
    fee = local(r, a, i, j)
    assert sum(a[i+1:j+1])-9*r*(j-i) == 6*k+h-9*r
    assert fee == U*(-4*k-8)+40*(24*r+10-22*k) < U*(-4*k+10) < 0
    assert fee+60*U*(j-i-4)-lam*(j-i) >= 0 and e > 0
    print("Long gap, k distance W E numerator", k, j-i, w, e, fee)

for r, k in ((16, 1), (17, 2), (37, 5), (121, 7)):
    w = 3*k-1
    for triples in (7200*k, 2400*w-1, 2400*w, 2400*w+1):
        a = [r-5,13*r+5,13*r+6]*k + [r-6,13*r+5,13*r+6]*(triples-k)
        # Keep the long gap across the boundary.
        assert nine(r, a) == (w, 5*triples+k)
        assert max(j-i for i, j in gaps([x <= r-6 for x in a])) == 3*k+3
        print("Sparse r k N W N-7200W", r, k, len(a), w, len(a)-7200*w)
