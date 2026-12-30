"""Rebuild modular orbits and interval sums from the manuscripts, with exact rationals."""
from fractions import Fraction as Q
from itertools import groupby
from math import gcd
from pathlib import Path
from runpy import run_path
import re

me = Path(__file__).resolve()
common = run_path(str(me.with_name("contacts.py")))


def price(t,r,A,B,angle=True):
    U = Q(3*t*r,2)-2*t+2-A-B
    flat = (r-3-int(t == 9 and r == 16))*max(0,U)/Q(12 if t == 8 else 14)
    if t == 8 or not angle:
        return flat
    z = (r-4)*((U-Q(3*r,28))/13+max(0,U-13*B)/Q(80))
    return max(flat,Q((168*z)//1,168))


def reserve(t,r,A,B):
    return Q(r-1,10)*max(0,Q(3*t*r,2)-2*t+2-A-B+max(0,Q(B,r)-2))


def orbits(cut):
    # Split the permutation into gcd(N,3) orbits. Rotate each at a missing mark.
    n = len(cut)
    g = gcd(n,3)
    for base in range(g):
        v = [(base+3*j)%n for j in range(n//g)]
        if all(cut[i] for i in v):
            yield True,v
        else:
            start = next(j for j,i in enumerate(v) if not cut[i])
            for marked,part in groupby(v[start:]+v[:start],key=cut.__getitem__):
                if marked:
                    yield False,list(part)


def simple(t,r):
    assert r >= 26
    if t == 8:
        return Q(r*r-22*r+25,12)
    return Q(min(3*r*r-11*r+566,9*r*r-235*r+232),84)


def balance(t,r,a):
    u,E,_ = common["inspect"](r,t,a)
    n = len(a)
    d = t*(3*r-1)
    target = (3*r-1)*E
    cut = [2*(a[i]+a[(i+1)%n]) < d for i in range(n)]
    def state(i):
        return a[(i+1)%n],a[i]
    def side(i,j):
        v = 1-Q(a[i],r*u[i])
        return u[i]*v*v+Q(2*(a[i]+a[j])-d,r)*v
    # Allocate the two oriented contributions to each edge directly.
    rho = Q(2*(r+1),r*r)
    f = [side(i,(i+1)%n)/rho for i in range(n)]
    b = [side((i+1)%n,i)/rho for i in range(n)]
    edge = [x+y for x,y in zip(f,b)]
    assert sum(edge) == target
    assert all(cut[i] or e >= 0 for i,e in enumerate(edge))
    raw = 0
    m = []
    charge = []
    risky = []
    def arm(L,x,p,q,w):
        return w == 1 and 13 <= q <= 18 and p >= 5 and p+q <= 23 and L <= r-6 and x > 4*r+L+2
    for i in range(n):
        j,k,l = [(i+z)%n for z in range(1,4)]
        x,L = state(i)
        R,z = state(l)
        p,q,w = u[j],u[k],u[l]
        m.append(p+q+w-3*t)
        c = r*m[-1]+t-q
        charge.append(c)
        risky.append(arm(L,x,p,q,w) or arm(R,z,w,q,p))
        if cut[i] and cut[l]:
            assert c == b[i]+edge[j]+edge[k]+f[l]
            raw += c
        elif cut[i]:
            h = reserve(t,r,L,x)
            assert h <= b[i]+edge[j]+edge[k]/2
            raw += h
        elif cut[l]:
            h = reserve(t,r,R,z)
            assert h <= f[l]+edge[k]+edge[j]/2
            raw += h
    assert raw <= target

    M = H = K = oldRuns = closed = 0
    endpoint = flat = integral = 0
    seen = set()
    for ring,v in orbits(cut):
        assert seen.isdisjoint(v)
        seen.update(v)
        if ring:
            closed += 1
            assert sum(charge[i] for i in v) >= 0
            continue
        steps = v[:-1]
        oldRuns += any(m[i] <= 0 for i in steps)
        K += sum(risky[i] for i in steps)
        low = [k for k,i in enumerate(steps) if m[i] <= int(r == 16)]
        if not low:
            continue
        i,j = low[0],low[-1]+1
        # Include every step between the two low ones, exactly once.
        inside = steps[i:j]
        M += 1
        H += sum(m[l] for l in inside)
        integral += sum(charge[l] for l in inside)
        for A,B in (state(v[i]),state(v[j])[::-1]):
            W = price(t,r,A,B)
            assert 0 <= W <= reserve(t,r,A,B)
            g = W-Q(A-B,3)
            endpoint += g
            integral += W
            flat += price(t,r,A,B,False)-Q(A-B,3)
            if r >= 26:
                assert g >= simple(t,r) > 0
    assert len(seen) == sum(cut)
    full = Q(3*r-1,3)*H+endpoint
    assert integral == full <= raw <= target
    if r >= 26:
        assert Q(3*r-1,3)*H+2*M*simple(t,r) <= full
        if H >= 0:
            assert E >= 0
    if t == 8 and r >= 200:
        assert Q(r*(r-4),198)*oldRuns-r*K <= target
    return M,H,full,flat+Q(3*r-1,3)*H,E,K,closed


def walls(t,r,B,X,steps):
    d = t*(3*r-1)
    return [2*d,2*d]+common["path"](d,B,X,steps)+[2*d,2*d]


def variations(t,r,a):
    v = balance(t,r,a)
    for w in (a[::-1], a[3:]+a[:3], a[-1:]+a[:-1]):
        assert balance(t,r,w) == v
    return v


for t in (8,9):
    for r in (16,17,25,26,200,320):
        d = (3*r-1)*t
        assert variations(t,r,[1,1,d+2*r])[-1] == 1
        assert variations(t,r,[r*t])[:2] == (0,0)
        if d%2 == 0:
            # At exact equality the cut is unmarked.
            assert variations(t,r,[d//2-1,1,2*d])[-1] == 0
    for r in (16,17):
        b,x,p,q,w = (16,32,8,12,5) if t == 8 else (7,14*r-28,14,13,1)
        z = variations(t,r,walls(t,r,b,x,[(p,q,w)]))
        assert z[:2] == ((1,1) if r == 16 else (0,0))
        print("Single step m=1, t r M H",t,r,*z[:2])
a = walls(9,320,1,35,[(2,14,10),(14,14,14),(10,14,2)])
v = variations(9,320,a)
assert v[:2] == (1,13)  # -1 + 15 - 1
assert balance(9,320,a*2)[:2] == (2,26)
print("Two losses enclosing a positive step, M H",*v[:2])

for h in (6,7,17,100):
    r = 100*h
    a = walls(8,r,75*h,900*h,[(10,13,1)]*h)
    M,H,F,_,E,K,_ = variations(8,r,a)
    assert (M,H,E,K) == (1,0,15368*h-64,h)
    assert 198*K > (r-4)*M and F > 0
    print("Myrtle t=8, h M H K E",h,M,H,K,E)
r,a = common["cliff"](25,16)
M,H,F,_,E,_,_ = variations(9,r,a)
assert (r,M,H,F,E) == (325,1,-75,Q(1003047,7),63199)
assert Q(3*r-1,3)*H+2*M*simple(9,r) == -16877
print("CXIX, simplified and oriented bounds", -16877, F)

# Read the published 11 rows, including their two claimed margins.
s = next((me.parents[1]/"notes").glob("124-*.md")).read_text()
rows = [list(map(int,re.findall(r"\d+",v))) for v in s.splitlines() if re.match(r"^\| \d+,",v)]
assert len(rows) == 11
x,b = 15400,1
first = []
for p,q,w,n,X,B,e,f in rows:
    assert (x,b) == (X,B) and w <= p < q
    x,b = X+n*(w-q),B+n*(q-p)
    # Evaluate the unexpanded two quotient inequalities at the two extreme steps.
    assert X <= 2000*p and b <= 2000*w
    assert p*q*3998-q*X-p*(53991+p-X-B) == e >= 0
    assert w*q*3998-q*b-w*(53991+w-x-b) == f >= 0
    first.extend([(p,q,w)]*n)
assert (len(first),x,b) == (842,4658,4658)
assert sum(sum(s)-27 for s in first) == -834 and sum(s[1]-9 for s in first) == 4855
for h in (1,3):
    half = [s for s in first for _ in range(h)]
    a = walls(9,2000*h,h,15400*h,half+[s[::-1] for s in half[::-1]])
    M,H,F,flat,E,_,_ = balance(9,2000*h,a)
    assert (len(a),M,H,E) == (5052*h+6,1,-1668*h,333712*h-72)
    assert 168*flat == -3696000*h*h-3234408*h+1152 < 0
    assert 260*168*F >= 32597904000*h*h-1030745568*h+499450 > 0
    print("Oriented example h M H E flat corrected",h,M,H,E,flat,F)


def oriel(r,A,B):
    # The obstacle in CXXII uses only the first and the last affine branches.
    assert A >= 5*r and 0 < B <= r
    diff = Q(7145424*r,9900000)-Q(277*B,1000)
    G = max(0,Q(94*r,5)-A-min(4*B,3*B+2*r,2*B+5*r))/Q(18)
    U = Q(27*r,2)-16-A-B
    V = max(0,min(max(U/12,(U-Q(3*r,50))/11),(U+2*max(0,Q(5*r,4)-B))/12))
    return min(Q(A-B,3)+Q(3*r-1,3)*min(diff,G),(r-6)*V)


for r in (320,321,1031,10**9):
    d,n = 27*r-9,r-5
    a = [2*d,2*d,n-2,12*n,14*(r+5),n,12*n-13,2*d,2*d]
    u,E,counts = common["inspect"](r,9,a)
    assert u[3:6] == [12,14,1] and E == 175*r-147
    assert counts == [1,1,1,n,r+5,n,1,1,1]
    assert [i for i in range(len(a)) if 2*(a[i]+a[(i+1)%len(a)]) < d] == [2,5]
    gap = oriel(r,a[6],a[5])-oriel(r,a[3],a[2])+5
    assert gap == Q(11*r-6,12) > 0
    assert 0 < reserve(9,r,a[3],a[2])+reserve(9,r,a[5],a[6])-5 <= (3*r-1)*E
    assert variations(9,r,a)[:2] == (1,0)
    print("Oriel t=9, r local shortfall and E",r,gap,E)
