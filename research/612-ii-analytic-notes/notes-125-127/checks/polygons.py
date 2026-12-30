"""Independent check of the fixed arithmetic in CXXV and CXXVII, Python 3.10+."""
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

# Enumerate a cube and filter with the literal inequalities on m and s.
triples = []
for p, q, w in product(range(1, 27), repeat=3):
    m = p+q+w-24
    if m > 2 or 2*q <= p+w:
        continue
    if q >= (13 if m <= 0 else 11 if m == 1 else 10):
        triples.append((p, q, w))
assert len(triples) == 431 and len(set(triples)) == 431


def bands(rank):
    # Recover the two breaks from the three lines defining K.
    slopes = (3900, 3000, 1800)
    intercepts = {250: (0, 9000000, 45000000), 200: (0, 12600000, 46200000)}[rank]
    knots = [0]
    for i in range(2):
        x, rem = divmod(intercepts[i+1]-intercepts[i], slopes[i]-slopes[i+1])
        assert rem == 0
        knots.append(x)
    knots.append(56000)
    for i, (slope, intercept) in enumerate(zip(slopes, intercepts)):
        assert intercept % 300 == 0 and slope % 300 == 0
        yield knots[i], knots[i+1], slope//300, intercept//300


def planes(p, q, w, rank, k, shift, h, r):
    # Work in j,Y coordinates. For the common recurrence r=1 means X,Z instead.
    # Retain the exact 10 for the unscaled test at rank 150, and 1 in (14).
    u, v = q-w, q-p
    def budget(a):
        err = max(a*(8-q)-u*v, a*(8-a), 0)
        return r*(10000*a*(2*q-24) + (10000//rank)*err)
    return ((-1, 0, 0), (0, -1, 0), (1, 2, 120000*r),
            (v, q-2*p, budget(p)), (-w, q-2*w, budget(w)),
            (-10-k, -50, shift*r-10*h+(1 if r == 1 else 10)))


def vertices(lines):
    # The first three half-planes make the feasible set bounded.
    # All extreme points, including a point or either end of a segment,
    # lie on two nonparallel bounding lines. Keep homogeneous integers.
    for (a,b,c), (d,e,f) in combinations(lines,2):
        det = a*e-b*d
        if not det:
            continue
        x,y = c*e-b*f, a*f-c*d
        if det < 0:
            x,y,det = -x,-y,-det
        if all(A*x+B*y <= C*det for A,B,C in lines):
            yield Fraction(x,det)


def strips(rank,h,r=1):
    for lo,hi,k,shift in bands(rank):
        if h <= 110000*r:
            yield lo*r,hi*r,300*k-1000
        for p,q,w in triples:
            m,u,v = p+q+w-24,q-w,q-p
            s = u+v
            low = max(-45000*m, 300*k*s+3000*(u-4*v-15*m))
            if low <= 0:
                continue
            g = (low+s-1)//s
            assert 0 < g <= 18000 and s*(g-1) < low <= s*g
            xs = list(vertices(planes(p,q,w,rank,k,shift,h,r)))
            if xs:
                # Cover all floors of X in the projected segment. In the exact
                # test we need the integers j themselves, starting at ceil(min).
                left = min(xs)//1 if r == 1 else -((-min(xs))//1)
                right = max(xs)//1+1
                left, right = max(lo*r,left), min(hi*r,right)
                if left < right:
                    yield left,right,g


def integral(rank,h,r=1):
    # Partition at every endpoint. On each half-open interval the maximum
    # is constant. Evaluate directly without pruning, heap or recursion.
    rows = list(strips(rank,h,r))
    cuts = sorted({0,56000*r} | {x for a,b,g in rows for x in (a,b)})
    total = sum((y-x)*max((g for a,b,g in rows if a<=x<b),default=0)
                for x,y in zip(cuts,cuts[1:]))
    return total,len(rows)


def run():
    print("Candidate triples",len(triples))
    for rank,name,cap,n,last,inc in [(250,"Alder",182600,47,180027,532),
                                      (200,"Aspen",182500,67,180903,432)]:
        path = Path(__file__).resolve().parents[1]/"src"/(name+"Exact.lean")
        groups = [tuple(map(int,g)) for g in re.findall(
            r"theorem cell\d+ : climb (\d+) (\d+)=(\d+) := by decide \+kernel",path.read_text())]
        print(name,"bands",list(bands(rank)))
        b = [0]
        print("iteration lower_bound area active_intervals next_lower_bound")
        for i in range(n):
            a,c = integral(rank,b[-1])
            z = (3000*cap-a)//3000
            assert 3000*z+a <= 3000*cap < 3000*(z+1)+a
            assert b[-1] <= 180000 and b[-1]<z
            print(i+1,b[-1],a,c,z)
            b.append(z)
        i = 0
        for start,count,end in groups:
            assert b[i] == start
            i += count
            assert b[i] == end
        assert i == n and b[-1] == last > 180000
        assert min(y-x for x,y in zip(b,b[1:])) == inc
        print(name,"groups",len(groups),"iterations",i,"min increase",inc,"final",b[-1])


if __name__ == "__main__":
    run()
