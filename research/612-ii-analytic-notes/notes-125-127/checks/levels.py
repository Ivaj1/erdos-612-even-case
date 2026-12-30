"""CXXVI. Alternative finite checks for the abstract lemma and its units."""
from fractions import Fraction as Q
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def join(a,b):
    # Iterate along the common list, tracking the first feasible stopping cost.
    assert len(a) == len(b) and a[-1] <= b[-1]
    low,best,dual,prefix = a[0], min(a[0],b[0]), a[0], b[0]
    for x,y in zip(a[1:],b[1:]):
        low = min(low,x)
        best = max(best,min(low,y))
        dual = min(dual,max(prefix,x))
        prefix = max(prefix,y)
    assert best == dual
    return best


# At every binary threshold the two entries are either low or high.
# Check all lists up to five levels and all zero-cost monotone comparisons.
nodes = []
for size in range(1,6):
    for bits in product((0,1), repeat=2*size):
        if bits[-2] > bits[-1]:
            continue
        a,b = bits[::2],bits[1::2]
        price = join(a,b)
        assert bool(price) == any(all(a[:j+1]) and b[j] for j in range(size))
        nodes.append((sum(x<<i for i,x in enumerate(bits)), 2*size, price))
count = 0
for mask,n,p in nodes:
    for dest,m,q in nodes:
        if not (dest & ~mask & ((1<<min(m,n))-1)):
            assert q <= p
            count += 1
print("Binary states and admissible directed comparisons",len(nodes),count)
assert len(nodes) == 1023

# Test the two examples at a non-integral scale.
z = Q(23,7)
assert join([z,3*z],[z,4*z]) == join([z],[z]) == z
assert max(min(z,z),min(3*z,4*z))-z == 2*z
M,F = [0,0,z],[z,0,0]
assert max(x+y for x,y in zip(M,F)) == z
assert sum(max(M[i+1]-M[i],F[i]-F[i+1]) for i in [0,1]) == 2*z
print("Offset and separate-slope cost", z, 2*z)

# Units of the written application to nine. Check both the 2945-scaled
# integer adjustment of Spire and the rational expression in the note.
u = 675*factorial(54)
cells = cuts = 0
for r in (2000,2001,10**9+7):
    rho = 2945*u*r
    for L,dx in product([1,r//20,r,2*r,5*r,8*r], [0,1,3*r,5*r,7*r,17*r//2]):
        x = L+dx
        extra = max(0,min(Q(12,31)*(x-12*L-Q(18*r,5)),
                          Q(12,19)*(x-6*L-6*r+18),x-Q(33*r,5)-1))
        adj = max(0,min(228*(5*x-60*L-18*r),1860*(x-6*L-6*r+18),589*(5*x-33*r-5)))
        assert 2945*extra == adj
        X = 1000*2945*u*dx
        Y = 1000*u*(2945*(2*x+13*L)+adj)
        beta = (max(49000*rho-5*X,43000*rho-Q(14*X,5),25000*rho)-Y)/Q(1000)
        assert beta.denominator == 1 and beta <= 49*rho and 0 <= X <= 8500*rho
        beta = int(beta)
        h = min(63*rho+1,49*rho-beta)
        for i in {0,63*rho,46*rho,h-1,h,h+1}:
            if not 0 <= i <= 63*rho:
                continue
            b = 49*rho-i
            floor = (49000*rho-5*X <= Y+1000*b and
                     215000*rho-14*X <= 5*(Y+1000*b) and
                     25000*rho <= Y+1000*b)
            assert floor == (i <= h)
            crest = max(49000000*rho-5000*X,43000000*rho-2800*X,25000000*rho)-1000000*b
            assert crest-1000*Y == 1000000*(beta-b)
            if i == h:
                assert crest == 1000*Y
        assert (h == 63*rho+1) == (beta < -14*rho)
        cells += 1
    for s in range(1,55):
        v,rem = divmod(u,s)
        assert not rem and v % 675 == 0
        for dx in range(s+1):
            L,z = 37,19
            endpoint = 15*1000*2945*v*((s-dx)*L+dx*z)
            assert (49000*rho-endpoint)%1000 == 0
            assert endpoint == 15000*2945*u*(L+Q(dx,s)*(z-L))
            for theta,m in product((37,51),(-1,-5)):
                debt = 1000000*theta*2945*v*dx*(-m)
                assert Q(debt,1000000*theta*2945*u) == -Q(m*dx,s)
            cuts += 1
print("Coordinate examples and fractional normalizations",cells,cuts)
print("These unit tests do not check arbitrary paths or discharge the earlier band hypotheses.")
