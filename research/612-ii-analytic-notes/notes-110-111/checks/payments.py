"""CX payments. Exhaustive small networks, also allowing half-unit moves.

The oracle enumerates every subset of demand sites and its neighbourhood
(minimum cut). It does not use the two-state dynamic program, (8) or (9).
"""
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def split(v):
    return [max(x,0) for x in v],[max(-x,0) for x in v]


@lru_cache(maxsize=None)
def unpaid(v):
    B,D = split(v)
    n = len(v)
    demands = [i for i in range(n) if B[i]]
    best = 0
    for state in product((0,1),repeat=len(demands)):
        chosen = [i for i,take in zip(demands,state) if take]
        neighbours = {(i+s)%n for i in chosen for s in (-1,1)}
        best = max(best,sum(B[i] for i in chosen)-sum(D[i] for i in neighbours))
    return best


def move(v):
    B,D = split(v)
    n = len(v)
    return tuple(min(B[i],D[(i+1)%n],max(0,
                B[i]-D[i-1],D[(i+1)%n]-B[(i+2)%n])) for i in range(n))


def apply(v,T):
    w = tuple(x-T[i]+T[i-1] for i,x in enumerate(v))
    assert sum(w)==sum(v)
    assert sum(split(v)[0])-sum(split(w)[0])==sum(T)
    return w


def trail(v,root,m):
    s = 0
    for j in range(m):
        i = (root+2*j)%len(v)
        s += v[i]-max(0,-v[i-1])
        if v[i]<=0 or s<=0:
            return False
    return True


def rounds(v):
    w = v
    n = len(v)
    limit = sum(split(v)[0])
    for j in range(limit+1):
        B,D = split(w)
        active = [i for i in range(n) if B[i]>D[i-1] and D[(i+1)%n]>0]
        for i in active:
            assert trail(v,i-2*j,j+1)
        if not active:
            loss = sum(max(0,B[i]-D[i-1]-D[(i+1)%n]) for i in range(n))
            spare = sum(max(0,D[i-1]-B[i]) for i in range(n))
            assert sum(v)==loss-spare
            if n<=6:
                assert unpaid(v)==loss
        T = move(w)
        if not any(T):
            assert not active
            return j,loss
        w = apply(w,T)
        if n<=6:
            assert unpaid(v)==unpaid(w)
    raise AssertionError("Demand bound exceeded.")


def main():
    words = choices = partial = 0
    for n in range(1,7):
        for v in product(range(-2,3),repeat=n):
            words += 1
            rounds(v)
            twice = tuple(2*x for x in v)
            caps = move(twice)
            assert unpaid(twice)==2*unpaid(v)
            for T in product(*(range(c+1) for c in caps)):
                choices += 1
                partial += int(any(0<x<c for x,c in zip(T,caps)))
                assert unpaid(apply(twice,T))==2*unpaid(v)
    print("Signed cycles",words,"simultaneous choices on half-unit grid",choices,
          "with strictly partial payment",partial)
    # The depth condition gives the optimum. It does not require that
    # the next full transfer be zero, even when j=0.
    v = (-1,1,-2,0)
    assert not any(trail(v,i,1) for i in range(len(v)))
    assert any(move(v)) and unpaid(v)==0
    # Unrestricted commitment across a contested edge can lower coverage.
    v = (-1,1,-1,1,0)
    T = (0,1,0,0,0)
    assert move(v)[1]==0 and unpaid(v)==0 and unpaid(apply(v,T))==1
    print("Early evaluation and unsafe commitment controls passed.")
    for m in [1,2,3,4,8,17,31,64,101]:
        v = (0,)+(1,-1)*(m-1)+(1,0)
        assert rounds(v)==(m-1,1)
    print("Unit-height examples through m=101 passed.")


if __name__ == "__main__":
    main()
