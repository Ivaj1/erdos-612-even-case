"""Independent checks for single-layer marks, clipping, wraparound and phase."""
from pathlib import Path
from runpy import run_path
from ast import literal_eval
import re

me = Path(__file__).resolve()
common = run_path(str(me.with_name("contacts.py")))
source = me.parents[2]/"notes-21-103/src/S"


def price(x, a, u, r, t):
    T = 2*r-1
    if t == 10:
        h, lo, rate = 5-x, 132480, 30912
        raw = 11040*a+405*h-(1890*(u-1) if h < 0 else 0)
        mult = 27
    else:
        h, lo, rate = r+4-x, 132*r*T, 360*T
        raw = 121*T*a+15*T*h-(32*T*(u-1) if h <= 0 else 0)
        mult = 8
    raw += mult*(a*a if a <= h else h*(2*a-h))
    return min(lo+rate*(r*t-x), max(lo,raw))


def test(r, t, a):
    u,E,_ = common["inspect"](r,t,a)
    n = len(a)
    A = 20 if t == 10 else r+4+(2*r-1)//6
    D = 5 if t == 10 else r-6
    rate = 30912 if t == 10 else 360*(2*r-1)
    h, B = 0, []
    for i in range(2*n+4):
        B.append(h+price(a[i%n],a[(i+1)%n],u[i%n],r,t))
        h += rate*(a[(i+1)%n]-t*r)
    for i in range(n):
        assert B[i+n]-B[i] == rate*E
        if max(a[i],a[(i+3)%n]) <= A:
            assert B[i+3] >= B[i]
    marked = [i for i,x in enumerate(a) if x <= D]
    if t == 9:
        tiny = [10*x <= 7*r-60 for x in a]
        selected = [i for i in marked if tiny[i] or not (tiny[i-1] or tiny[(i+1)%n])]
        assert all(any((i+j)%n in selected for j in (-1,0,1)) for i in marked)
        marked = selected
    bills = []
    for i,j in zip(marked,marked[1:]+[p+n for p in marked[:1]]):
        k, res = divmod(j-i,3)
        ok = j-i <= 8 if t == 10 else 64*k <= r+24
        if not res:
            ok |= all(a[m%n] <= A for m in range(i,j+1,3))
        if res == 2:
            ok |= sum(u[m%n] for m in range(i+1,j,3)) >= t*(k+1)
            ok |= t == 10 and k <= 7
        if res == 1 and t == 9:
            s = max(0,a[(i+1)%n]-a[j%n],a[(j-1)%n]-a[i])
            z = 360*sum(u[m%n]-9 for m in range(i+2,j,3))
            ok |= (z >= 0 and 165*s <= z+11*r+400 and
                   2*(121*s+10*max(0,s-r)) <= z+24*r+760)
        if ok:
            assert B[j] >= B[i]
        bills.append((j-i,B[j]-B[i]))
        if t == 10 and n == 122:
            for e in (3,10):
                assert (B[j]+2208*(e-865))//30912 == (B[i]+2208*(e-865))//30912
    if marked:
        assert sum(b for _,b in bills) == rate*E
    return bills,E


for r in [16,39,40,103,104,319,320,487,488]:
    x = r+r//4
    b = (27*r+4-x)//2
    assert test(r,9,[x,b,27*r+4-x-b]) == ([],4)
    for k in [1,2,3]:
        a = [r-6]+[54*r-18]*(3*k)
        test(r,9,a)
    w = [1,r-6,54*r-18,54*r-18,54*r-18]
    test(r,9,w)
    test(r,9,w[::-1])
print("Nine, lane and window changes at 40, 104 and 488 checked.")
for q in (15,16):
    for k in ((5,8,19,21,59) if q == 15 else (20,25,26,57,90)):
        r,a = common["cliff"](k,q)
        costs,E = test(r,9,a)
        assert [j for j,_ in costs] == [3*k+1,7] and E == 196*r-76-(q+1)*k > 0
        if q == 16:
            assert costs[0][1] == (26*k-1)*(-72*k-950)+160*(288*k+10) < 0
        else:
            assert min(b for _,b in costs) >= 0
        assert test(r,9,a[5:]+a[:5])[1] == E
        print("q k E and local bills",q,k,E,costs)
assert test(12,10,[20,172,173]) == ([],5)
for size in range(1,10):
    # Two adjacent small widths are admissible between suitably thick walls.
    a = [5]+[700]*(size-1)+[5,700,700,700]
    for i in range(len(a)):
        bills,E = test(12,10,a[i:]+a[:i])
        assert E > 0 and sorted(d for d,_ in bills) == sorted([size,4])
print("Twelve, all rotations of gaps 1 through 9 and the width-20 lane passed.")

txt = (source/"SlateTie.lean").read_text()
arcs = literal_eval(re.search(r"def packet12 : List Arc := (\[.*?\])\s*\n\n",txt,re.S)[1]
                    .replace("⟨","(").replace("⟩",")"))
word = []
for (left,right,rows),nxt in zip(arcs,arcs[1:]+arcs[:1]):
    m,rem = divmod(336-right-nxt[0],14)
    assert not rem and m == 13
    word += common["path"](350,5,5+left,rows+[(1,15,15)]*m)[1:]
assert len(word) == 122
costs,E = test(12,10,word)
assert E == 0 and [x for x in costs if x[0] != 3] == [(16,8832),(28,-8832)]
print("CI, 122 layers, raw changes 8832 and -8832, both rounded to zero for phases 3 and 10.")
