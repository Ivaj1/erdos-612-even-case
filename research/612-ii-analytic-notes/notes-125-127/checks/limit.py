"""Check the rank-150 obstruction without calling the supplied test programs."""
from fractions import Fraction as Q
from pathlib import Path
from ast import literal_eval
from runpy import run_path
import re

root = Path(__file__).resolve().parents[1]
poly = run_path(str(root/"checks/polygons.py"))


def check(r,t,a):
    n,d = len(a),t*(3*r-1)
    assert n > 0 and min(a) >= 1 and max(a) <= 2*d
    u = [x+y+z-d for x,y,z in zip(a[-1:]+a[:-1],a,a[1:]+a[:1])]
    assert min(u) > 0
    k = [1+(x-1)//v for x,v in zip(a,u)]
    assert max(k) <= 2*r
    for i in range(n):
        j = (i+1)%n
        assert Q(a[i],u[i])+Q(a[j],u[j]) <= 2*r
        b,c = (a[w]-(2*r-k[i])*u[w] for w in [i-1,j])
        assert all(a[i]+z <= k[i]*u[i] for z in [0,b,c,b+c])
    E = sum(a)-n*r*t
    assert 3*E == sum(u)-n*t
    return E,u,k


for r in (200,201,249,250,10**18):
    for n in (1,2,3,7,30):
        assert check(r,8,[8*r]*n) == (0,[8]*n,[r]*n)
print("Equality including periods 1 and 2, both thresholds and large ranks OK")

r,h = 150,12900000
a = [7184,7184,1,1080,2520,6,1067,7184,7184]
E,u,k = check(r,8,a)
assert E == 22610 and u == [17960,10777,4673,9,14,1,4665,11843,17960]
assert k == [1,1,1,120,180,6,1,1,1]
assert [i for i in range(9) if 2*(a[i]+a[(i+1)%9]) < 3592] == [2,5]
c = r*(sum(u[3:6])-24)+8-u[4]
assert c == -6

# Check all printed affine Y witnesses against the unprojected inequalities.
# On a single band the residuals are affine, so both integer endpoints suffice.
pieces = (root/"src/AspenPieces.lean").read_text().split("theorem piece")[1:]
assert len(pieces) == 18
area = pos = 0
for i,block in enumerate(pieces):
    number,left,right,cost = map(int,re.findall(r"\d+",block.split("≤rate")[0]))
    assert number == i and pos == left < right
    if i == 17:
        assert (left,right,cost) == (56000*r,10610000,1800)
    else:
        text = block.split("View 150 12900000 j ")[1].split(" :=")[0]
        n,m,b,p,q,w = map(int,re.findall(r"-?\d+",text))
        assert n > 0 and (p,q,w) in poly["triples"]
        (tilt,offset), = [(v,f) for l,t,v,f in poly["bands"](200)
                          if l*r <= left < right <= t*r]
        for j in (left,right-1):
            Y = Q(m*j+b,n)
            K = min(3900*j,3000*j+12600000*r,1800*j+46200000*r)
            assert K == 300*(tilt*j+offset*r)
            assert Y >= 0 and j+2*Y <= 120000*r
            assert 3000*(h-1) <= 3000*(j+5*Y)+K
            for z,coeff in [(p,q-p),(w,-w)]:
                err = max(0,z*(8-z),z*(8-q)-(q-p)*(q-w))
                assert coeff*j+(q-2*z)*Y <= r*(10000*z*(2*q-24)+50*err)
        s,loss = 2*q-p-w,24-p-q-w
        assert (cost-1)*s < max(45000*loss,300*tilt*s+3000*(q-w-4*(q-p)+15*loss))
    area += cost*(right-left)
    pos = right
head,_ = poly["integral"](200,h,r)
assert head == 43218273582 and area == head+1800*(pos-56000*r) == 47196273582


def wall(A,B):
    U = 12*r-14-A-B
    return (r-4)*max(0,Q(U,12),Q(9*U-2*r,99),Q(4*U-5*B,44))


A,B = a[6],a[5]
D,I = 10000*(A-B),10000*(A+4*B)-3000*max(0,A-8*r)
H = I+Q(min(3900*D,3000*D+12600000*r,1800*D+46200000*r),3000)
assert D == pos and h <= H == 19586000 and h <= 180000*r
mass = area+3000*(h-H)
raw = Q(A-B,3)+Q(3*r-1,1350000000)*mass
cap = wall(A,B)
assert mass == 27138273582 and raw == Q(2110422473053,225000000) > cap
margin = cap-wall(a[3],a[2])-c
assert margin == Q(643,22)
print("t=8 r=150, pieces, area, mass, excess over cost at least, surplus",
      len(pieces),area,mass,margin,E)

# Controls at t=10 use the old Lean arc lists, inverting the triple equation.
for r in range(10,17):
    name = "SlateTie" if r == 12 else f"SlateAt{r}"
    lean = (root.parent/"notes-21-103/src/S"/(name+".lean")).read_text()
    raw = re.search(rf"def packet{r} : List Arc := (\[.*?\])\s*\n\n",lean,re.S)[1]
    packet = literal_eval(raw.replace("⟨","(").replace("⟩",")"))
    word,d = [],10*(3*r-1)
    for (x,y,rows),nxt in zip(packet,packet[1:]+packet[:1]):
        k,rest = divmod(d-14-y-nxt[0],14)
        assert k >= 0 and not rest
        v = [5,5+x]
        for triple in rows+[(1,15,15)]*k:
            for z in triple:
                v.append(d+z-v[-1]-v[-2])
        assert v[-1] == 5
        word += v[1:]
    E,_,_ = check(r,10,word)
    assert E == (0 if r == 12 else -1)
    print("CI controls, rank period surplus",r,len(word),E)
