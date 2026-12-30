"""Read the printed knots and slopes. Check the Lean affine branches and small simplices."""
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[1]
for t, module, note, unit, denom, scale, q0, w0, count, margins in [
    (9,"Oriel",122,100,1000,9900000,14,2,73,[348,0,3,2,708,1767,3010,4651,6280]),
    (8,"Myrtle",123,420,10000,92400000,13,1,95,[0,0,804,6342,10748,25211,42938,64583,90000])]:
    section = next((root/"notes").glob(f"{note}-*.md")).read_text().split("## 2.")[1]
    arrays = [list(map(int,re.findall(r"\d+",s))) for s in section.split("$$")[1::2]
              if re.fullmatch(r"[\s.,\d\\]+",s)]
    knots, slopes = arrays[:2]
    assert len(slopes) == len(knots)+1 and slopes[-1] == 0
    assert sorted(set(knots)) == knots and sorted(set(slopes),reverse=True) == slopes
    slope = [Q(s*scale,denom) for s in slopes]
    offset = [0]
    for i, knot in enumerate(knots):
        offset.append(offset[i]+Q(knot,unit)*(slope[i]-slope[i+1]))
    lean = (root/f"src/{module}Line.lean").read_text().split("def F ")[1].splitlines()[0]
    assert list(zip(slope,offset)) == [(int(m),int(b)) for m,b in re.findall(r"(\d+)\*x\+(\d+)\*r",lean)]
    def f(x):
        return slopes[bisect_left(knots, unit*x)]
    raw, checks = 0, {q:[] for q in range(q0,q0+9)}
    for p,q,w in product(range(w0,w0+9),range(q0,q0+9),range(w0,w0+9)):
        m = p+q+w-3*t
        if m >= 0:
            continue
        raw += 1
        h,J = 2*q-3*t, q-p-w
        if p < w or (t == 9 and w*h < J):
            continue
        checks[q].append((q-w)*f(Q(p*h,J))+(q-p)*f(Q(w*h,J))+denom*m)
    assert raw == 165 and sum(map(len,checks.values())) == count
    assert [min(z) for z in checks.values()] == margins
    print(t, "branches, simplex, retained, minimum slacks by q",len(slopes),raw,count,margins)

# CXXIV, section 3. Enumerate the finite exceptional list before using pair inequalities.
exceptions = set()
for m in (1,2,3):
    for q in range(13-m,26+m):
        for p in range(1,27+m-q):
            w = 27+m-p-q
            b = 3360*(p-w)+546*max(0,q-w+14*(p-q))
            if b > 43680*m or 13*b > 43680*(17*m+9-q):
                exceptions.add((p,q,w))
assert exceptions == {(19,10,1),(16,11,2),(17,11,1),(13,12,3),(14,12,2),(15,12,1),(14,13,1)}
print("Nine, seven exceptional triples before endpoint tests",sorted(exceptions))
