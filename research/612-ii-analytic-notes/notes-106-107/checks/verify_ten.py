"""Read the CVI tables, check them against Lean and reconstruct periods from excesses."""
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
root = Path(__file__).resolve().parents[1]
paper = (root / "notes/106-reparto-local-y-diez-desde-130.md").read_text()
blocks = re.findall(r"^~~~\n(.*?)^~~~$", paper, re.M | re.S)
rows, A, U = [[[int(s) for s in row.split()] for row in block.splitlines()
               if re.match(r"^\s*-?\d", row)] for block in blocks[:3]]
L = 100000
assert len(rows) == len(A) == len(U) == 12
assert all(len(row) == 12 for row in A)
assert all(len(u) == i+1 and u[-1] == L for i, u in enumerate(U))
assert [v[0] for v in rows] == list(range(1, 13))
types = [tuple(v[1:4]) for v in rows]
assert all(1 <= w <= p and p+w <= q for p, q, w in types)
D = [2*q-p-w for p, q, w in types]
G = [30-p-q-w for p, q, w in types]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def terms(coeffs, variable):
    def one(i, v):
        sign = "+" if v > 0 else "-"
        return sign + (str(abs(v))+"*" if abs(v) != 1 else "") + variable + str(i)
    return "".join(one(i, v) for i, v in enumerate(coeffs, start=1) if v)


def compare_sources():
    pick = (root / "src/FirPick.lean").read_text()
    band = (root / "src/FirForms.lean").read_text()
    ten = (root / "src/FirTen.lean").read_text()
    assert types == [tuple(map(int, v)) for v in
                     re.findall(r"apply series \(p:=(\d+)\) \(q:=(\d+)\) \(w:=(\d+)\)", ten)]
    count_expr = []
    for i, row in enumerate(A):
        a, b = rows[i][4:]
        triangular = [c*L**(i-1-j) for j, c in enumerate(U[i][:-1])]
        rhs = f"{L**i}*({b}*(r-130){a:+})" + terms(triangular, "e")
        assert f":=choose {L**(i+1)} ({rhs}) (by decide)" in pick
        count_expr.append((("r+2" if i == 0 else "") + terms(row, "z")).lstrip("+"))
        slope = dot(row, [v[5] for v in rows]) + L*(i == 0)
        intercept = dot(row, [v[4] for v in rows]) + L*132*(i == 0)
        errors = [dot(row, [u[j] if j < len(u) else 0 for u in U]) for j in range(12)]
        rhs = f"{L**12}*({slope}*(r-130)+{intercept})" + terms(errors, "w.c")
        assert f"{L**13}*s.c{i+1}={rhs}\n" in band.replace(" ∧\n", "\n")
    assert "let s : Vector:=⟨"+",".join(count_expr)+"⟩" in pick
    J = [v+14*w for v, w in zip(D, G)]
    assert J[0] == 36 and [dot(J, col) for col in zip(*A)] == [-21]+[0]*11
    print("CVI: paper tables match FirPick, FirForms.band and FirTen. Congruence verified.")


def scaled_forms(rank, n, unit):
    # rank and the counts are multiplied by the common scale 'unit'.
    d = 30*rank-10*unit
    distance, gain = dot(D, n), dot(G, n)
    x, b = distance+5*unit, 5*unit
    for (p, q, w), count in zip(types, n):
        after, end = x-(q-w)*count, b+(q-p)*count
        y0, y1 = d+p*unit-x-b, d+w*unit-after-end
        yield "count", count-unit
        yield "cap", p*rank-x
        yield "cap", w*rank-end
        yield "center", y0-unit
        yield "left", 2*p*q*rank-q*x-p*y0-(p-1)*(q-p)*unit
        yield "right", 2*w*q*rank-q*end-w*y1-(w-1)*(q-w)*unit
        x, b = after, end
    assert x == b
    yield "closure", distance-56*unit
    yield "closure", 15*rank-12*unit-distance
    yield "closure", distance+14*gain-15*rank+74*unit


def uniform():
    # Each form is affine in r-130 and in twelve errors. Evaluate all vertices
    # of the closed box at the lower endpoint. Compute each slope separately.
    slope_counts = [dot(a, [v[5] for v in rows])+L*(i == 0) for i, a in enumerate(A)]
    slopes = list(scaled_forms(L, slope_counts, 0))
    assert len(slopes) == 75 and all(s >= 0 for _, s in slopes)
    minima = {}
    for signs in product((-1, 1), repeat=12):
        vz = [2*v[4]+dot(u, signs[:len(u)]) for v, u in zip(rows, U)]
        counts = [dot(a, vz)+264*L*(i == 0) for i, a in enumerate(A)]
        for (family, value), (name, slope) in zip(scaled_forms(260*L, counts, 2*L), slopes, strict=True):
            assert name == family and value > -2*L
            lo, slack = minima.get(name, (slope, value+2*L))
            minima[name] = min(lo, slope), min(slack, value+2*L)
    expect = [(43436, 10988956), (2313694, 596622012), (1554, 2394),
              (1544, 401), (1530, 2200), (1542, 2168)]
    assert [minima[n] for n in sorted(minima)] == expect
    print("CVI: 75 forms, 4096 vertices, minima (slope, doubled margin)", sorted(minima.items()))


def period(r):
    # Work on one integer lattice L^12. The paper rounds ties towards +infinity.
    scale = L**12
    errors, z = [], []
    for row, u in zip(rows, U):
        value = (row[4]+(r-130)*row[5])*scale + dot(errors, u[:-1])
        fixed, rem = divmod(value, L)
        assert rem == 0
        z.append((fixed+scale//2)//scale)
        errors.append(z[-1]*scale-fixed)
        assert -scale < 2*errors[-1] <= scale
    n = [dot(a, z)+(r+2)*(i == 0) for i, a in enumerate(A)]
    assert min(n) > 0
    distance, gain = dot(n, D), dot(n, G)
    k, rem = divmod(15*r-12-distance, 7)
    assert rem == 0 and k >= 0 and k == 3*z[0]-3*r-12+2*gain
    # Reconstruct from the CENTER excesses, without a width-by-triple generator.
    first = [v for row, count in zip(types, n) for v in row*count]
    u = first + first[::-1] + [1] + [15, 15, 1]*k
    N = len(u)
    assert N == 6*sum(n)+3*k+1
    d = 30*r-10
    a = [5, distance+5]
    for excess in u:
        a.append(d+excess-a[-2]-a[-1])
    assert a[-2:] == a[:2]
    a = a[1:-1]
    assert min(a) >= 1 and max(a) <= 2*d
    counts = [(x-1)//p+1 for x, p in zip(a, u, strict=True)]
    assert max(counts) <= 2*r
    tight = 0
    for i in range(N):
        j = (i+1) % N
        assert a[i-1]+a[i]+a[j] == d+u[i]
        m = counts[i]
        assert m+counts[i-1] <= 2*r+1
        tight += int(m+counts[i-1] == 2*r+1)
        demand = sum(max(0, a[h]-(2*r-m)*u[h]) for h in (i-1, j))
        assert a[i]+demand <= m*u[i]
    deficit = 10*r*N-sum(a)
    assert 3*deficit == 9+2*gain-k == 10*N-sum(u)
    assert 21*deficit == distance+14*gain-15*r+75 > 0
    return N, deficit, tight


if __name__ == "__main__":
    compare_sources()
    uniform()
    new = [period(r) for r in range(130, 240)]
    assert len(new) == 110 and new[0] == (685, 1, 142) and new[-1] == (1267, 1, 260)
    print("CVI: r=130..239, ranks", len(new), "centers", sum(x[0] for x in new),
          "deficit range", min(x[1] for x in new), max(x[1] for x in new))
    for r in (130, 239, 240, 1000):
        print("r, length, deficit, tight neighbors", r, *period(r))
