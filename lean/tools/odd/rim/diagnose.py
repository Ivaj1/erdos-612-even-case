"""Reproduce the boundary constants and the tangency obstructions using integers.

Run after weave/prepare.py. This is a diagnostic, not the proof of either interval.
"""
import csv
import math
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2]
WEAVE = HERE.parent / 'weave'
sys.path.insert(0, str(WEAVE))
from deform import surface, export, N

if not __debug__:
    raise SystemExit("Run without -O to keep consistency checks enabled.")


def plane(t, tmp):
    f = tmp / 'vertex'
    if t == 9:
        surface(tmp, WEAVE/'moves9.txt', f, LEAN/'Odd'/'WeaveVertex9.lean')
    else:
        export(t, f)
    offsets = [0]
    for i in range(N//3+1):
        offsets.append(offsets[-1] + 3*((N-i)//2+1-i))
    raw = f.read_bytes()
    assert len(raw) == offsets[-1]

    def value(i, j):
        i, j = i % N, j % N
        if i+j > N:
            i, j = N-j, N-i
        p = (i, j, N-i-j)
        a, b, c = sorted(p)
        if a == b or b == c:
            return 7000000
        pos = offsets[a] + 3*(b-a)
        h = int.from_bytes(raw[pos:pos+3], 'little')
        assert h < 2**23
        return h if (p.index(a)+1) % 3 == p.index(b) else 14000000-h

    def slope(j, l):
        a, b = j+l%2, l//2
        return 65536 + value(a, b+1) - value(a, b)
    return slope


def top(t):
    raw = 'extra8' if t == 8 else 'warp9'
    with (LEAN/'.lake'/'weave'/f'{raw}.raw').open('rb') as f:
        def read(n):
            buf = f.read(n)
            assert len(buf) == n
            return int.from_bytes(buf, 'little')
        n, m = read(4), read(4)
        f.seek(8+214*n+105*m)
        owner = [read(3) for _ in range(2*N-1)]
        labels = {}
        for idx in set(owner):
            assert idx < n
            f.seek(8+214*idx)
            labels[idx] = max(read(3) for _ in range(35))
        return max(labels.values())


def gates(t, J, h):
    base = 25878393710 if t == 8 else 37783962540
    def evaluate(u, w):
        b, z, v, g = (u*w, u+w, max(u,w), math.gcd(u,w)) if u else (w,1,1,1)
        cap = max(5696*b//(3*t), (17088*base*b+2848*300000217*z+8544*100000036*v)
                  // (9*t*base+3*300000217))
        first = (cap//g+1)*g
        numerator = 2848*h*z+8544*J*v-3*h*first
        denominator = 9*t*first-17088*b
        assert denominator > 0
        return numerator//denominator+1, (u,w), first
    return max(evaluate(u,w) for u in range(36) for w in range(max(1,u),36))


def run(t, root):
    S = plane(t, root)
    J, h, q, goal = (40,145,356000,11433) if t == 8 else (260,808,411500,99981)
    row = top(t)
    low = min(S(j,l) for j in range(N) for l in range(-2,2))
    assert (row,low) == ((711488,34936) if t == 8 else (792954,36182))
    table = (WEAVE/f'vary{t}.txt').read_text().splitlines()
    assert tuple(map(int,table[0].split()))[:2] == (t,J)
    prices = [(0,0)] + [tuple(map(int,s.split())) for s in table[1:36]]
    def window(delta):
        # Use the actual extremal label and slope here.
        c, m = prices[t+delta]
        return row+c-m-33423*delta, low*delta+m-c
    first = (3+h-3*J+2)//3
    lo, hi = window(first-1)
    assert lo > hi
    for d in range(first,36-t):
        a,b = window(d)
        assert a <= q <= b
    assert gates(t,J,h)[0] == goal
    print(f't={t} max row label {row}, min slope {low}, J={J}, offset={h}, q={q}')
    print('crossing delta',first,'window',window(first),'previous',window(first-1))
    print('binding (rank, pair, first excluded multiple)',gates(t,J,h))

    # Test each strict pair at every incident triangle, then take the
    # minimum product for each rotation separately. The scales cancel.
    xyz, caps = ((904,88,1856), (10,1,13)) if t == 8 else ((812,72,1964), (11,1,15))
    assert sum(caps) == 3*t and sum(xyz) == N
    costs = []
    for rot in range(3):
        i,j,k = xyz[rot:]+xyz[:rot]
        u,w,_ = caps[rot:]+caps[:rot]
        assert 3*t*(i*w+j*u) < 5696*u*w
        faces = [(j-a,2*(k-b)+s) for a in (0,1) for b in (0,1) for s in (0,1)
                 if s <= a+b <= s+1]
        cost = min((w-t)*S(*face) for face in faces)
        costs.append(cost)
    print('corner',xyz,caps,'costs',costs,'sum',sum(costs))
    assert sum(costs) == (-31528 if t == 8 else -24560)


def footprint():
    count = total = transfers = peak = 0
    with (LEAN.parent/'out'/'odd-v15'/'certificates.csv').open() as f:
        for p in csv.DictReader(f):
            r,t,u = (int(p[k]) for k in ('r','t','U'))
            if r <= (31 if t == 6 else 23):
                continue
            count += 1
            transfers += int(p['checks'])
            n = 3*r*t
            m = n-t+u
            size = 4*n*n+u*(m+1)*(m+2)//2
            total += size
            peak = max(peak,size)
    print(f'C11 only {count}, listed checks {transfers}, dense payload bytes {total}, maximum {peak}')
    assert count == 642


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        for t in (8,9):
            run(t, Path(d))
    footprint()
