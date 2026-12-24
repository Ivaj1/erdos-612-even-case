"""Optional discovery of integer triangular potentials. No role in Lean verification.

Examples from lean/ use SciPy 1.17.0, NumPy 2.3.5 and HiGHS.
    python3 tools/odd/search_grid.py 3 37 8 16 4096
    python3 tools/odd/search_grid.py 4 61 13 64 1024
    python3 tools/odd/search_grid.py 5 91 21 512 1024 --verify-rank 507

An optional --output writes a new JSON candidate. A solver failure has no
mathematical implication. Recheck a new candidate in Lean before using it.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def rotate(c):
    i,j,k = c
    return j,k,i


def vertex(c):
    return "p",min(c,rotate(c),rotate(rotate(c)))


def label(c,u):
    return "g",c,u


def triangles(n):
    for i in range(n):
        for j in range(n-i):
            for side in (0,1):
                k = n-i-j-1-side
                if k >= 0:
                    yield (i,j,k)


def possible(n,t,u_max,r,a,b,z):
    h = 3*(u_max-t-2)+1
    x = 3*t*a-2*n*b
    return x <= 0 or 3*r*x <= h*(n*z-3*a)


def eligible(n,t,u_max,r,c,w):
    i,j,k = c
    if not possible(n,t,u_max,r,j,w,1):
        return []
    side = n-i-j-k-1
    return [u for u in range(1,u_max+1)
            if u == u_max or possible(n,t,u_max,r,i*w+j*u+side*min(u,w),u*w,u+w)]


def endpoints(n,c,v):
    cells = [c]
    if v:
        for _ in range(2):
            i,j,k = cells[-1]
            side = n-i-j-k-1
            if v > 0:
                nxt = (i,j,k+1) if side else (i-1,j,k)
            else:
                nxt = (i+1,j,k) if side else (i,j,k-1)
            if min(nxt)<0:
                break
            cells.append(nxt)
    return cells


def search(n,t,u_max,r,den):
    keys = {}
    values,rows,cols,bounds = [],[],[],[]

    def add(terms,rhs):
        for key,coef in terms:
            cols.append(keys.setdefault(key,len(keys)))
            values.append(coef)
            rows.append(len(bounds))
        bounds.append(rhs)

    def difference(c):
        i,j,k = c
        h = n-i-j-k-1
        return vertex((i+1,j+h,k)),vertex((i,j+h,k+1))

    # Normalize D to 1. Maximize common slack on nonzero vertical motions.
    low,slack = ("l",0),("s",0)
    for c in triangles(n):
        a,b = difference(c)
        add([(a,1),(b,-1),(low,1)],1)
        add([(label(c,1),1),(low,t-u_max),(slack,1)],0)
        add([(label(c,u_max),1)],0)
        for w in range(1,u_max):
            add([(label(c,w+1),1),(label(c,w),-1)],0)
            incoming = eligible(n,t,u_max,r,c,w)
            if not incoming:
                continue
            # Monotonically decreasing labels allow this shortcut in the LP.
            # Integer validation below checks every feasible label.
            u = min(incoming)
            v = w-t
            cells = endpoints(n,c,v)
            for size,f in enumerate(cells):
                for mid in cells[:size+1]:
                    a,b = difference(mid)
                    add([(label(c,u),1),(label(rotate(f),w),-1),
                         (a,v),(b,-v),(slack,int(v!=0))],v)
    matrix = coo_matrix((values,(rows,cols)),shape=(len(bounds),len(keys))).tocsr()
    obj = np.zeros(len(keys))
    obj[keys[slack]] = -1
    print("LP dimensions",matrix.shape,flush=True)
    result = linprog(obj,A_ub=matrix,b_ub=bounds,bounds=(0,40),method='highs-ipm')
    if not result.success:
        raise SystemExit(result.message)
    print("LP slack",-result.fun)
    return {key: round(float(result.x[i])*den) for key,i in keys.items()}


def extract(n,t,u_max,r,den,z):
    def p(i,j):
        i,j = i%n,j%n
        if i+j>n:
            i,j = n-j,n-i
        return z[vertex((i,j,n-i-j))]

    def g(i,l,u):
        c = (i,l//2,n-i-l//2-1-l%2)
        return 0 if min(c)<0 else z[label(c,u)]

    vs = [p(i,j) for i in range(n) for j in range(n)]
    gs = [g(i,l,u) for i in range(n) for l in range(2*n) for u in range(1,u_max+1)]
    low = min(den+p(i,j+1)-p(i,j) for i in range(n) for j in range(n))
    assert all(p(i,j)==p(j,n-i-j) for i in range(n) for j in range(n))
    assert 0<=min(vs)<=max(vs)<65536 and 0<=min(gs)<=max(gs)<65536
    assert max(gs)<=(u_max-t)*low and low>0
    extra = [0]*len(gs)
    for c in triangles(n):
        i,j,k = c
        side = n-i-j-k-1
        l = 2*k+side
        if t == 5:
            vals = [g(i,2*j+side,u) for u in range(1,u_max+1)]
            assert vals == sorted(vals,reverse=True) and vals[-1] == 0
        for w in range(1,u_max):
            incoming = eligible(n,t,u_max,r,c,w)
            if not incoming:
                continue
            peak = max(g(i,2*j+side,u) for u in incoming)
            field = peak
            if t == 5:
                field = 1 if i==0 else min(incoming)
                assert g(i,2*j+side,field) >= peak
                peak = g(i,2*j+side,field)
            extra[(2*n*j+l)*u_max+w-1] = field
            for end in range(max(0,l-(2 if w<t else 0)),min(2*(n-j)-2,l+(2 if w>t else 0))+1):
                for mid in range(min(end,l),max(end,l)+1):
                    slope = den + p(j+mid%2,mid//2+1) - p(j+mid%2,mid//2)
                    assert peak-g(j,end,w) <= (w-t)*slope
    print("Integer checks passed. Slope floor",low,"maximum label",max(gs))
    return [vs,gs] if t==3 else [n,u_max,r,den,low,vs,gs,extra]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O to enable the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("t","n","u","r","den"):
        parser.add_argument(key,type=int)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--verify-rank",type=int,help="try the same LP solution at a lower rank")
    a = parser.parse_args()
    test_r = a.verify_rank if a.verify_rank is not None else a.r
    assert 2 <= test_r <= a.r
    assert a.t>=3 and a.n%3==1 and a.u>=a.t+2 and a.r>=2 and a.den>0
    assert 3*a.n*max(a.t-1,a.u-1-a.t) <= 9*a.t*test_r+3*(3*(a.u-a.t-2)+1)
    params = a.n,a.t,a.u,a.r,a.den
    data = extract(a.n,a.t,a.u,test_r,a.den,search(*params))
    source = Path(__file__).with_name(f"grid{a.n}.json")
    if source.is_file():
        print("Matches saved integer data",data==json.loads(source.read_text()))
    if a.output:
        with a.output.open('x') as file:
            json.dump(data,file,separators=(',',':'))
