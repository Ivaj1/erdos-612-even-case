"""Optional search for integer vertices. This is separate from Lean verification.

Example calls from lean/ on Linux with single-threaded BLAS
  python3 tools/odd/search_mesh.py 6 172 28 384 2048 /tmp/try6.txt
  python3 tools/odd/search_mesh.py 7 193 36 4096 2048 /tmp/try7.txt
  python3 tools/odd/search_mesh.py 8 301 42 10000000 2048 /tmp/try8.txt --still

Use mesh_relax.cpp --lower on the resulting file to search for a smaller
sufficient rank for 6 or 7. With --still the rank is computed from the
reserve and the slope floor after rounding. Check this case using
mesh_relax.cpp --still. Only a successful Lean proof certifies a new result.
"""
import argparse
from array import array
from bisect import bisect_right
from pathlib import Path
import time

import cvxopt as cv
from cvxopt import cholmod
import numpy as np
from scipy.sparse import coo_matrix, eye, tril, vstack


def solve(matrix, rhs, slack, original, still):
    """Primal-dual search for a feasible point with positive margin.

    We use regularized normal equations, a predictor-corrector step and
    an early exit. Neither optimality nor infeasibility is certified here.
    """
    start = time.monotonic()
    n = matrix.shape[1]
    objective = np.zeros(n)
    objective[slack] = -1
    order = np.arange(n)
    if not original:
        dense = np.argsort(np.bincount(matrix.indices))[-2:]
        order = np.r_[np.delete(order, dense), dense]
        matrix = matrix[:, order]
        objective = objective[order]
    k = objective.argmin()
    lower = -eye(n, format='csr')[np.arange(n) != k]
    a = vstack([matrix, lower], format='csr', dtype=float)
    a.sum_duplicates()
    a.eliminate_zeros()
    a.sort_indices()
    b = np.concatenate([rhs, np.zeros(n-1)])
    m = len(b)
    x = np.zeros(n)
    s = np.maximum(1, b)
    z = np.full(m, 1.0 if original else 1e-4)
    weighted = a.copy()

    def fraction(y, dy):
        return 1/max(1.0, np.max(-dy/y))

    for step in range(90 if original else 45 if still else 36):
        rb = b-s-a@x
        rd = -objective-a.T@z
        mu = s@z/m
        violation = np.max(a@x-b)
        print(f"Step {step}, margin {x[k]:.6g}, violation {violation:.3g}, "
              f"complementarity {mu:.3g}, {time.monotonic()-start:.1f}s", flush=True)
        if step > 1 and x[k] > .001 and violation < 1e-7:
            break
        if step > 1 and x[k] < -.001 and mu < 1e-9:
            break
        d = np.minimum(z/s, 1e9)
        weighted.data[:] = a.data*np.repeat(d, np.diff(a.indptr))
        normal = a.T@weighted
        normal.setdiag(normal.diagonal() + (1e-7 if original else 1e-9))
        tri = tril(normal)
        if not original:
            tri = tri.tocsc()
            tri.sort_indices()
        tri = tri.tocoo()
        mat = cv.spmatrix(tri.data, tri.row.astype(np.int64), tri.col.astype(np.int64),
                          (n, n), 'd')
        del tri, normal
        factor = cholmod.symbolic(mat)
        cholmod.numeric(mat, factor)
        del mat

        def direction(adjust):
            h = adjust/s-z
            v = cv.matrix(rd-a.T@(h-d*rb))
            cholmod.solve(factor, v)
            dx = np.asarray(v).ravel()
            ds = rb-a@dx
            dz = h-d*ds
            return dx, ds, dz

        dx, ds, dz = direction(0.0)
        alpha, beta = fraction(s, ds), fraction(z, dz)
        sigma = min(1.0, (((s+alpha*ds)@(z+beta*dz))/(mu*m))**3)
        dx, ds, dz = direction(sigma*mu-ds*dz)
        alpha, beta = .995*fraction(s, ds), .995*fraction(z, dz)
        x += alpha*dx
        s += alpha*ds
        z += beta*dz
        del factor, dx, ds, dz, rb, rd
    if x[k] <= .0001:
        raise SystemExit("Search did not return a candidate with positive margin.")
    return x[np.argsort(order)]


def rotate(c):
    return c[1], c[2], c[0]


def vertex(c):
    return min(c, rotate(c), rotate(rotate(c)))


def search(t, n, cap, rank, den, original, still):
    shift = 3*(cap-t-2)+1

    def diff(c):
        i, j, k = c
        s = n-i-j-k-1
        return vertex((i+1, j+s, k)), vertex((i, j+s, k+1))

    def possible(a, b, z):
        m = 3*t*a-2*n*b
        return m <= 0 or (not still and 3*rank*m <= shift*(n*z-3*a))

    def cut(i, j, s, w):
        if i == 0:
            return 1
        if not possible(j, w, 1):
            return cap
        a, b = 0, cap
        while b > a+1:
            u = (a+b)//2
            if possible(i*w+j*u+s*min(u, w), u*w, u+w):
                b = u
            else:
                a = u
        return b

    def targets(c, v):
        yield c
        if not v or still:
            return
        for _ in range(2):
            i, j, k = c
            s = n-i-j-k-1
            if v > 0:
                c = (i, j, k+1) if s else (i-1, j, k)
            else:
                c = (i+1, j, k) if s else (i, j, k-1)
            if min(c) < 0:
                return
            yield c

    def legal(j):
        return next((w for w in range(1, cap) if possible(j, w, 1)), cap)

    keys = {}
    values, rows, cols, bounds = (array('i') for _ in range(4))

    def add(terms, h):
        for key, val in terms:
            if val and key is not None:
                values.append(val)
                rows.append(len(bounds))
                cols.append(keys.setdefault(key, len(keys)))
        bounds.append(h)

    def g(c, u):
        return None if u >= cap else (c, u)

    floor, slack = 'floor', 'slack'
    labels, cuts = {}, {}
    lo = list(map(legal, range(n)))
    # Look up only the incoming indices that occur at a lower cutoff.
    for i in range(n):
        for j in range(n-i):
            for s in range(min(2, n-i-j)):
                k = n-i-j-1-s
                c = (i, j, k)
                cuts[c] = tuple(cut(i, j, s, w) for w in range(lo[j], cap))
                labels[c] = sorted({1, cap, *cuts[c]})
    for c in labels:
        a, b = diff(c)
        add([(a, 1), (b, -1), (floor, 1)], 1)
        add([(g(c, 1), 1), (floor, t-cap), (slack, 1)], 0)
        for u, v in zip(labels[c], labels[c][1:]):
            if v < cap:
                add([(g(c, v), 1), (g(c, u), -1)], 0)
        i, j, k = c
        prev = None
        for w, u in enumerate(cuts[c], lo[j]):
            v = w-t
            if u == cap and v >= 0:
                continue
            cells = list(targets(c, v))
            dest = [rotate(f) for f in cells]
            gs = [g(d, labels[d][bisect_right(labels[d], w)-1]) for d in dest]
            # For identical endpoints the first multiplier gives the hardest
            # inequality since all the slopes have a nonnegative lower bound.
            signature = (u, gs, (v > 0)-(v < 0))
            if prev == signature:
                continue
            prev = signature
            for z, gv in enumerate(gs):
                for mid in cells[:z+1]:
                    a, b = diff(mid)
                    add([(g(c, u), 1), (gv, -1), (a, v), (b, -v), (slack, int(v != 0))], v)
    matrix = coo_matrix((values, (rows, cols)), shape=(len(bounds), len(keys))).tocsr()
    del values, rows, cols, cuts, labels
    print("Matrix shape", matrix.shape, "nonzeros", matrix.nnz, flush=True)
    x = solve(matrix, bounds, keys[slack], original, still)

    def point(i, j):
        i, j = i % n, j % n
        if i+j > n:
            i, j = n-j, n-i
        return round(float(x[keys[vertex((i, j, n-i-j))]])*den)

    points = [point(i, j) for i in range(n) for j in range(n)]
    base = min(points)
    low = min(den+point(i, j+1)-point(i, j) for i in range(n) for j in range(n))
    if low <= 0 or max(points)-base >= 65536:
        raise SystemExit("Rounding or vertex range failed.")
    if still:
        cost = (cap-t)*low + t*69631 + 1
        shift = 1+9*cap*(2*cost+1)
        rank = 4*n*shift*cap+1
    return [t, n, cap, rank, den, low] + [v-base for v in points]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['t', 'n', 'cap', 'rank', 'den']:
        parser.add_argument(name, type=int)
    parser.add_argument('file', type=Path)
    parser.add_argument('--original', action='store_true', help='Use the first solver settings')
    parser.add_argument('--still', action='store_true', help='Search at a fixed cell before averaging')
    args = parser.parse_args()
    if args.file.exists():
        parser.error('Choose an unused output path.')
    data = search(args.t, args.n, args.cap, args.rank, args.den, args.original, args.still)
    with args.file.open('x') as out:
        print(*data, file=out)
