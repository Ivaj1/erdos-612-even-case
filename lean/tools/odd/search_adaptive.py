"""Optional discovery script for the adaptive t=9 certificate.

Run single-threaded as described in PART-II-V3.md. The search uses a cap
of 46, followed by rounding and an independent check at cap 36. Numerical
results can depend on the platform and versions of the sparse libraries.
"""

from collections import defaultdict
import functools
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
import cvxopt as cv
from cvxopt import cholmod
import numpy as np
from scipy.sparse import coo_matrix, hstack, tril

root, limit, depth = 178, 5, 9


def solver(c, A_ub, b_ub):
    """Unconstrained vertices, one free common slack and affine inequalities.

    Use a regularized normal matrix with a predictor and corrector step.
    No dual bound or infeasibility assertion follows from the stopping rule.
    """
    start = time.time()
    n = A_ub.shape[1]

    # Eliminate the two densest columns last.
    dense = np.argsort(np.bincount(A_ub.indices))[-2:]
    perm = np.r_[np.delete(np.arange(n), dense), dense]
    A_ub = A_ub[:, perm]
    c = c[perm]
    k = c.argmin()
    A = A_ub.astype(float)
    A.sum_duplicates()
    A.eliminate_zeros()
    A.sort_indices()
    b = b_ub
    m = len(b)
    x = np.zeros(n)
    s = np.maximum(1, b)
    z = np.full(m, 1e-4)

    def conv(mat):
        mat = mat.tocsc()
        mat.sort_indices()
        mat = mat.tocoo()
        return cv.spmatrix(
            mat.data, mat.row.astype(np.int64), mat.col.astype(np.int64), (n, n), "d"
        )

    dA = A.copy()
    mat = tril(A.T @ A, format="csc")
    print("Normal", mat.shape, mat.nnz, flush=True)
    f = None

    def frac(y, dy):
        return 1 / max(1.0, np.max(-dy / y))

    for step in range(80):
        rb = b - s - A @ x
        rd = -c - A.T @ z
        mu = s @ z / m
        print(
            "%2d %8.5f %8.2g %8.2g %8.2g %8.2g %6.2f"
            % (
                step,
                x[k],
                np.linalg.norm(rb, np.inf),
                np.linalg.norm(rd, np.inf),
                mu,
                max(A @ x - b),
                time.time() - start,
            ),
            flush=True,
        )
        if step > 1 and x[k] > 0.003 and max(A @ x - b) < 1.0e-7:
            break
        if step > 1 and mu < 1.0e-9:
            break
        d = np.minimum(z / s, 1.0e9)
        dA.data[:] = A.data * np.repeat(d, np.diff(A.indptr))
        H = A.T @ dA
        H.setdiag(H.diagonal() + 1e-9)
        mat = conv(tril(H))
        del H
        f = cholmod.symbolic(mat)
        cholmod.numeric(mat, f)
        del mat

        def solve(rhs, f=f):
            v = cv.matrix(rhs)
            cholmod.solve(f, v)
            return np.asarray(v).ravel()

        def direction(adjust, s=s, z=z, rd=rd, d=d, rb=rb, solve=solve):
            h = adjust / s - z
            r = rd - A.T @ (h - d * rb)
            dx = solve(r)
            ds = rb - A @ dx
            dz = h - d * ds
            return dx, ds, dz

        dx, ds, dz = direction(0.0)
        alpha = frac(s, ds)
        beta = frac(z, dz)
        sigma = min(1.0, (((s + alpha * ds) @ (z + beta * dz)) / (mu * m)) ** 3)
        dx, ds, dz = direction(sigma * mu - ds * dz)
        alpha = 0.995 * frac(s, ds)
        beta = 0.995 * frac(z, dz)
        x += alpha * dx
        s += alpha * ds
        z += beta * dz
        del solve, direction, f, dx, ds, dz, rb, rd
    return SimpleNamespace(
        z=z[: len(b_ub)],
        x=x[np.argsort(perm)],
        success=x[k] > 0.0001,
        message="completed",
        fun=-x[k],
    )


dim = root * 2 ** (limit + 1)


def enc(x):
    a, b, c = x
    return tuple(sorted(x)), 0 if a == b or b == c or c == a else (
        1 if (a - b) * (b - c) * (c - a) > 0 else -1
    )


def vertices(p):
    i, j, k, s = p
    n = i + j + k + 1 + s
    h = dim // n
    x = (i, j, k)
    return [tuple((x[u] + (1 - s if u == a else s)) * h for u in range(3)) for a in range(3)]


def sub(p):
    i, j, k, s = p
    for a in range(4):
        yield tuple(sorted(2 * v + (1 - s if u == a else s) for u, v in enumerate((i, j, k)))) + (
            1 - s if a == 3 else s,
        )


def neighbors(p):
    i, j, k, s = p
    for a in range(3):
        b = tuple(sorted(v + (2 * s - 1 if u == a else 0) for u, v in enumerate((i, j, k))))
        if b[0] >= 0:
            yield b + (1 - s,)


def level(p):
    return ((sum(p) + 1) // root).bit_length() - 1


leaves = set()
for s in (0, 1):
    for i in range(root // 3 + 1):
        for j in range(i, (root - i - 1 - s) // 2 + 1):
            leaves.add((i, j, root - i - j - 1 - s, s))
cache = {}


def compute(cells, exe):
    # The C++ process is the only producer of the raw 32-byte records.
    # It runs on the same host and writes them to a private pipe.
    new = [p for p in cells if p not in cache]
    inp = "".join("%s %s %s %s %s\n" % (a, *p) for a, p in enumerate(new))
    print("compute", len(cells), "new", len(new), flush=True)
    bin = subprocess.run([exe], input=inp.encode(), capture_output=True, check=True)
    data = np.frombuffer(
        bin.stdout, dtype=[("idx", np.int32, 4), ("co", np.int32, 2), ("b", np.float64)]
    )
    idx = np.searchsorted(data["idx"][:, 0], np.arange(len(new) + 1))
    for a, p in enumerate(new):
        cache[p] = data[idx[a] : idx[a + 1]]
    return np.concatenate([cache[p] for p in cells]), np.array([len(cache[p]) for p in cells])


def matrix(cells, exe):
    # Each vertex stores a signed height (with the opposite sign in the LP).
    # Hanging midpoints are linear combinations of the two coarser endpoints.
    # Compose these interpolation rows with the two independent slope forms.
    data, sizes = compute(cells, exe)
    mid = {}
    m = len(data)
    for p in cells:
        v = vertices(p)
        for a, b in [(v[0], v[1]), (v[1], v[2]), (v[2], v[0])]:
            key, sg = enc(tuple((x + y) // 2 for x, y in zip(a, b)))
            if sg:
                mid[key] = (sg, enc(a), enc(b))
    free = {}

    @functools.lru_cache(None)
    def aux(key):
        if key not in mid:
            return {free.setdefault(key, len(free)): 1.0}
        sg, (ka, sa), (kb, sb) = mid[key]
        z = defaultdict(float)
        for a, s in ((ka, sa), (kb, sb)):
            if s:
                for cid, w in aux(a).items():
                    z[cid] += w * 0.5 * s * sg
        return z

    idx = []
    ids = []
    vals = []
    for i, p in enumerate(cells):
        for j, a in enumerate(vertices(p)):
            k, sg = enc(a)
            if not sg:
                continue
            for cid, w in aux(k).items():
                idx.append(3 * i + j)
                ids.append(cid)
                vals.append(w * sg * (1 - 2 * p[-1]) * (sum(p) + 1) / root)
    B = coo_matrix((vals, (idx, ids)), shape=(3 * len(cells), len(free))).tocsr()
    ind = np.repeat(np.arange(len(cells), dtype=np.int32), sizes)
    a, b = data["co"].T
    A = coo_matrix(
        (
            np.column_stack([-b, a, b - a]).ravel(),
            (
                np.repeat(np.arange(m, dtype=np.int32), 3),
                (ind[:, None] * 3 + np.arange(3, dtype=np.int32)).ravel(),
            ),
        ),
        shape=(m, 3 * len(cells)),
    ).tocsr()
    M = hstack([A @ B, np.ones((m, 1))], format="csr")
    print("system", M.shape, M.nnz, flush=True)
    return M, data["b"].copy(), free, ind


def search(exe):
    for it in range(depth):
        cells = sorted(leaves)
        M, b, free, ind = matrix(cells, exe)
        c = np.zeros(M.shape[1])
        c[-1] = -1
        res = solver(c, M, b)
        z = np.bincount(ind, weights=res.z)
        del M, b, c, ind
        print(
            "result",
            it,
            len(cells),
            len(free),
            res.x[-1],
            "range",
            np.ptp(res.x[:-1]),
            "level",
            *[
                round(sum(w for p, w in zip(cells, z) if level(p) == i), 6)
                for i in range(limit + 1)
            ],
            flush=True,
        )
        if res.x[-1] > 0.0001:
            return cells, free, res.x
        ids = np.argsort(-z)
        cut = np.searchsorted(np.cumsum(z[ids]), 0.978 * z.sum()) + 1
        todo = {cells[i] for i in ids[:cut] if level(cells[i]) < limit}
        if not todo:
            break
        print("remesh", cut, len(todo), flush=True)
        # Include adjacent cells and coarser neighbours touching a selected vertex.
        for _ in range(3):
            todo.update({q for p in todo for q in neighbors(p) if q in leaves})
        hit = set()
        for p in todo:
            for a in vertices(p):
                hit.add(enc(a)[0])
        for p in cells:
            if p in todo:
                continue
            if level(p) >= limit:
                continue
            v = vertices(p)
            for a, b in [(v[0], v[1]), (v[1], v[2]), (v[2], v[0])]:
                if enc(tuple((x + y) // 2 for x, y in zip(a, b)))[0] in hit:
                    todo.add(p)
                    break
        leaves.difference_update(todo)
        for p in todo:
            leaves.update(sub(p))
    raise RuntimeError("No candidate from numerical search.")


def write(out, cells, free, x):
    D = 65536
    N = max(sum(p) + 1 for p in cells)
    mid = {}
    for p in cells:
        v = vertices(p)
        for a, b in [(v[0], v[1]), (v[1], v[2]), (v[2], v[0])]:
            key, sg = enc(tuple((x + y) // 2 for x, y in zip(a, b)))
            if sg:
                mid[key] = (sg, enc(a), enc(b))

    @functools.lru_cache(None)
    def aux(k):
        if k not in mid:
            return round(-x[free[k]] * D) * (N // root)
        sg, (ka, sa), (kb, sb) = mid[k]
        a = aux(ka) * sa if sa else 0
        b = aux(kb) * sb if sb else 0
        assert (a + b) % 2 == 0
        return sg * ((a + b) // 2)

    def val(p):
        k, sg = enc(p)
        return sg * aux(k) if sg else 0

    print(root, N, D, len(cells), file=out)
    for p in cells:
        v = vertices(p)
        h = N // (sum(p) + 1)
        vs = [val(a) for a in v]
        assert all(a % h == 0 for a in vs)
        print(*p, *vs, file=out)


if __name__ == "__main__":
    if len(sys.argv) != 2 or Path(sys.argv[1]).exists() or not __debug__:
        raise SystemExit("Pass one unused output path. Do not use -O.")
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "cuts"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-O3",
                "-march=native",
                "-std=c++17",
                Path(__file__).with_name("adaptive_cuts.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        result = search(exe)
    with Path(sys.argv[1]).open("x") as out:
        write(out, *result)
