"""Explore the limit LP on one sector. No LP output is a Lean certificate.

Inspired by the adapt.py fragment supplied by Ivaj. Exact geometry and
closed masks, SciPy HiGHS, optional tail checks and aligned NPZ snapshots.
Run 'python3 tools/odd/adapt.py 5 15 30 60' from lean/.
"""
import argparse
from fractions import Fraction as Q
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

DIR = ((0, 1), (1, 2), (2, 0))


def solve(A, ub, lo, hi, c):
    z = linprog(c, A_ub=A, b_ub=ub, bounds=np.c_[lo, hi], method="highs",
                options={"dual_feasibility_tolerance": 1e-8,
                         "primal_feasibility_tolerance": 1e-8})
    if not z.success:
        raise RuntimeError(z.message)
    return z.status, z.x, z.ineqlin.marginals, z.fun


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


class Mesh:
    def __init__(self, t):
        self.t = t
        self.V, self.key = [], {}
        self.T = [(self.v((t, t, t)), self.v((Q(3*t, 2), Q(3*t, 2), 0)),
                   self.v((0, 3*t, 0)))]
        self.area = abs(cross(*self.V))

    def v(self, p):
        key = tuple(map(Q, p))
        if key not in self.key:
            self.key[key] = len(self.V)
            self.V.append(key)
        return self.key[key]

    def split(self, a, b, p):
        out = []
        for tri in self.T:
            if a not in tri or b not in tri:
                out.append(tri)
                continue
            c, = set(tri)-{a, b}
            out.extend([(a, p, c), (p, b, c)])
        self.T = out

    def cut(self, tri, g):
        if tri not in self.T:
            return False
        hit = []
        for i, j in DIR:
            a, b = tri[i], tri[j]
            ga, gb = g(self.V[a]), g(self.V[b])
            if ga*gb < 0:
                w = ga/(ga-gb)
                p = self.v(tuple(x+w*(y-x) for x, y in zip(self.V[a], self.V[b])))
                hit.append((a, b, p))
        for a, b, p in hit:
            self.split(a, b, p)
        return bool(hit)

    def validate(self):
        assert all(0 <= z <= x <= y and x+y+z == 3*self.t for x, y, z in self.V)
        areas = [abs(cross(*(self.V[i] for i in tri))) for tri in self.T]
        assert all(areas) and sum(areas) == self.area
        edges = {}
        for tri in self.T:
            for i, j in DIR:
                e = tuple(sorted((tri[i], tri[j])))
                edges[e] = edges.get(e, 0)+1
        for (a, b), count in edges.items():
            (x, y, z), (X, Y, Z) = self.V[a], self.V[b]
            boundary = (z == Z == 0 or (x == y and X == Y) or (x == z and X == Z))
            assert count == 2-int(boundary)
        assert len(self.V)-len(edges)+len(self.T) == 1


def legal(tri, U, *, legacy=False, tail=False):
    """First legal u for each w, capped at U+1. U represents >=U in tail mode."""
    out = []
    for i, j in DIR:
        row = []
        for w in range(1, U+1):
            u = U+1
            for v in tri:
                x, y = v[i], v[j]
                if tail and w == U:
                    vmin = max(1, -(-x//2))
                elif legacy:
                    den = 2*w-float(y)
                    if den <= 1e-7:
                        continue
                    vmin = 1 if float(x) <= 1e-7 else int(float(x)*w/den+1e-7)+1
                else:
                    # x*w <= u*(2*w-y). In particular 0 <= u*0 is legal.
                    den = 2*w-y
                    if den < 0 or (den == 0 and x > 0):
                        continue
                    vmin = 1 if not den else max(1, -(-(x*w)//den))
                if tail and y <= 2*w:
                    vmin = min(U, vmin)
                u = min(u, vmin)
            if tail and (w == U or any(v[j] <= 2*w for v in tri)):
                u = min(U, u)
            row.append(u)
        out.append(row)
    return out


def gradients(tri):
    d = cross(*tri)
    gx = [(tri[j][1]-tri[k][1])/d for j, k in ((1, 2), (2, 0), (0, 1))]
    gy = [(tri[k][0]-tri[j][0])/d for j, k in ((1, 2), (2, 0), (0, 1))]
    return np.array([gy, [-x for x in gx], [x-y for x, y in zip(gx, gy)]], float)


def build(mesh, U, legacy=False, tail=False):
    t, nv = mesh.t, len(mesh.V)
    N = nv+len(mesh.T)*3*U+1
    rows, cols, vals, ub, info = [], [], [], [], []

    def add(ix, data, rhs, key=None):
        rows.extend([len(ub)]*len(ix))
        cols.extend(ix)
        vals.extend(data)
        ub.append(rhs)
        info.append(key)

    for k, T in enumerate(mesh.T):
        tri = [mesh.V[v] for v in T]
        L = legal(tri, U, legacy=legacy, tail=tail)
        S = gradients(tri)
        base = nv+k*3*U
        for pi, (i, j) in enumerate(DIR):
            for w, u in enumerate(L[pi], 1):
                if u <= U:
                    add([*T, base+j*U+w-1, base+i*U+u-1, N-1],
                        [*((w-t)*S[j]), 1, -1, int(w != t)], w-t, (k, pi, u, w))
        for j in range(3):
            for q in range(base+j*U, base+(j+1)*U-1):
                add([q, q+1], [1, -1], 0)
            if tail:
                add(T, S[j], 1)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(len(ub), N))
    lo, hi = np.full(N, -1000.), np.full(N, 1000.)
    for i, (x, y, z) in enumerate(mesh.V):
        if x == y or x == z:
            lo[i] = hi[i] = 0
    lo[-1], hi[-1] = -50, 50
    return A, np.array(ub, float), lo, hi, info


def line(pi, u, w):
    i, j = DIR[pi]
    return lambda p: p[i]*w+p[j]*u-2*u*w


def refine(mesh, info, dual, maxcut, U=0):
    score, best = {}, {}
    for key, val in zip(info, abs(dual)):
        if not key or val < 1e-8:
            continue
        k, pi, u, w = key
        g = line(pi, u, w)
        if U and (u == U or w == U):
            i, j = DIR[pi]
            if u == w:
                continue
            g = (lambda p, j=j, w=w: p[j]-2*w) if u == U else (lambda p, i=i, u=u: p[i]-2*u)
        vals = [g(mesh.V[v]) for v in mesh.T[k]]
        if min(vals) <= 0 < max(vals):
            gain = val*float(max(vals))/(u*w)
            score[k] = score.get(k, 0)+gain
            # A tangency is retained until further bisection reduces its extent.
            if k not in best or gain > best[k][0]:
                best[k] = gain, g, min(vals) == 0
    order = sorted(score, key=score.get, reverse=True)[:maxcut]
    work = [(mesh.T[k], *best[k][1:]) for k in order]
    count = 0
    for tri, g, tangent in work:
        if tri not in mesh.T:
            continue
        if tangent:
            a, b = max(((tri[i], tri[j]) for i, j in DIR),
                       key=lambda e: sum((x-y)**2 for x, y in zip(mesh.V[e[0]], mesh.V[e[1]])))
            p = mesh.v(tuple((x+y)/2 for x, y in zip(mesh.V[a], mesh.V[b])))
            mesh.split(a, b, p)
            count += 1
        else:
            count += mesh.cut(tri, g)
    return count, sum(score.values())


def run(t, U, iters, seconds=60, mode="closed", save=None):
    if U <= t or iters < 1 or t < 1:
        raise ValueError("Need U > t >= 1 and a positive iteration count")
    m = Mesh(t)
    start = time.monotonic()
    for it in range(iters):
        began = time.monotonic()
        m.validate()
        A, ub, lo, hi, info = build(m, U, mode == 'legacy', mode == 'tail')
        c = np.zeros(A.shape[1])
        c[-1] = -1
        _, x, dual, _ = solve(A, ub, lo, hi, c)
        err = max(0, max(A@x-ub), max(lo-x), max(x-hi))
        v, cells = len(m.V), len(m.T)
        if save:
            np.savez(save, V=np.array([[str(q) for q in p] for p in m.V]),
                     T=m.T, x=x, mode=mode, t=t, U=U, iteration=it)
        # A soft time budget. Avoid starting a much larger LP near the deadline.
        now = time.monotonic()
        done = it+1 == iters or now-start + 2*(now-began) >= seconds
        cuts, score = (0, 0) if done else refine(m, info, dual, max(3, cells//6), U if mode == 'tail' else 0)
        print(f"{it} V={v} T={cells} rows={len(ub)} kappa={x[-1]:.9f} err={err:.2g} cuts={cuts} score={score:.5g}", flush=True)
        if not cuts:
            return m, x


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("t", "U", "iterations"):
        p.add_argument(arg, type=int)
    p.add_argument("seconds", nargs='?', type=float, default=60)
    p.add_argument("--mode", choices=["closed", "legacy", "tail"], default="closed")
    p.add_argument("--save", type=Path)
    args = p.parse_args()
    run(args.t, args.U, args.iterations, args.seconds, args.mode, args.save)
