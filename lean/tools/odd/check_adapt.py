"""Exact tests of the exploratory LP geometry and snapshot consistency."""
import contextlib
import io
from pathlib import Path
import tempfile

import numpy as np
from adapt import DIR, Mesh, Q, build, legal, line, run


def oracle(tri, U, i, j, u, w, tail):
    if tail and w == u == U:
        return True
    if tail and u == U:
        return min(v[j] for v in tri) <= 2*w
    if tail and w == U:
        return min(v[i] for v in tri) <= 2*u
    return min(v[i]*w + v[j]*u for v in tri) <= 2*u*w


def masks(mesh, U):
    mesh.validate()
    for T in mesh.T:
        tri = [mesh.V[a] for a in T]
        for tail in (False, True):
            result = legal(tri, U, tail=tail)
            for pi, (i, j) in enumerate(DIR):
                for w, first in enumerate(result[pi], 1):
                    for u in range(1, U+1):
                        assert (u >= first) == oracle(tri, U, i, j, u, w, tail)


def check():
    m = Mesh(8)
    assert [v[0]/12+v[1]/6 for v in m.V] == [2, 3, 4]
    assert legal(m.V, 13, legacy=True)[0][5] == 13
    assert legal(m.V, 13)[0][5] == 12
    assert (0, 0, 12, 6) in build(m, 13)[-1]
    assert legal([(Q(0), Q(12), Q(12))], 13)[0][5] == 1
    assert legal([(Q(1), Q(12), Q(11))], 13)[0][5] == 14
    assert legal([(Q(0), Q(13), Q(11))], 13)[0][5] == 14
    masks(m, 13)
    assert m.cut(m.T[0], line(0, 8, 10))
    masks(m, 13)
    for mode in ('closed', 'tail', 'legacy'):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'exact.npz'
            with contextlib.redirect_stdout(io.StringIO()):
                ans, x = run(5, 15, 6, 200, mode, path)
            with np.load(path, allow_pickle=False) as saved:
                m = Mesh(int(saved['t']))
                m.V, m.key, m.T = [], {}, []
                for p in saved['V']:
                    m.v(tuple(map(str, p)))
                m.T = list(map(tuple, saved['T'].tolist()))
                assert m.V == ans.V and m.T == ans.T and np.array_equal(saved['x'], x)
                assert str(saved['mode']) == mode and int(saved['U']) == 15
            masks(m, 15)
            A, ub, lo, hi, _ = build(m, 15, mode == 'legacy', mode == 'tail')
            assert len(x) == A.shape[1] and max(max(A@x-ub), max(lo-x), max(x-hi)) < 1e-6
    print('Closed masks, pole, tangency, tail, mesh and all three snapshots passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    check()
