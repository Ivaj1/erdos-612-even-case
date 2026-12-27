"""Independent exact check of the short-arc calculations, standard Python 3.

Input data are selected widths at t=10 taken from Ivaj1/erdos-612-even-case,
tag erdos-612-v29.  For r=10,11 use row sums of special10 in
lean/Odd/K21Gap.lean, K23Gap.lean.  For r=13,16 use width modulo 4096
in lean/tools/odd/ribbons.txt.  The latter two repeat twice, so only
one copy is included. This script uses no network, solver or search for words.
"""
from pathlib import Path
import re

WORDS = {
    10: [
        29, 238, 39, 21, 233, 54, 11, 227, 69, 5, 217, 83, 5, 203, 97, 5,
        189, 111, 5, 175, 125, 5, 161, 139, 5, 147, 153, 5, 133, 167, 5, 119,
        181, 5, 105, 195, 5, 91, 209, 5, 77, 223, 5, 63, 231, 14, 47, 237,
        23, 34, 239, 34, 23, 237, 47, 14, 231, 63, 5, 223, 77, 5, 209, 91,
        5, 195, 105, 5, 181, 119, 5, 167, 133, 5, 153, 147, 5, 139, 161, 5,
        125, 175, 5, 111, 189, 5, 97, 203, 5, 83, 217, 5, 69, 227, 11, 54,
        234, 19, 41, 237, 29,
    ],
    11: [
        30, 252, 56, 19, 248, 70, 12, 240, 84, 8, 230, 98, 5, 218, 112, 5,
        204, 126, 5, 190, 140, 5, 176, 154, 5, 162, 168, 5, 148, 182, 5, 134,
        196, 5, 120, 210, 5, 106, 224, 5, 92, 237, 7, 77, 247, 13, 62, 253,
        23, 47, 257, 33, 35, 257, 47, 22, 254, 62, 12, 248, 76, 8, 238, 89,
        8, 224, 104, 5, 212, 118, 5, 198, 132, 5, 184, 146, 5, 170, 160, 5,
        156, 174, 5, 142, 188, 5, 128, 202, 5, 114, 216, 5, 100, 229, 7, 85,
        239, 13, 70, 247, 20, 56, 251, 31, 42, 253, 42, 31, 251, 56, 20, 247,
        70, 13, 239, 85, 7, 229, 100, 5, 216, 114, 5, 202, 127, 8, 186, 141,
        8, 172, 156, 6, 159, 170, 6, 145, 184, 6, 131, 198, 6, 117, 212, 6,
        103, 226, 6, 89, 240, 6, 75, 254, 6, 62, 264, 10, 48, 269, 21, 33,
        271, 34, 20, 269, 49, 9, 264, 63, 5, 253, 77, 5, 239, 91, 5, 225,
        105, 5, 211, 119, 5, 197, 133, 5, 183, 147, 5, 169, 161, 5, 155, 175,
        5, 141, 189, 5, 127, 203, 5, 113, 217, 5, 99, 230, 7, 84, 240, 13,
        69, 248, 20, 55, 252, 31, 41, 254, 42,
    ],
    13: [
        5, 102, 286, 8, 87, 296, 14, 72, 303, 22, 58, 307, 33, 44, 309, 44,
        33, 307, 58, 22, 303, 72, 14, 296, 87, 8, 286, 102, 5, 274, 116, 5,
        260, 130, 5, 246, 144, 5, 232, 158, 5, 218, 172, 5, 204, 186, 5, 190,
        200, 5, 176, 214, 5, 162, 228, 5, 148, 242, 5, 134, 256, 5, 120, 270,
        5, 106, 282, 8, 91, 291, 16, 75, 299, 23, 61, 304, 32, 48, 306, 44,
        35, 305, 58, 24, 301, 72, 16, 294, 88, 8, 285, 103, 5, 273, 117, 5,
        259, 131, 5, 245, 145, 5, 231, 159, 5, 217, 173, 5, 203, 187, 5, 189,
        201, 5, 175, 215, 5, 161, 229, 5, 147, 243, 5, 133, 257, 5, 119, 268,
        10, 103, 278, 16, 88, 284, 27, 72, 289, 36, 59, 292, 46, 48, 291, 60,
        35, 289, 74, 25, 284, 88, 18, 276, 104, 10, 267, 120, 5, 256, 134, 5,
        242, 148, 5, 228, 162, 5, 214, 176, 5, 200, 190, 5, 186, 204, 5, 172,
        218, 5, 158, 232, 5, 144, 246, 5, 130, 260, 5, 116, 274,
    ],
    16: [
        5, 219, 261, 5, 205, 275, 5, 191, 289, 5, 177, 303, 5, 163, 317, 5,
        149, 331, 5, 135, 345, 5, 121, 355, 11, 105, 363, 20, 89, 370, 28, 75,
        375, 37, 62, 377, 49, 49, 377, 62, 37, 375, 75, 28, 370, 89, 20, 363,
        105, 11, 355, 121, 5, 345, 135, 5, 331, 149, 5, 317, 163, 5, 303, 177,
        5, 289, 191, 5, 275, 205, 5, 261, 219, 5, 247, 233, 5, 233, 247,
    ],
}

Q = (16, 17, 17, 18, 17, 18, 17, 17, 16)

def demands(r, a, u, cyclic=True):
    n = len(a)
    for i in range(0 if cyclic else 1, n if cyclic else n - 1):
        m = (a[i] + u[i] - 1) // u[i]
        assert m <= 2*r and a[i] > 0 and u[i] > 0
        left, right = (i-1)%n, (i+1)%n
        assert a[left] + a[i] + a[right] == 30*r - 10 + u[i]
        for j in (left, right):
            assert a[i]*u[j] + a[j]*u[i] <= 2*r*u[i]*u[j]
        loss = a[i] + sum(max(0, a[j] - (2*r - m)*u[j]) for j in (left, right)) - m*u[i]
        if loss > 0:
            yield i, loss

def rows_from_lean(name):
    text = Path(__file__).with_name('NineArc.lean').read_text(encoding="utf-8")
    raw = text.split('def ' + name + ' : List Point :=')[1].split(']')[0]
    pairs = [(int(x), int(p)) for x,p in re.findall(r'\((\d+),(\d+)\)', raw)]
    a,u = zip(*pairs)
    assert a[0] == a[-1] == 5 and u[0] == u[-1] == 1
    assert u[2:-1:3] == Q
    return list(a),list(u)

def check_period(r, a):
    n = len(a)
    b = a*2
    u = [a[i-1]+a[i]+b[i+1]-(30*r-10) for i in range(n)]
    assert not list(demands(r, a, u))
    v = u*2
    cuts = [i for i in range(n) if (a[i], u[i]) == (5,1)]
    arcs = []
    for i, j in zip(cuts, cuts[1:] + [n + cuts[0]]):
        if j-i == 3:
            assert b[i+1]+b[i+2] == 30*r
            assert v[i+1:i+3] == [15,15]
            continue
        assert (j-i) % 3 == 1
        q = tuple(v[i+2:j:3])
        x, f = b[i+1], b[j-1]
        C = sum(k-10 for k in q)
        assert sum(b[i+1:j]) - (j-i-1)*10*r == C
        J = 14*C + 10*r - 5*(x+f)
        if q == Q and r in (11,13):
            assert rows_from_lean('at'+str(r)) == (b[i:j+1],v[i:j+1])
        arcs.append((i,j,x,f,C,J))
    for one, two in zip(arcs, arcs[1:] + [arcs[0]]):
        k, rem = divmod((two[0]-one[1])%n, 3)
        assert rem == 0 and one[3] + two[2] + 14*(k+1) == 30*r
    surplus = sum(a) - 10*r*n
    assert sum(a[-1] for a in arcs) == 14*surplus and surplus < 0
    print('period', r, 'length', n, 'surplus', surplus, 'arcs (x, f, C, J)', [a[2:] for a in arcs])

def check_arcs():
    for r, name in [(11,'at11'),(12,'at12'),(12,'pair12'),(13,'at13')]:
        a,u = rows_from_lean(name)
        bad = list(demands(r, a, u, cyclic=False))
        J = 14*sum(q-10 for q in Q)+10*r-5*(a[1]+a[-2])
        assert (J,bad) == {'at11':(-8,[]), 'at12':(2,[]), 'pair12':(-3,[(10,3),(16,6),(19,1),(21,1)]), 'at13':(-8,[])}[name]
        print('arc', name, 'J', J, 'failed contacts at (position, excess demand)', bad)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for rank, word in WORDS.items():
        check_period(rank, word)
    check_arcs()

