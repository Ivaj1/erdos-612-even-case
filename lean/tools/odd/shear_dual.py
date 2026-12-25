"""Recompute the separating linear combinations for the two local obstructions.

The support is the one in the Lean proof. Only integer and rational arithmetic
is needed after fixing it. The calculation below differentiates the monomials
directly, independently of the Jet operations used by the kernel.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path
import re

SOURCE = (Path(__file__).resolve().parents[2]/'Odd/LoopDual.lean').read_text()
BASIS = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (0, 2)]


def row(t, x, y, z, a, b, c):
    assert 0 < x and 0 < y and 0 < z and x+y+z == 9*t
    assert 1 <= min(a,b,c) <= max(a,b,c) <= 16
    assert x*b+y*a < 6*a*b and y*c+z*b < 6*b*c and z*a+x*c < 6*a*c
    x, y, z = x-3*t, y-3*t, z-3*t
    h, k, l = c-b, a-c, b-a
    V = (x-y)*(y-z)*(z-x)
    D = (h-k)*(y-z)*(z-x)+(x-y)*(k-l)*(z-x)+(x-y)*(y-z)*(l-h)
    U, A = x*x+y*y+z*z, 2*(x*h+y*k+z*l)
    W, B = x*y*z, h*y*z+x*k*z+x*y*l

    def term(i,j):
        value = D*U**i*W**j
        if i:
            value += V*i*U**(i-1)*W**j*A
        if j:
            value += V*j*U**i*W**(j-1)*B
        return value
    return [term(i,j) for i,j in BASIS]+[a+b+c-3*t]


def solve(rows):
    # Transposed system. The last equation fixes the scale at balance -1.
    m = [[Fraction(v) for v in col]+[Fraction(-int(i==7))]
         for i,col in enumerate(zip(*rows))]
    for i in range(8):
        p = next(j for j in range(i,8) if m[j][i])
        m[i], m[p] = m[p], m[i]
        m[i] = [v/m[i][i] for v in m[i]]
        for j in range(8):
            if j != i:
                m[j] = [v-m[j][i]*u for v,u in zip(m[j],m[i])]
    scale = lcm(*(r[8].denominator for r in m))
    return [int(r[8]*scale) for r in m]


def data(name):
    chunk = SOURCE.split('def '+name+' :',1)[1].split('![',1)[1].split(']',1)[0]
    return list(map(int, re.findall('[0-9]+',chunk)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    for t in (8,9):
        points = data(f'inputs{t}')
        assert len(points)==48
        rows = [row(t,*points[i:i+6]) for i in range(0,48,6)]
        w = solve(rows)
        assert min(w)>0 and w==data(f'weights{t}')
        result = [sum(q*x for q,x in zip(w,c)) for c in zip(*rows)]
        assert result[:7]==[0]*7 and result[7]<0
        print(f't={t}, strict triples=8, derivative sums and balance {result}')
