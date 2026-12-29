"""Arithmetic controls for the affine interpolation. Lean proves the inequalities for all parameters."""
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('Assertions must be enabled.')

def price(d):
    return max(48-Q(114,25)*d,(1130-70*d)/27,Q(25))

def rates(b,deep):
    r=Q(1)
    if not deep:
        return [
            (324*r+46*b,2420,2320),
            (989*r-26*b,2420,2685),
            (1031*r+71*b,2420,2040),
            (1736*r+66*b,2420,2320),
            (2319*r-8*b,1630,2685),
            (2666*r+90*b,2420,2040),
            (3215*r+104*b,1810,2320),
            (3751*r,840,2685),
            (3936*r+97*b,3000,0),
            (4303*r+37*b,2000,0),
            (4387*r,1960,2040),
            (4701*r+133*b,2000,0),
            (5001*r,1130,2320),
            (5145*r+47*b,2000,0),
            (5251*r,50,2685),
            (5643*r+131*b,2000,0),
            (8500*r,1000,0),
        ]
    return [
        (324*r+46*b,2420,2320),
        (989*r-26*b,2420,2685),
        (1201*r-52*b,2420,2320),
        (1031*r+71*b,3600,0),
        (1956*r-32*b,2500,2320),
        (1736*r+66*b,3600,0),
        (2319*r-8*b,1630,2685),
        (2193*r+93*b,3000,0),
        (2662*r+26*b,2560,2040),
        (2666*r+90*b,2560,0),
        (3445*r-15*b,1810,2320),
        (3303*r+64*b,3000,0),
        (3751*r,840,2685),
        (3936*r+97*b,3000,0),
        (5643*r+131*b,2000,0),
        (8500*r,1000,0),
    ]

def check(c,deep):
    rows=rates(c,deep)
    x=F=B=Q(0)
    cuts=[(x,F,B)]
    for y,f,m in rows:
        assert y>=x and 0<=f<=3600 and 0<=m<=2685
        F+=f*(y-x)/10**6
        B+=m*(y-x)/10**6
        x=y
        cuts.append((x/1000,F,B))
    assert x==8500
    peak=max((price(d)+4+c+f+b-F,d) for d,f,b in cuts)
    assert peak[0]<=Q(40175,1000)<Q(7433,185)
    if c==7: assert 37*B<=102
    print('deep, c, peak, d, total mass',deep,c,*peak,B)

for deep,c in [(False,Q(0)),(False,Q(9,4)),(True,Q(9,4)),(True,Q(7))]:
    check(c,deep)
