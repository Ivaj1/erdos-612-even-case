"""Reproduce the v8 plan parameters by integer arithmetic. Lean verifies
them and proves the matching lower bounds in HexPlans and HexLimits.
"""
from math import gcd
from pathlib import Path

L, H, K, N = 33423, 131071, 8544, 2848
CONFIG = {8: (4100, 1050000), 9: (37000, 14000000)}
ROOT = Path(__file__).resolve().parents[2]


def funds(t, J):
    Q, _ = CONFIG[t]
    B, R = (36-t)*L, N*J
    area = 3*R*R+3*R+1
    lower, upper = (0, 0), (None, None)
    for w in range(1, 36):
        if w == t:
            continue
        delta = abs(w-t)
        loss = B-(w-t)*(L if w > t else H)
        C = (loss*delta+Q-1)//Q
        k = N*delta
        fee = k*(K*(B-delta*L+(C if w > t else -C))+6*(H-L))
        need = (2*R+1)*fee-K*C*area
        if w > t:
            lower = max(lower, (-(-need//delta), w))
        elif upper[0] is None or -need//delta < upper[0]:
            upper = (-need//delta, w)
    return lower, upper


def masks(t, J, h):
    Q, start = CONFIG[t]
    J0 = Q+36
    h0 = 3*(J0+36)+1
    limits = []
    for u in range(36):
        for w in range(1, 36):
            if u == 0:  # single-coordinate test
                b, z, v, g = w, 1, 1, 1
            else:
                b, z, v, g = u*w, u+w, max(u, w), gcd(u, w)
            M = max(2*N*b//(3*t),
                    (6*N*start*b+N*h0*z+K*J0*v)//(9*t*start+3*h0))
            first = (M//g+1)*g
            rank = (N*h*z+K*J*v-3*h*first)//(9*t*first-6*N*b)+1
            limits.append((rank, u, w))
    return max(limits)


def plan(t):
    for J in range(36, 40001):
        (beta, top), (cap, bottom) = funds(t, J)
        if beta <= cap:
            break
    else:
        raise RuntimeError('No funded radius in search range')
    h = 3*(J+35-t)+1
    rank, u, w = masks(t, J, h)
    assert K*(2*J+36) < 9*t*rank+3*h
    needle = f'⟨Joint.T{t}.cfg,{J},{h},{rank},{beta}⟩'
    assert needle in (ROOT/'Odd/HexPlans.lean').read_text()
    print(f't={t}, J={J}, h={h}, rank={rank}, beta={beta}, fees=({bottom},{top}), mask=({u},{w})')
    return rank


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    stops = [128, 140, 757, plan(8), plan(9)]
    csv = 't,first_r,last_r_inclusive,count\n'
    for t, stop in enumerate(stops, 5):
        csv += f'{t},18,{stop-1},{stop-18}\n'
    assert csv == (ROOT.parent/'out/odd-v8/pending.csv').read_text()
    n = sum(x-18 for x in stops)
    assert n == 9058425
    print(n, 'remaining,', 13582215-n, 'newly classified.')
