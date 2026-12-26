"""Compute the proposed scalar parameters. Lean checks the final choices.

For each mask, test the first excluded multiple of gcd(u,w). At fixed
radius and offset the resulting inequality is linear in the rank.
"""
from math import gcd

BASE = {8:(4100,1050000), 9:(37000,14000000)}
PROBE = 100000000


def gates():
    for w in range(1,36):
        yield (0,w), (w,1,1,1)
        for u in range(1,w+1):
            yield (u,w), (u*w,u+w,w,gcd(u,w))


def cap(t,q,start,gate):
    b,z,v,_ = gate
    return max(5696*b//(3*t),
               (17088*start*b+2848*(3*q+217)*z+8544*(q+36)*v)//(9*t*start+9*q+651))


def first(t,gate,reach,offset,ceiling):
    b,z,v,g = gate
    excluded = (ceiling//g+1)*g
    return (2848*offset*z+8544*reach*v-3*offset*excluded)//(9*t*excluded-17088*b)+1


def costs(t,start,reach,offset):
    yield (0,0), (8544*(2*reach+36)-3*offset)//(9*t)+1
    for name,gate in gates():
        yield name, first(t,gate,reach,offset,cap(t,PROBE,start,gate))


def analyze(t,reach):
    # Select a specification whose permissions are contained in the
    # mask used by the C++ search. The checker recomputes its own mask.
    q,rank = BASE[t]
    start = max(first(t,e,PROBE+36,3*PROBE+217,cap(t,q,rank,e)) for _,e in gates())
    changed = sum(cap(t,q,rank,e)!=cap(t,PROBE,start,e) for _,e in gates())
    offset = 3*(reach+35-t)+1
    best = max(r for _,r in costs(t,start,reach,offset))
    return PROBE,start,changed,best,offset


if __name__=='__main__':
    for t,J in [(8,40),(9,260)]:
        q,start,changed,rank,offset = analyze(t,J)
        binding = [pair for pair,r in costs(t,start,J,offset) if r==rank]
        print('t',t,'J',J,'q',q,'start',start,'changed caps',changed,
              'rank',rank,'offset',offset,'binding',binding)
