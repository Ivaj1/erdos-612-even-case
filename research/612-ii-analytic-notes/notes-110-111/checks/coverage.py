"""Compare CXI with earlier explicit words at rank four. No search or tuning."""
from pathlib import Path
import re


def up(a,b):
    return -((-a)//b)


def word(t, note):
    d = 11*t
    if note == 28:
        p = up(d,7)
        h = 1 + ((3-(7*p-d)) % 2)
        z = p+(6-(7*p-d)-3*h)//2
        b = up(h+z,3)
        x,y = h+z+2*(p-1),h
        out = [h]
        for a,m,c in [(p,p,1)]*2+[(b,b+z,b)]+[(1,p,p)]*3:
            out.extend([x,d+a-x-y,y+m-a])
            x,y = x+c-m,y+m-a
        return out
    p = up(d-1,7)
    def link(x):
        out = [1]
        for _ in range(5):
            out.extend([d-x,x+p-1,1])
            x += p-1
        return out
    if note == 70:
        q = up(d+4,22)
        x = 3*q
        z = d-5*(p-1)-x
        w = max(up(z,3),up(d+4-6*z,4))
        return [x,d+q-x-1,x]+link(x)+[z,d+w-z-1,z]+link(z)
    assert note == 81
    x = 2*up(d+5,19)
    z = d-5*(p-1)-x
    q = max(up(x,2),up(d+5-7*x,5))
    u = up(z,2)
    v = max(up(d+u-z-1,6),up(2*z+u-1,3))
    short = [z,d+u-z-1,1+v-u]
    return [x,d+q-x-1,x]+link(x)+short+short[::-1]+link(z)


def deficit(a,t):
    d = 11*t
    n = len(a)
    u = [sum(a[j%n] for j in [i-1,i,i+1])-d for i in range(n)]
    if min(a+u)<1 or max(a)>2*d:
        return None
    for i,x in enumerate(a):
        m = up(x,u[i])
        if m>8 or x+sum(max(0,a[j]-(8-m)*u[j]) for j in [i-1,(i+1)%n])>m*u[i]:
            return None
    return 4*t*n-sum(a)


def main():
    src = Path(__file__).resolve().parents[2]/"notes-21-103/src/L/LoomR4T17.lean"
    s = re.search(r'word4_17 : List Int := \[([0-9,\s]+)\]',src.read_text()).group(1)
    v = list(map(int,s.split(',')))
    for k in [1,2,3]:
        loss = deficit([x*k for x in v],17*k)
        assert loss == k
        print("XCV scaled",17*k,len(v),loss)
    old = {17}
    for note,threshold in ((28,216),(70,103),(81,58)):
        assert deficit(word(threshold,note),threshold)>0
        successes = [t for t in range(1,58) if (deficit(word(t,note),t) or 0)>0]
        print("Formula",note,"below stated threshold through 57",successes)
        old.update(successes)
    old_mult = {t for t in range(32,58) if any(t%j==0 for j in old)}
    assert len(old_mult)==14 and 34 in old_mult and 51 in old_mult
    print("Overlap including those direct evaluations and multiples",sorted(old_mult))
    print("Outside that comparison set",sorted(set(range(32,58))-old_mult))


if __name__ == '__main__':
    main()
