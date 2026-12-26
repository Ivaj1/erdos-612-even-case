"""Replay the price obstruction and pad it into a nondeficient word.
The complete-word calculation here is external. The Lean obstruction
uses six-layer realizability of every window, without needing padding.
"""
import re
from pathlib import Path


def check(m):
    r=5000*m
    d=27*r-9
    text=(Path(__file__).resolve().parents[3]/"Odd"/"CrossWalk.lean").read_text()
    runs=re.findall(r"^private theorem run\d+ : Segment ([0-9 ]+) :=",text,re.M)
    assert len(runs)==26
    seq=[]
    total=0
    x,z=63659*m-5,3841*m-5
    for run in runs:
        a,b,c,e,n,p,q,w=map(int,run.split())
        assert (x,z)==(a*m-5,b*m-5)
        for _ in range(n*m):
            y=d+p-x-z
            assert 2*(x+z)<d
            seq.extend([(x,p),(y,q),(z+q-p,w)])
            total+=r*(p+q+w-27)+9-q
            x+=w-q
            z+=q-p
            assert 2*(x+z)<d
        assert (x,z)==(c*m-5,e*m-5)
    assert total==-m*(r+19939)
    assert x==z==14104*m-5
    mass=sum(x-9*r for x,_ in seq)
    assert mass==19939*m
    print(f"r={r}, steps={len(seq)//3}, transfer cost={total}, half-path mass excess={mass}")

    path=seq+seq[::-1]
    widths=[3841*m-5]+[x for x,_ in path]+[3841*m-5,2*d]
    n=len(widths)
    caps=[widths[i-1]+x+widths[(i+1)%n]-d for i,x in enumerate(widths)]
    assert caps[1:-2]==[u for _,u in path]
    assert all(1<=x<=2*d for x in widths) and min(caps)>0
    for i,y in enumerate(widths):
        j=(i+1)%n
        z=widths[j]
        p,q,w=caps[i-1],caps[i],caps[j]
        count=(y+q-1)//q
        assert count+(z+w-1)//w<=2*r
        b=2*r-count
        assert y+max(0,widths[i-1]-b*p)+max(0,z-b*w)<=count*q
    excess=sum(widths)-9*r*n
    assert excess>0
    print("All cyclic contacts passed. Padded length",n,"and mass excess",excess)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for m in (1,2,19):
        check(m)
