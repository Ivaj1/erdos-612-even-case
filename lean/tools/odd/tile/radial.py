"""External regression test only. Work on the union of the indicated probes.
Solve difference constraints with integer weights. No implication for the
full set of contacts or the evidence status of a single rank."""
from pathlib import Path
from math import lcm
from collections import deque
import re,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'port'))
from witness import test

def probes(t,L,H):
    walks=[('JumpWalk',f'mixed{t}_{L}',(55 if t==8 else 50)*t,
            220 if t==8 else 225,12 if t==8 else 14)]
    if t==8:walks += [('TileSamples','upper8',680,188,12),('TileSamples','lower8',680,216,12)]
    else:walks += [('TileSamples','lower9',1728,231,14)]
    for module,name,offset,x0,q0 in walks:
        text=(here.parents[2]/f'Odd/{module}.lean').read_text()
        table=text.split('def '+name+' : List Port.Step := [')[1].split(']')[0]
        data=[(x0,q0)]*2+[(int(x)-offset,int(u))
              for _,x,u in re.findall(r'\((\d+),(\d+),(\d+)\)',table)]
        if len(data)-2!={'mixed8_46':140,'mixed9_42':131,'upper8':137,'lower8':140,'lower9':131}[name]:
            raise ValueError(name)
        for i in range(len(data)-2):yield tuple(data[i:i+3])
    for m in range(1,9):
        for x in range(1,t*H//2+2):
            a,b=(x,t+m),(m-2*x,t+m)
            yield a,a,b
            yield a,b,a

def radial(a,b):
    x,y=a[0],b[0]
    u,v,w=y-x,2*x+y,x+2*y
    return (1 if u*v*w>0 else -1)*min(abs(u),abs(v),abs(w))*max(abs(x),abs(y),abs(x+y))

def active(t,L,H):
    count=0
    for a,b,c in sorted(set(probes(t,L,H))):
        x,y,z=a[0],b[0],c[0]
        p,q,w=a[1],b[1],c[1]
        assert x+y+z==q-t
        lb=max(L,(t-min(x,y,z))//t)
        rs=[r for r in range(lb,H+1) if test(r,t,x,y,z,p,q,w)]
        if rs:
            count+=len(rs)
            yield a,b,c,rs[0],rs[-1]
    print('Active ranks on distinct forward triples',count)

def solve(t,L,H,D,edges):
    # A(u)-A(v) <= Y+(phi(u)-phi(v))/(D*r). Reverse contacts
    # have identical weights. Use every diagonal as a common zero.
    K=lcm(*range(L,H+1))
    def node(a,b):return () if a==b else (a,b)
    graph={}
    for a,b,c,lo,hi in edges:
        g=radial(a,b)-radial(b,c)
        rhs=D*K*b[0]+g*(K//(hi if g>=0 else lo))
        for i,j in [(node(b,c),node(a,b)),(node(b,a),node(c,b))]:
            graph.setdefault(j,[])
            graph.setdefault(i,[]).append((j,rhs))
    A={i:0 for i in graph}
    Q=deque(A)
    active=set(Q)
    steps={i:0 for i in Q}
    while Q:
        i=Q.popleft();active.remove(i)
        for j,w in graph[i]:
            if A[j]>A[i]+w:
                A[j]=A[i]+w
                steps[j]=steps[i]+1
                if steps[j]>=len(graph):return False
                if j not in active:
                    active.add(j);Q.append(j)
    # Independent test of both extrema of the reciprocal-rank term.
    for a,b,c,l,u in edges:
        for r in [l,u]:
            for x,y,z in [(a,b,c),(c,b,a)]:
                s=A[node(x,y)]-A[node(y,z)]
                if r*s>K*(D*r*y[0]+radial(x,y)-radial(y,z)):raise ValueError((x,y,z,r))
    print('External finite test passed',t,L,H,'D',D,'cuts',len(A),'triples',len(edges))
    return True

if __name__=='__main__':
    for t,L,H in [(8,46,85),(9,42,192)]:
        data=list(active(t,L,H))
        if not solve(t,L,H,40,data):
            raise ValueError(f'No solution on the test set for t={t}, D=40')
