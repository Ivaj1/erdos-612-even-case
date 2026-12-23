#!/usr/bin/env python3
"""Checker for Theorem A (all negative cases). Standard library, exact integers. Reads certificates.json."""
import json,os
from collections import deque
C=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.json')))
d0=lambda r:(r-1)*(3*r+2)
def block_ok(r,t,A,G,Q):
    k,d,p=2*r-1,t*d0(r),len(A)
    assert p==len(G)==len(Q) and min(A)>0 and min(G)>0
    for i in range(p):
        j=(i+1)%p
        assert Q[i]<=A[i]<=G[i]*Q[i] and G[i]+G[j]<=k and A[i-1]+A[i]+A[j]>=d+Q[i]
    assert A[0]<d and A[0]+Q[0]<=d+A[1] and G[0]+2<=k and G[-1]+2<=k
    D=2*sum(A)-(2*r*r-1)*p*t; assert D<0; return D
# 1. tables; rows t=b..2b-1 with the same G give every t>=b by additivity
got={}
for f in C['multipartite']:
    r,G,b=f['r'],f['g'],f['base']; ts=sorted(map(int,f['rows']))
    for t,A in f['rows'].items(): block_ok(r,int(t),A,G,[-(-a//g) for a,g in zip(A,G)])
    if ts==list(range(b,2*b)): got.setdefault(r,set()).add(('from',b))
    for t in ts: got.setdefault(r,set()).add(('only',t))
# 2. blocks with shared colours
for rt,A in C['coloured'].items():
    r,t=map(int,rt.split(',')); k,d,p=2*r-1,t*d0(r),len(A); S=[sum(x) for x in A]; tight=False
    for i in range(p):
        j=(i+1)%p
        for c in range(k):
            if A[i][c]:
                deg=S[i-1]+S[i]+S[j]-A[i-1][c]-A[i][c]-A[j][c]; assert deg>=d; tight|=deg==d
                assert any(A[i-1][x] for x in range(k) if x!=c)          # a neighbour in the previous layer
    D=2*sum(S)-(2*r*r-1)*p*t; assert D<0 and tight and all(len(x)==k for x in A)
    got[r].add(('only',t)); print(f'coloured block r={r} d={d} period={p} sum={sum(S)} defect={D}')
def covers(r,t):
    if any(x==('only',t) for x in got.get(r,())): return True
    return any(k=='from' and t>=b for k,b in got.get(r,()))
for r in range(2,66):
    miss=[t for t in range(1,60) if not covers(r,t)]
    assert miss==([1] if r in(2,6,7,8,9,10) else [1,2] if r in(3,4,5) else []),(r,miss)
print('tables: every t for 11<=r<=65; t>=2 for r=2 and 6<=r<=10; t>=3 for r=3,4,5')
# 3. the family for r>=66: r=r0+40n, J=J0+5n, gamma=g0+18n, kappa=k0+n, mu=m0+39n, y=(3r+5)//2
def mul(p,q):
    o=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): o[i+j]+=a*b
    return o
def add(*ps): return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]
def sc(c,p): return [c*x for x in p]
def nonneg(p): assert min(p)>=0,p     # polynomial in n with non-negative coefficients
assert sorted(map(int,C['family']))==list(range(66,106))
for r0,(J0,g0,k0,m0) in C['family'].items():
    r0=int(r0); r,J,g,ka,mu,y=[r0,40],[J0,5],[g0,18],[k0,1],[m0,39],[(3*r0+5)//2,60]
    d=add(sc(3,mul(r,r)),sc(-1,r),[-2]); be=add(mu,sc(6,J),ka); de=add(sc(2,r),sc(-1,g),[-1])
    Z=add(mu,[1],sc(2,mul(J,mu)),sc(3,mul(J,add(sc(2,J),[1])))); z=add(sc(2,add(mu,[1])),sc(2,mul(J,mu)),sc(3,mul(J,add(J,[1]))))
    le=lambda a,b:nonneg(add(b,sc(-1,a)))
    le([1],J); le(ka,add(mu,[1])); le(add(g,[1]),de); le(add(mu,[1]),mul(g,ka)); le([1],ka); le(Z,mul(g,add(ka,sc(6,J))))
    le(add(ka,sc(6,J)),Z); le([3],mu); le(add(d,be),add(mul(de,be),z)); le(add(sc(2,Z),y,[1]),d); le(y,Z)
    le(add(d,sc(3,y),[-2]),mul(sc(2,r),y)); le(sc(2,be),d); le(add(sc(2,r),[1]),sc(2,y))
    T=add(mul(add(sc(2,J),[1]),add(sc(2,be),sc(-2,r),[-1])),sc(-2,mul(r,r)),[3])
    le([1],sc(-1,add(mul(add(y,[-1]),T),mul(add(sc(2,y),sc(-2,r),[-1]),add(d,sc(-2,Z),y,[-2])))))
def fam(r):
    n=(r-66)//40; J,g,ka,mu=C['family'][str(r-40*n)]; J+=5*n;g+=18*n;ka+=n;mu+=39*n
    d=d0(r);y=(3*r+5)//2;k=2*r-1;E=2*J;be=mu+3*E+ka;zf=lambda h:mu+1+h*mu+3*(h*(h+1)//2);Z=zf(E);M=(d-2*Z+y-2)//(y-1)
    T=lambda u:zf(u) if u<=E else Z+(u-E)*(y-1); A=[];G=[];Q=[]
    for u in range(E+1): A+=[zf(E-u),d+be-zf(u)-zf(E-u),zf(u)];G+=[g,k-g,g];Q+=[ka+3*(E-u),be,ka+3*u]
    for u in range(E+1,E+1+M): A+=[1,d-T(u-1),T(u)];G+=[1,-(-(d-T(u-1))//y),-(-T(u)//y)];Q+=[1,y,y]
    return A+[1],G+[1],Q+[1]
for r in list(range(66,300))+[1000,2001]: block_ok(r,1,*fam(r))
print('family r>=66: all 40 residue classes proved (polynomials with non-negative coefficients); blocks built and checked for 66<=r<300, r=1000, 2001')
# 4. real graphs, measured edge by edge
def graph(sizes):                                 # sizes[i] = class sizes; classes with the same index are not joined between layers when shared
    V=[(i,c) for i,x in enumerate(sizes) for c,s in x for _ in range(s)]; by={}
    for v,(i,c) in enumerate(V): by.setdefault(i,[]).append(v)
    adj=[[w for ii in(i-1,i,i+1) for w in by.get(ii,()) if V[w][1]!=c] for i,c in V]
    return V,adj
def measure(sizes,d,name):
    V,adj=graph(sizes); D=[-1]*len(V); D[0]=0; q=deque([0])
    while q:
        v=q.popleft()
        for w in adj[v]:
            if D[w]<0: D[w]=D[v]+1; q.append(w)
    assert min(D)>=0 and min(map(len,adj))==d and max(D)==len(sizes)-1
    print(f'graph {name}: n={len(V)} min degree={d} distance between the ends={max(D)}')
A=C['coloured']['2,2']; measure([[(0,16),(1,16)]]+[[(c,s) for c,s in enumerate(x) if s] for x in A]*2+[[(0,16),(1,16)]],16,'r=2 d=16, 3-coloured, 2 blocks')
A=C['coloured']['6,2']; measure([[(0,200),(1,200)]]+[[(c,s) for c,s in enumerate(x) if s] for x in A[:40]]+[[(0,200),(1,200)]],200,'r=6 d=200, 11-coloured, first 40 layers')
print('ALL CHECKS PASSED')
