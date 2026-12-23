#!/usr/bin/env python3
"""Independent check of the lower bound (Theorem B) for one pair (r,t). Needs numpy.
usage: check_lower.py r t [m]
It recomputes a potential from scratch on states (b,c,v,T): sizes b,c of two consecutive layers, clique number v of the
second, and T = smallest size allowed for the next layer (capped at lo+X), with a direct search for T instead of a formula.
Convergence of the iteration means that no sequence of sizes satisfying (S) and (P) has mean below t(2r^2-1)/2."""
import sys, numpy as np, time
r,t=int(sys.argv[1]),int(sys.argv[2]); k=2*r-1; d=t*(r-1)*(3*r+2); p=t*(2*r*r-1)
m=int(sys.argv[3]) if len(sys.argv)>3 else -(-3*p//2)-2
assert 2*(m+1)-p>=2*p-4
X=8; BIG=10**9; t0=time.time(); I=np.arange(m+1,dtype=np.int64)
def lo(b,c,v): return np.maximum(1,d+(c+v-1)//v-b-c)                      # (S)
def okP(b,c,e,f,s,v):                                                       # (P) for the window b,c,e,f ; clique numbers s of c, v of e
    A=np.zeros(np.broadcast(b,c,e,f).shape,bool); B=A.copy()
    for y in range(0,min(v,k-s)+1): A|=(s+y)*d<=s*b+(s+y-1)*(c+e)+y*f
    for y in range(0,min(s,k-v)+1): B|=(y+v)*d<=y*b+(y+v-1)*(c+e)+v*f
    return A&B
b,c,e=I[1:,None,None],I[None,1:,None],I[None,None,1:]
# level[s][v][b,c,e] = largest x<=X such that every next size f < lo(c,e,v)+x violates (P); X+1 if no f<=m works
level={}
for s in range(1,k+1):
    for v in range(1,k+1):
        l=lo(c,e,v); L=np.zeros((m,m,m),np.int8); alive=np.ones((m,m,m),bool)
        for x in range(X):
            alive&=~okP(b,c,e,l+x,s,v); L[alive]=x+1
            if not alive.any(): break
        level[s,v]=L
print('levels',round(time.time()-t0,1),'s',flush=True)
phi=np.zeros((k+1,X+1,m,m),np.int64)                                        # phi[v][x][b-1][c-1]
phi[:]=np.minimum(0,2*(I[1:,None]+I[None,1:])-2*p)
valid={v:(I[1:]>=v) for v in range(1,k+1)}                                   # clique number v needs at least v vertices
it=0
while True:
    it+=1; changed=False
    for s in range(1,k+1):
        l=lo(I[1:,None],I[None,1:],s)                                        # b,c
        g=np.full((m,m,m),BIG)                                               # cheapest arrival from which size e is allowed next
        for x in range(X+1):
            a=(e>=(l+x)[:,:,None])
            g=np.where(a,np.minimum(g,phi[s][x][:,:,None]),g)
        g[:,~valid[s],:]=BIG
        nd=g+2*e-p
        for v in range(1,k+1):
            L=level[s,v]
            for x in range(X+1):
                z=np.where((L==x)&(nd<0),nd,0).min(axis=0)                   # over b -> [c][e]
                z[:,~valid[v]]=0
                w=z<phi[v][x]
                if w.any(): phi[v][x][w]=z[w]; changed=True
    if not changed: break
    if phi.min()<-20*p: print('DIVERGES: mean below target is possible for (S),(P)'); sys.exit(1)
print(f'r={r} t={t} d={d} m={m}: converged after {it} rounds, min potential {phi.min()} (4-2p={4-2*p}), {time.time()-t0:.0f} s')
assert phi.min()>=4-2*p
print(f'PROVED (S)+(P) => 2*sum >= {p}*L - {2*p-4} for sequences of L sizes <= {m}')
