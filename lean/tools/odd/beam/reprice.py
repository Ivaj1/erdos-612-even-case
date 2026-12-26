"""Optional proposal-stage LP on the two frozen triangulations.
Run from lean/ with NumPy, SciPy, g++ and one BLAS thread. Output goes
to a new directory. No output of this script is assumed in theorems.
"""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import numpy as np
import scipy.sparse as sparse
from scipy.optimize import linprog

HERE=Path(__file__).resolve().parent

def compiler(folder):
    src=(HERE.parent/'cross'/'controls.cpp').read_text()
    src=src.replace('for(int q=3*t/4','for(int q=5').replace('||r<193','||r<32')
    src=src.replace('t==8?listctl(t,U,1/(r-1./3),1,tri,out.data()):','')
    code=folder/'search.cpp'
    code.write_text(src)
    exe=folder/'search'
    sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',str(code),'-o',str(exe)],check=True)
    return exe

def solve(name,exe,output):
    src=HERE/(name+'.json')
    data=json.loads(src.read_text())
    rank,t,U,D=[data[k] for k in ('r','t','cutoff','unit')]
    # Use only the planar geometry. Restore the vertex order used by the LP.
    V=np.array(data['vertices'])[:,:2]/D
    T=np.array(data['faces'])
    M=len(T)
    order=np.frombuffer(bytes.fromhex((HERE/(name+'.order')).read_text()),dtype=np.uint8)
    T=np.where(np.unpackbits(order)[:M,None],T[:,[0,2,1]],T)
    X=np.ascontiguousarray(V[T])
    g=np.linalg.inv(np.concatenate([np.ones((M,3,1)),X],axis=2))[:,1:,:]
    if t==9:
        gap=np.minimum(14-21.34/(rank-1/3)-V.sum(axis=1),
                       13.5-17.01/(rank-1/3)-V[:,0]-.5*V[:,1])
    else:
        gap=12-16.001/(rank-1/3)-V.sum(1)
    vlim=np.maximum(0,gap*.12499)
    edges=Counter(tuple(sorted((i,j))) for a,b,c in T for i,j in [(a,b),(b,c),(c,a)])
    vlim[np.abs(V[:,0]-V[:,1])<1e-8]=0
    for (i,j),v in edges.items():
        if v==1 and max(V[i,1],V[j,1])>1e-10:vlim[i]=vlim[j]=0
    fee=1./rank
    raw=sp.check_output([exe,str(t),str(rank),str(fee)],input=X.tobytes())
    z=np.frombuffer(raw,dtype=np.float64).reshape(-1,13)
    k,p,q,w=z[:,:4].T.astype(int)
    a,b=g[:,0],g[:,1]
    v=np.vstack([(w-q)[:,None]*a[k]+(q-p)[:,None]*b[k],a,-b,b-a,
                 a+(5/(U-6))*b,-b-(5/(U-6))*a])
    ind=np.vstack([T[k],T,T,T,T,T])
    rhs=np.r_[p+q+w-3*t-np.maximum(q-t,0)*fee,np.ones(2*M),
              np.full(M,1-(3*t-2)/(U-1)-.0001),np.full(2*M,(U+7-3*t-.005)/(U-6))]
    rows=len(rhs)
    A=sparse.coo_matrix((v.flatten(),(np.repeat(np.arange(rows),3),ind.flatten())),
                        shape=(rows,len(V))).tocsr()
    gap=np.maximum(1e-6,np.minimum(.1,abs(v).sum(1)*.52e-11+1e-6))
    B=sparse.hstack([A,np.ones((rows,1))],format='csr')
    obj=np.zeros(B.shape[1]);obj[-1]=-1
    bound=np.r_[vlim,.1]
    result=linprog(obj,B,rhs-gap,bounds=np.stack([-bound,bound],axis=1),
                   method='highs-ipm',options={'threads':1,'ipm_optimality_tolerance':1e-9})
    if not result.success:raise RuntimeError(result.message)
    for vertex,h in zip(data['vertices'],result.x[:-1]):
        vertex[2]=round(h*D) if vertex[0]!=vertex[1] else 0
    target=output/src.name
    target.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(name,'rows',rows,'LP margin',-result.fun,'byte-identical',target.read_bytes()==src.read_bytes(),flush=True)

if __name__=='__main__':
    dest=Path(sys.argv[1])
    dest.mkdir()
    with tempfile.TemporaryDirectory() as work:
        exe=compiler(Path(work))
        for name in ('small','large'):solve(name,exe,dest)
