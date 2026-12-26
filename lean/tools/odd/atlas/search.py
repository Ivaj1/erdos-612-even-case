"""Optional search for the three new surfaces. Requires NumPy, SciPy and C++17.

A candidate from floating point optimization needs separate kernel verification.
This program never replaces any of the witnesses used by the build.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'strip'))
from propose import Mesh


def compile_search(directory):
    # Reuse the floating clipping routine with a larger search range for q.
    source = (HERE.parent/'cross'/'controls.cpp').read_text()
    for before, after in [('q=3*t/4', 'q=4'), ('U=t==8?50:60', 'U=50'),
                          ('(t!=8&&t!=9)||r<193', 't<6||t>8'), ('n=t==8?', 'n=t!=9?')]:
        if source.count(before)!=1:
            raise ValueError(before)
        source = source.replace(before, after)
    path = directory/'small.cpp'
    path.write_text(source)
    exe = directory/'small'
    subprocess.run(['g++','-std=c++17','-O3','-march=native',path,'-o',exe],check=True)
    return exe


def search(exe, t, rank, height):
    fee,cutoff,stop=1.0001/rank,50,.00015
    mesh=Mesh(8,height)
    for iteration in range(29):
        T=np.array(mesh.faces)
        V=np.array(mesh.vertices)
        X=V[T]
        buf=subprocess.run([exe,str(t),str(rank),str(fee)],input=X.tobytes(),
                           check=True,stdout=subprocess.PIPE).stdout
        rows=np.frombuffer(buf,dtype=np.float64).reshape(-1,13)
        k,p,q,w=rows[:,:4].T.astype(int)
        M,U=len(T),cutoff
        grad=np.linalg.inv(np.concatenate([np.ones((M,3,1)),X],axis=2))[:,1:,:]
        a,b=grad[:,0],grad[:,1]
        # Include the three monotonicities and large-cap tests.
        coeff=np.vstack([(w-q)[:,None]*a[k]+(q-p)[:,None]*b[k],a,-b,b-a,
                         a+(3/(U-4))*b,-b-(3/(U-4))*a])
        rhs=np.r_[p+q+w-3*t-np.maximum(q-t,0)*fee,np.ones(2*M),
                  np.full(M,1-(3*t-2)/(U-1)-(.006 if t==8 else .0001)),
                  np.full(2*M,(U+5-3*t-.1)/(U-4))]
        ids=np.vstack([T[k],T,T,T,T,T])
        A=coo_matrix((coeff.flatten(),(np.repeat(np.arange(len(rhs)),3),ids.flatten())),
                     shape=(len(rhs),len(V))).tocsr()
        A=hstack([A,np.ones((len(rhs),1))],format='csr')
        c=np.zeros(len(V)+1)
        c[-1]=-1
        dist=height-V.sum(axis=1)
        wall=abs(dist)<1e-8
        bounds=np.full((len(V)+1,2),[-100.,100.])
        bounds[:-1,1]=np.maximum(0,dist*(.12 if t==8 else .124))
        bounds[:-1,0]=-bounds[:-1,1]
        bounds[np.where(wall|(abs(V[:,0]-V[:,1])<1e-8))[0]]=0
        opt=linprog(c,A,rhs,bounds=bounds,method='highs-ipm',options={'threads':1})
        if not opt.success:
            raise RuntimeError(opt.message)
        print(t,rank,iteration,len(V),len(T),-opt.fun,flush=True)
        if -opt.fun>stop or len(T)>4500:
            break
        cuts={}
        for j in np.flatnonzero(opt.ineqlin.marginals[:len(rows)]<-1e-8):
            idx=k[j]
            for line in rows[j,4:].reshape(3,3).copy():
                norm=np.linalg.norm(line[:2])
                line[2]+=.0008*norm
                vals=X[idx]@line[:2]+line[2]
                if vals.min()<-1e-6 and vals.max()>1e-6:
                    score=-opt.ineqlin.marginals[j]*(-min(vals))/norm
                    if idx not in cuts or score>cuts[idx][0]:
                        cuts[idx]=score,line
        if not cuts:
            break
        limit=max(5,len(mesh.faces)//(16 if t==8 else 12))
        for idx in sorted(cuts,key=lambda z:-cuts[z][0])[:limit]:
            mesh.split(T[idx].tolist(),cuts[idx][1],1e-7 if t==8 else 1e-8)
    if -opt.fun <= 0:
        raise ValueError('No positive margin on the proposed mesh')
    return V,T,opt.x[:-1]


def export(result, t, r, cap):
    V,T,H = result
    D = 10**11
    nodes, faces = [], []
    for (x,z),h in zip(V,H):
        X,Z,M = (round(u*D) for u in (x,z,h))
        if abs(x+z-cap/100)<1e-8:
            X,M = cap*D//100-Z,0
        if abs(x-z)<1e-8:
            X,M = Z,0
        if 100*(X+Z+8*abs(M))>cap*D or not 0<=Z<=X:
            raise ValueError('invalid height')
        nodes.append([X,Z,M])
    for i,j,k in T.tolist():
        (x,z,_),(u,v,_),(l,m,_) = [nodes[b] for b in (i,j,k)]
        det = (u-x)*(m-z)-(v-z)*(l-x)
        if not det:
            raise ValueError('degenerate triangle')
        faces.append([i,j,k] if det>0 else [i,k,j])
    return dict(unit=D,vertices=nodes,cutoff=50,faces=faces,r=r,t=t,height=cap*D//100)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path, help='a new directory')
    args = parser.parse_args()
    args.destination.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_search(Path(tmp))
        for name,t,r,cap in [('six',6,32,840),('seven',7,34,1002),('oct',8,115,1185)]:
            data = export(search(exe,t,r,cap/100),t,r,cap)
            raw = json.dumps(data,separators=(',',':'))+'\n'
            (args.destination/(name+'.json')).write_text(raw)
            print(name, 'equal to supplied data', raw==(HERE/(name+'.json')).read_text(), flush=True)
