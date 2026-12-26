"""Optional floating-point search for the v18 surface.

The integer checker is the acceptance test. Different solvers and CPUs
can change the refinement path. Never overwrite the supplied witnesses.
"""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack
from scipy.spatial import Delaunay
from verify import verify, orient


class Mesh:
    def __init__(self, divisions, height):
        self.vertices, self.faces, self.ids = [], [], {}
        for i in range(divisions):
            for j in range(divisions-i):
                for w in (1, -1):
                    if w == -1 and i+j == divisions-1:
                        continue
                    x, z = i+(w<0), j+(w<0)
                    self.faces.append([self.vertex(np.array([height*(a+b*.5)/divisions,
                                                           height*b*.5/divisions]))
                                       for a,b in [(x,z),(x+w,z),(x,z+w)]])

    def vertex(self, point):
        key=tuple(np.round(point,getattr(self,"precision",8)))
        if key not in self.ids:
            self.ids[key]=len(self.vertices)
            self.vertices.append(point)
        return self.ids[key]

    def split(self, face, line, tol):
        if face not in self.faces:
            return
        for i in range(3):
            a,b=face[i],face[(i+1)%3]
            x,y=self.vertices[a],self.vertices[b]
            u,v=x@line[:2]+line[2],y@line[:2]+line[2]
            if min(u,v)<-tol and max(u,v)>tol:
                m=self.vertex((u*y-v*x)/(u-v))
                if m in (a,b) or any(a in t and b in t and m in t for t in self.faces):
                    continue
                for j,tri in enumerate(self.faces):
                    if a in tri and b in tri:
                        e=next(k for k in tri if k not in (a,b))
                        self.faces[j]=[a,m,e]
                        self.faces.append([m,b,e])


def search(exe, t, rank, first=None):
    if t==8:
        height,base,beta,fee,cutoff,stop=11.68,11.68,1.,.00519,50,.012
        mesh=Mesh(7,height)
    elif first is None:
        height,base,beta,fee,cutoff,stop=13.993,13.499,.501,.000025,60,.0014
        mesh=Mesh(0,height)
        for v in Mesh(10,height).vertices:
            if v[0]+beta*v[1]<=base:
                mesh.vertex(v)
        for z in np.linspace(0,(height-base)/(1-beta),6):
            mesh.vertex(np.array([base-beta*z,z]))
        mesh.faces=Delaunay(np.array(mesh.vertices)).simplices.tolist()
    else:
        height,base,beta,fee,cutoff,stop=14-22/rank,13.5-17.2/rank,.5,1.0001/rank,60,.0003
        mesh=Mesh(0,height)
        mesh.precision=11
        mesh.faces=first[1].tolist()
        for pt in first[0]:
            f,g=pt[0]+pt[1]/2,sum(pt)
            shrink=max(0,(13.993-height)*max(0,g-13.25)/(13.993-13.25),
                        (13.499-base)*max(0,f-12.8)/(13.499-12.8))
            mesh.vertex(pt*(1-shrink/max(1,f)))
        assert len(mesh.vertices)==len(first[0])

    for iteration in range(28):
        T=np.array(mesh.faces)
        V=np.array(mesh.vertices)
        X=V[T]
        if t==9:
            area=((X[:,1,0]-X[:,0,0])*(X[:,2,1]-X[:,0,1])-
                  (X[:,2,0]-X[:,0,0])*(X[:,1,1]-X[:,0,1]))
            T=T[abs(area)>1e-14]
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
                         a+(5/(U-6))*b,-b-(5/(U-6))*a])
        rhs=np.r_[p+q+w-3*t-np.maximum(q-t,0)*fee,np.ones(2*M),
                  np.full(M,1-(3*t-2)/(U-1)-(.006 if t==8 else .0001)),
                  np.full(2*M,(U+7-3*t-(.1 if t==8 else .005))/(U-6))]
        ids=np.vstack([T[k],T,T,T,T,T])
        A=coo_matrix((coeff.flatten(),(np.repeat(np.arange(len(rhs)),3),ids.flatten())),
                     shape=(len(rhs),len(V))).tocsr()
        A=hstack([A,np.ones((len(rhs),1))],format='csr')
        c=np.zeros(len(V)+1)
        c[-1]=-1
        dist=height-V.sum(axis=1)
        if t==9:
            dist=np.minimum(dist,base-V[:,0]-beta*V[:,1])
        wall=abs(dist)<1e-8
        if first is not None:
            wall[:]=False
            edges=Counter(tuple(sorted((i,j))) for a,b,c0 in T for i,j in [(a,b),(b,c0),(c0,a)])
            for (i,j),n in edges.items():
                if n==1 and (V[i,1]>1e-10 or V[j,1]>1e-10):
                    wall[i]=wall[j]=True
        bounds=np.full((len(V)+1,2),[-100.,100.])
        bounds[:-1,1]=np.maximum(0,dist*(.12 if t==8 else .124))
        bounds[:-1,0]=-bounds[:-1,1]
        bounds[np.where(wall|(abs(V[:,0]-V[:,1])<1e-8))[0]]=0
        opt=linprog(c,A,rhs,bounds=bounds,method='highs-ipm',options={'threads':1})
        if not opt.success:
            raise RuntimeError(opt.message)
        print(t,rank,iteration,len(V),len(T),-opt.fun,flush=True)
        if -opt.fun>stop:
            break
        cuts={}
        for j in np.flatnonzero(opt.ineqlin.marginals[:len(rows)]<-1e-8):
            idx=k[j]
            for line in rows[j,4:].reshape(3,3).copy():
                norm=np.linalg.norm(line[:2])
                if t==9:
                    line[2]+=(.0025 if first is not None else .00110)*norm
                vals=X[idx]@line[:2]+line[2]
                if vals.min()<-1e-6 and vals.max()>1e-6:
                    score=-opt.ineqlin.marginals[j]*(-min(vals))/norm
                    if idx not in cuts or score>cuts[idx][0]:
                        cuts[idx]=score,line
        if not cuts:
            break
        limit=max(5,len(mesh.faces)//(16 if t==8 else 10))
        for idx in sorted(cuts,key=lambda z:-cuts[z][0])[:limit]:
            mesh.split(T[idx].tolist(),cuts[idx][1],1e-7 if t==8 else 1e-8)
    return V,T,opt.x[:-1]


def export(result, t):
    V,T,H=result
    D=10**11
    nodes=[]
    for (x,z),h in zip(V,H):
        a,b,v=round(x*D),round(z*D),round(h*D)
        if t==8 and abs(x+z-11.68)<1e-8:
            a,v=1168000000000-b,0
        if abs(x-z)<1e-8:
            a,v=b,0
        if abs(x+z-13.98625)<1e-8:
            a,v=1398625000000-b,0
        nodes.append([a,b,v])
    data={'unit':D,'vertices':nodes,'cutoff':50 if t==8 else 60}
    data['height']=1398625000000
    data['r']=1600
    data['faces']=[[i,j,k] if orient(nodes[i],nodes[j],nodes[k])>0 else [i,k,j]
                   for i,j,k in T.tolist()]
    return data


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Use python3 propose.py NEW_DIRECTORY")
    dest=Path(sys.argv[1])
    dest.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'controls'
        subprocess.run(['g++','-O3','-march=native','-std=c++17',
                        Path(__file__).parents[1]/'cross/controls.cpp','-o',exe],check=True)
        proposal=search(exe,9,1600,search(exe,9,50000))
        data=export(proposal,9)
        verify(data,9)
        name='u1600.json'
        (dest/name).write_text(json.dumps(data)+'\n')
        print("Equal to supplied data",data==json.loads(Path(__file__).with_name(name).read_text()))
