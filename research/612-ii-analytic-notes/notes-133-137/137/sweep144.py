"""Exact two-slope transport for E612(ii), t=7. No rank loop. Outputs no table."""
import numpy as np

bands=((16,19,18),(20,25,18))
unit=1000
dims=(209,1041)
def up(x,y):return -((-x)//y)
def records(a,b):
    D=np.arange(1,209,dtype=np.int64)[:,None]
    L=np.arange(1,105,dtype=np.int64)[None,:]
    x=D+L
    A=[]
    for q in range(11,20):
        for p in range(1,21-q):
            for w in range(1,22-q-p):
                m=p+q+w-21; u=q-w;v=q-p;s=u+v
                assert s>0 and m<=0
                r=np.maximum.reduce([up(q*x-p*(x+L)+p*(p-7),p*(2*q-21)),
                    up(q*(L+v)-w*(x+L)+w*(p-7),w*(2*q-21)),
                    up(2*(x+L)+8,21),up(2*(x+L+w-p)+8,21),np.full_like(x,a)])
                k,l=np.where((r<=b)&(x>u)&((D>=s) if m==0 else True))
                i=k+1; j=i+6*(l+1); t=np.maximum(0,i-s); h=j+5*v-u
                A.append(np.stack([i,j,t,h,up(-20*unit*m*(i-t),s),r[k,l]-a],axis=1))
    I,J,K,H,G,d=np.vstack(A).T
    assert np.all((I<209)&(J<1041)&(K<209)&(H<1041)&(H>=0))
    return I,J,K,H,G,d

def transport(B,a,b,c,limit):
    # B at forced first moves. Include a positive run with integer total k.
    D=np.arange(dims[0]);Y=np.arange(dims[1])
    F=D-2*np.maximum(0,D-5*(a-1))//5
    base=-c*(b-a)*unit
    R=np.maximum.accumulate(B[:,::-1],axis=1)[:,::-1]
    # The common coordinate H+F(D) also represents H-20*k below zero.
    T=np.full((len(D),len(Y)+int(F[-1])),base,dtype=np.int64)
    for i in range(len(D)):
        T[i,F[i]:F[i]+len(Y)]=B[i]
    T=np.maximum.accumulate(T[:,::-1],axis=1)[:,::-1]
    for i in range(3,len(D)):
        T[i]=np.maximum(T[i],T[i-3])
    V=B.copy()
    for k in range(1,1+int(limit)//(20*unit)):
        t0=max(0,6-2*k);t=t0+(-k-t0)%3
        Q=np.full_like(B,base)
        Q[t:]=T[(D[t:]-t)[:,None],np.maximum(0,Y[None,:]-20*k+F[t:,None])]
        for t in range(k%3 or 3,1+min(2*k-6,14*k//11),3):
            Q[:-t]=np.maximum(Q[:-t],R[t:,np.maximum(0,Y-20*k+8*t)])
        V=np.maximum(V,Q-20*unit*k)
    V[0]=base
    return V

def solve(a,b,c,show=True):
    arcs=records(a,b)
    I,J,K,H,G,d=arcs
    banks=[]
    for j in (0,c):
        base=-j*(b-a)*unit
        V=np.full(dims,base,dtype=np.int64)
        for it in range(1,60):
            B=np.full_like(V,base)
            carry=V[K,H] if not j else np.maximum(np.where(G>0,-j*d*unit,base),np.minimum(V[K,H],top[K,H]-j*d*unit))
            np.maximum.at(B,(I,J),G+carry)
            V1=transport(B,a,b,j,B.max() if not j else cap)
            assert np.all(V1>=V)
            if np.array_equal(V1,V):break
            V=V1
        else:raise AssertionError("unfinished")
        if j==0:top=V;cap=int(B.max())
        banks.append((B,V))
        if show:print('band',a,b,'slope',j,'passes',it,'forced states',np.count_nonzero(B>base),'ceiling',int(B.max()))
    r=a+d;L=(J-I)//6;x=I+L
    reach=21*r-23-2*(x+L)
    bonus=np.minimum(16,np.maximum(0,11*r+24-x-11*L))
    lift=22*(r-3)*reach-(r-13)*(3*r-40)+11*(r-3)*bonus
    # bare terminal and the tilted bound at the least admissible rank
    need=G+np.maximum(0,V[K,H]+c*d*unit)
    slack=unit*(3*lift-440*I)-22*(3*r-1)*need
    if show:
        i=np.argmin(slack)
        print('transitions',len(G),'min scaled slack',int(slack[i]),'at',int(x[i]),int(L[i]),int(r[i]))
    assert np.all(slack>=0)
    return arcs,banks
if __name__=='__main__':
    assert __debug__
    for band in bands:solve(*band)
