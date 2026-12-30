"""E612 t=8. Whole-band sweep. Exact integers. No input file, certificates or rank loops."""
from itertools import combinations
from fractions import Fraction as Q
from heapq import heappop, heappush

R=92
N=100000
U=28*N//5
def ceil(a,b):return -((-a)//b)

def clip(i,j,a,b):
    # outer integer interval covering [i,j] intersected with a*x <= b
    if a>0:j=min(j,ceil(b,a))
    if a<0:i=max(i,b//a)
    if a==0 and b<0:j=i
    return i,j

def eliminate(P):
    constraints=[(a,c) for a,b,c in P if b==0]
    for a,b,c in P:
        if b>0:
            for d,e,f in P:
                if e<0:constraints.append((b*d-e*a,b*f-e*c))
    return constraints

def cut0(P):
    pos=[a for a in P if a[-2]>0];neg=[a for a in P if a[-2]<0]
    ans=[a[:-2]+a[-1:] for a in P if a[-2]==0]
    for a in pos:
        for b in neg:ans.append(tuple(a[-2]*b[i]-b[-2]*a[i] for i in range(len(a)) if i!=len(a)-2))
    return list(set(ans))
def rows(p,q,w):
    u=q-w;v=q-p
    P=[(0,-1,1,0,0),(1,2,5,0,12*N),
       (0,0,R,0,N),(0,0,-115,0,-N),(0,0,0,-1,0),(0,0,-1,1,0),
       (v,v-p,p*(p-8),v*(u+p),N*p*(2*q-24)),
       (-w,q-2*w,w*(w-8)+u*(v+w),-u*(v+w),N*w*(2*q-24))]
    return cut0(cut0(P))
def terms(t):
    for q in range(10,25):
        for p in range(1,26-q):
            for w in range(1,27-q-p):
                s=2*q-p-w;m=p+q+w-24
                if q==10 and m<2 or q<=12 and m<1:continue
                assert 0<s<=54
                g=max(0,ceil(-N*t*m,s))
                f=max(-13*N//10,ceil(N*((q-w)-4*(q-p)-t*m),s))
                if g==0 and f==-13*N//10:continue
                P=rows(p,q,w)
                i,j=0,U
                for a,c in eliminate(P):i,j=clip(i,j,a,c)
                if i>=j:continue
                assert g<=6*N and f<=6*N
                yield i,j,g,f,[(a,b,c) for a,b,c in P if b>0]

def restrictions(K,tables):
    for i,j,g,f,top in tables:
        z,e=U,0
        for l,r,u,v in K:
            x,y=max(i,l),min(j,r)
            if x>=y:continue
            # (u*x+v)/N^2 <= x/N+5*Y
            for a,b,c in top:
                x,y=clip(x,y,5*N*a+b*(u-N),5*N*c-b*v)
                if x>=y:break
            if x<y:z,e=min(z,x),max(e,y)
        if z<e:yield z,e,g,f

def amounts(K,tables):
    unsorted=list(restrictions(K,tables))+[(0,U,0,-13*N//10)]
    cuts=sorted(set(i for m in unsorted for i in m[:2]))
    todo=sorted(unsorted,reverse=True)
    L=[];F=[];A=M=0
    for x,y in zip(cuts,cuts[1:]):
        while todo and todo[-1][0]<=x:
            _,end,g,f=todo.pop()
            heappush(L,(-g,end));heappush(F,(-f,end))
        while L[0][1]<=x:heappop(L)
        while F[0][1]<=x:heappop(F)
        g,f=-L[0][0],-F[0][0]
        yield x,y,g,f,M,A
        M+=(y-x)*g;A+=(y-x)*f

def entry(K,intervals,t):
    C=C8*N*N//10000-sum((y-x)*f for x,y,g,f,M,A in intervals)
    for i,j,g,f,M,A in intervals:
        for l,r,u,v in K:
            left=max(i,l);right=min(j,r)
            if left>=right:continue
            # E>=15.30-4d/11+max(0,39/100*(K-d))
            E=max(min(C2*N*N//10000-4*N*x//11-1-A-f*(x-i)+(p*((u-N)*x+v))//100 for x in (left,right)) for p in (0,39))
            C=min(C,E)
    return C

def update(K,t,T,emit=None):
    ins=list(amounts(K,T))
    C=entry(K,ins,t)
    B=[]
    for x,y,g,f,M,A in ins:
        u=f-g;v=C+A-M-u*x
        assert -6*N<=u<=0
        if B and B[-1][2:]==(u,v): B[-1]=(B[-1][0],y,u,v)
        else:B.append((x,y,u,v))
    if emit:emit(K,t,C,ins,B)
    return B
def minimum(K):
    return min(2*v+(2*u+3*N)*x for l,r,u,v in K for x in (l,r))
def proof(trace=False,emit=None):
    K=[(0,U,0,0)]
    T={t:list(terms(t)) for t in [15]}
    print('candidates',len(T[15]))
    maximum=0
    for it in range(1,200):
        t=15
        K=update(K,t,T[t],emit)
        maximum=max(maximum,len(K))
        m=minimum(K)
        if trace or it%10==0 or m>36*N*N:
            print(it,t,len(K),K[0][3],m)
        if m>36*N*N:
            print('maximum pieces',maximum)
            return
    raise AssertionError("incomplete sweep")
C8=131100
C2=153000
if __name__=='__main__':proof()
