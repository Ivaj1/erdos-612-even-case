"""E612 t=7. Whole-band sweep. Exact integers. No input file, certificates or rank loops."""
from heapq import heappop, heappush

R=25
N=100000
U=505*N//100
def ceil(a,b):return -((-a)//b)

def clip(i,j,a,b):
    # Outer integer interval covering [i,j] intersected with a*x <= b
    if a>0:j=min(j,ceil(b,a))
    if a<0:i=max(i,b//a)
    if a==0 and b<0:j=i-1
    return i,j

def eliminate(P):
    constraints=[(a,c) for a,b,c in P if b==0]
    for a,b,c in P:
        if b>0:
            for d,e,f in P:
                if e<0:constraints.append((b*d-e*a,b*f-e*c))
    return constraints

Q0=29;Scale=1
def cut0(P):
    pos=[a for a in P if a[-2]>0];neg=[a for a in P if a[-2]<0]
    ans=[a[:-2]+a[-1:] for a in P if a[-2]==0]
    for a in pos:
        for b in neg:ans.append(tuple(a[-2]*b[i]-b[-2]*a[i] for i in range(len(a)) if i!=len(a)-2))
    return list(set(ans))
def rows(p,q,w):
    u=q-w;v=q-p;s=u+v;k=Scale;b=21*k+p-7-2*q*k
    P=[(0,-1,1,v,0),(-1,-1,u+1,-u,0),
       (0,0,R,0,N),(0,0,-Q0,0,-N),(0,0,0,-1,0),(0,0,-1,1,0),
       (v,v-p,p*b,v*(u+p),N*p*(2*q-21)),
       (-w,q-2*w,w*b+q*v,-u*(v+w),N*w*(2*q-21))]
    return cut0(cut0(P))
def terms(t):
    for q in range(11,20):
        for p in range(1,21-q):
            for w in range(1,22-q-p):
                s=2*q-p-w;m=p+q+w-21
                assert m<=0
                assert 0<s<=54
                g=max(0,ceil(-N*t*m,s))
                f=max(-N,ceil(N*((q-w)-5*(q-p)-t*m),s))

                P=rows(p,q,w)

                if g==0 and f==-N:continue
                i,j=0,10*N
                for a,c in eliminate(P):i,j=clip(i,j,a,c)
                if i>j:continue
                assert g<=8*N and f<=8*N
                yield i,j,g,f,s,[(a,b,c) for a,b,c in P if b>0]

def restrictions(K,tables):
    for i,j,g,f,s,top in tables:
        z,e=10*N,0
        for l,r,u,v in K:
            x,y=max(i,l),min(j,r)
            if x>y:continue
            # (u*x+v)/N^2 <= x/N+6*Y
            for a,b,c in top:
                x,y=clip(x,y,6*N*a+b*(u-N),6*N*c-b*v)
                if x>y:break
            if x<=y:z,e=min(z,x),max(e,y)
        if max(0,z)<min(U,e):yield max(0,z),min(U,e),g,f

def amounts(K,tables):
    unsorted=list(restrictions(K,tables))+[(0,U,0,-N)]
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

def entry(intervals):
    return C8*N*N//10000-sum((y-x)*f for x,y,g,f,M,A in intervals)

def update(K,t,T,emit=None):
    ins=list(amounts(K,T))
    C=entry(ins)
    B=[]
    for x,y,g,f,M,A in ins:
        u=f-g;v=C+A-M-u*x
        assert -20*N<=u<=8*N
        if B and B[-1][2:]==(u,v): B[-1]=(B[-1][0],y,u,v)
        else:B.append((x,y,u,v))
    if emit:emit(K,t,C,ins,B)
    return B
BANDS=[(26,30,13080),(31,39,13250)]
def proof(band,emit=None):
    global R,Q0,C8
    first,last,c=band
    R=first-1;Q0=last-1;C8=c*10
    print("band",first,last,c)
    K=[(0,U,0,0)]
    T=list(terms(20))
    print("candidates",len(T))
    for i in range(1,400):
        K=update(K,20,T,emit)
        if not any(g for x,y,g,f in restrictions(K,T)):
            print('profiles',i,'last',K)
            return K
    raise AssertionError("incomplete sweep")
if __name__=='__main__':
    assert __debug__
    for band in BANDS:proof(band)
