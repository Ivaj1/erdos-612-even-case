"""E612 t=7. Whole-band sweep. Exact integers. No input file, certificates or rank loops."""
from heapq import heappop, heappush

R=39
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

Q0=63;Scale=1
def rows(p,q,w):
    u=q-w;v=q-p;k=q-p-w;j=Scale*(2*q-21)+7-q;hh=2*q-21
    L=Q0*R
    upper=lambda a:a*Q0 if a>=0 else a*R
    # d=(x-l)/N, Y=l/N
    P=[(0,-Q0,-N),
      (L*v,L*(v-p),N*(L*p*hh+upper(p*(j+v)))),
      (-L*w,L*(q-2*w),N*(L*w*hh+upper(w*j-(q-w)*v))),
      (L*k,L*k,N*(L*p*hh+upper(p*j))),
      (0,L*k,N*(L*w*hh+upper(w*j-v*k))),
      (L*k,2*L*k,N*(L*(p+w)*hh+upper((p+w)*j-v*k)))]
    return P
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
        for l,r,u,v in K+[(U,10*N,-3*N//5,K[-1][2]*U+K[-1][3]+3*N*U//5)]:
            x,y=max(i,l),min(j,r)
            if x>y:continue
            # (u*x+v)/N^2 <= x/N+6*Y
            for a,b,c in top:
                x,y=clip(x,y,6*N*a+b*(u-N),6*N*c-b*v)
                if x>y:break
            if x<=y:z,e=min(z,x),max(e,y)
        if max(0,z-ceil(N*s,R))<min(U,e):yield max(0,z-ceil(N*s,R)),min(U,e),g,f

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
C8=136500
def proof(emit=None):
    K=[(0,U,0,0)]
    T=list(terms(20))
    print("candidates",len(T))
    for i in range(1,100):
        K=update(K,20,T,emit)
        if not any(g for x,y,g,f in restrictions(K,T)):
            print('profiles',i,'last',K)
            return K
    raise AssertionError("incomplete sweep")
if __name__=='__main__':proof()
