"""E612 t=9. Whole-band sweep. Exact integers. No input file, certificates or rank loops."""
from itertools import combinations
from fractions import Fraction as Q
from heapq import heappop, heappush

R=300
N=100000
U=17*N//2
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
    P=[(0,-1,1,0,0),(1,2,9,0,14*N),
       (0,0,R,0,N),(0,0,-360,0,-N),(0,0,0,-1,0),(0,0,-1,1,0),
       (v,v-p,p*(p-9),v*(u+p),N*p*(2*q-27)),
       (-w,q-2*w,w*(w-9)+u*(v+w),-u*(v+w),N*w*(2*q-27))]
    return cut0(cut0(P))
def terms(t):
    for q in range(11,29):
        for p in range(1,30-q):
            for w in range(1,31-q-p):
                s=2*q-p-w;m=p+q+w-27
                if q==11 and m<2 or q<=13 and m<1:continue
                assert 0<s<=54
                g=max(0,ceil(-N*t*m,s))
                f=max(-4*N,ceil(N*(2*(q-w)-13*(q-p)-t*m),s))
                if g==0 and f==-4*N:continue
                P=rows(p,q,w)
                i,j=0,U
                for a,c in eliminate(P):i,j=clip(i,j,a,c)
                if i>=j:continue
                assert 37*g<=N*16*t and 37*f<=N*(407+16*(t-37))
                yield i,j,g,f,[(a,b,c) for a,b,c in P if b>0]

def restrictions(K,tables):
    for i,j,g,f,top in tables:
        z,e=U,0
        for l,r,u,v in K:
            x,y=max(i,l),min(j,r)
            if x>=y:continue
            # (u*x+v)/N^2 <= 2*x/N+15*Y
            for a,b,c in top:
                x,y=clip(x,y,15*N*a+b*(u-2*N),15*N*c-b*v)
                if x>=y:break
            if x<y:z,e=min(z,x),max(e,y)
        if z<e:yield z,e,g,f
    for l,r,u,v in K:
        # B_* positive at some endpoint, slope of K in [-6,0].
        i,j=clip(max(l,635*N//100- ceil(57*N,R)),r,
                 R*(11*u-37*N),N*N*(103*54+540-54*R)-11*R*v)
        if i<j:yield i,j,0,0

def amounts(K,tables):
    unsorted=list(restrictions(K,tables))+[(0,U,0,-4*N)]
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
    # rational entry bound simplified using the crossed lines
    # E1=max(c_t, t/37*h+(1-.4t/37)*K, t/37*h+(1-.4t/37)*(c37-h)/.6)
    c=Q(35659,1000)-Q(165,R)
    ct=c if t==37 else Q(1007,25)-Q(239,R)
    h=Q(999,25)-Q(213,R)
    slope=Q(-54,25)
    w=3 if t==37 else 4
    V=Q(t,37)
    a=1-Q(2,5)*V
    k0=(0,ct*N*N)
    line3=(N*(V-a*Q(5,3))*slope,(V*h+a*Q(5,3)*(c-h))*N*N)
    last=(-w*N,(ct+w*(Q(17,2)-Q(18,R)))*N*N)
    # Bounds on each linear line rounded down, then exact minima by intersections
    scale=10**6
    def rnd(line):
        b,c=line
        return (int((b*scale)//1),int((c*scale)//1))
    base,other,outer=map(rnd,[k0,line3,last])
    pairs=[]
    for l,r,u,v in K:
        line=rnd((V*slope*N+a*u,V*h*N*N+a*v))
        pairs.extend([(l,r,base,other,line),(l,r,base,outer)])
    C=1000*N*N
    for l,r,*lines in pairs:
        points=set([l,r])
        for (b,c),(d,e) in combinations(lines,2):
            if b!=d:
                k=(e-c)//(b-d)
                for j in [k,k+1]:
                    if l<j<r:points.add(j)
        ix=sorted(points)
        for x,y,g,f,M,A in intervals:
            if x>=r or y<=l:continue
            for i,j in zip(ix,ix[1:]):
                p,q=max(x,i),min(y,j)
                if p>=q:continue
                bound=max(min((m-f*scale)*p+b,(m-f*scale)*q+b) for m,b in lines)
                C=min(C,bound//scale-A+f*x)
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
    return min(v+(u+5*N)*x for l,r,u,v in K for x in (l,r))
def proof(trace=False,emit=None):
    K=[(0,U,0,0)]
    T={t:list(terms(t)) for t in [37,51]}
    print('candidates',len(T[37]),len(T[51]))
    maximum=0
    for it in range(1,260):
        t=37 if K[0][3]<46*N*N else 51
        K=update(K,t,T[t],emit)
        maximum=max(maximum,len(K))
        m=minimum(K)
        if trace or it%10==0 or 2*m>125*N*N:
            print(it,t,len(K),K[0][3],m)
        if 2*m>125*N*N:
            print('maximum pieces',maximum)
            return
    raise AssertionError("insufficient progress")
if __name__=='__main__':proof()
