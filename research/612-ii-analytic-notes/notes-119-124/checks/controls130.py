"""Independent rational checks of the formulas, auxiliary to the Lean proof."""
from fractions import Fraction as Q
def c(a,b):return -(-a//b)
def accept(a,t,R):
 d=(3*R-1)*t;n=len(a)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1 or min(a)<1:return False
 m=[c(x,p) for x,p in zip(a,u)]
 if max(m)>2*R:return False
 for i in range(n):
    if a[i]+sum(max(0,a[j]-(2*R-m[i])*u[j]) for j in (i-1,(i+1)%n))>m[i]*u[i]:return False
 return True
breaks=[105,168,210,280,420,480,560,630,720,840,1008,1120,1344,1470,1680,2016]
slopes=[3750,3519,3250,2735,2500,2346,2000,1821,1725,1557,1160,1000,741,625,334,67,0]
def f(x):
    return slopes[sum(420*x>b for b in breaks)]
def F(x):
    t=0;v=0
    for b,m in zip(breaks,slopes):
        v+=m*max(0,min(b,420*x)-t)
        t=b
    return Q(v,4200000)
def loss():
    a={}
    for q in range(13,22):
        rows=[]
        for p in range(1,23-q):
            for w in range(1,min(p,23-q-p)+1):
                h=Q(2*q-24,q-p-w)
                t=(q-w)*f(p*h)+(q-p)*f(w*h)-10000*(24-q-p-w)
                assert t>=0
                rows.append(t)
        a[q]=len(rows),min(rows)
    print('Slope counts and least slack by q',a,sum(v[0] for v in a.values()))
def P(r,A,B):
    if B>A:return -P(r,B,A)
    I=A+min(3*B,2*B+2*r)
    G=max(0,Q(57*r-4*I,64))
    U=12*r-14-A-B
    V=max(0,Q(U,12),Q(4*U-r,44))
    return min(Q(A-B,3)+(r-Q(1,3))*min(r*(F(Q(A,r))-F(Q(B,r))),G),(r-4)*V)
def W(r,A,B):
    U=12*r-14-A-B
    return (r-4)*max(0,min(Q(U,11),max(Q(9*U-2*r,99),Q(U,12)+Q(max(0,12*B+2*U-11*r),288))))
def test(r,a):
    n=len(a);d=24*r-8
    assert accept(a,8,r) and max(a)<=2*d
    x=lambda i:a[i%n]
    u=lambda i:x(i-1)+x(i)+x(i+1)-d
    mark=lambda i:2*(x(i)+x(i+1))<d
    double=lambda i:mark(i) and mark(i+3)
    low=lambda i: u(i+1)+u(i+2)+u(i+3)<=24
    def closed(i):return all(mark(i+3*j) for j in range(n))
    def ahead(i):
        for j in range(n):
            if not double(i+3*j):return False
            if low(i+3*j):return True
        return False
    def arm(L,A,p,q,w):
        return w==1 and 13<=q<=18 and p>=5 and p+q<=23 and L<=r-6 and A>4*r+L+2
    def reserve(A,B):return Q(r-1,10)*max(0,12*r-14-A-B+max(0,Q(B,r)-2))
    M=K=negative=boundary=raw=0
    for i in range(n):
        L,A,Z,R=x(i),x(i+1),x(i+3),x(i+4)
        if mark(i):
            for e,b in [(A,L),(L,A)]:
                assert P(r,e,b)<=W(r,e,b)<=reserve(e,b)
        if double(i):
            p,q,w=u(i+1),u(i+2),u(i+3)
            c=r*(p+q+w-24)+8-q
            bad=arm(L,A,p,q,w) or arm(R,Z,w,q,p)
            if bad:assert p+q+w in (23,24)
            b=P(r,A,L)+c-P(r,R,Z)
            if b<0:
                assert bad and b>=-r
                negative+=1
            raw+=b
            if low(i):
                for e,g in [(A,L),(Z,R)]:assert W(r,e,g)-P(r,e,g)>=Q(r*(r-4),396)
            else:
                assert W(r,R,Z)-W(r,A,L)<=c
                assert W(r,L,A)-W(r,Z,R)<=c
            if not closed(i):
                K+=bad
                M+=ahead(i) and not ahead(i+3)
            else:assert Q(9*r+5,24)*(R-Z-A+L)<=c
        elif mark(i):boundary+=reserve(L,A)+P(r,A,L)
        elif mark(i+3):boundary+=reserve(R,Z)-P(r,R,Z)
    E=sum(a)-8*r*n
    joint=Q(r*(r-4),198)*M-r*K
    assert joint<=raw+boundary<=(3*r-1)*E
    print('r, n, M, K, negative, joint, raw, boundary, E',r,n,M,K,negative,joint,raw,boundary,E)
    return M,K,negative,joint,raw,boundary,E
loss()
for r in (200,500):
    assert test(r,[8*r]*5)[-1]==0
    assert test(r,[r,10*r,13*r+6])[0]==0
for h in (6,9,19):
    r=100*h;d=24*r-8
    a=[2*d,2*d,75*h]+[v for j in range(h) for v in (900*h-12*j,1425*h+2+9*j,75*h+3*j+3)]+[888*h,2*d,2*d]
    M,K,neg,joint,raw,bnd,E=test(r,a)
    assert M==1 and K==neg==h and joint<0 and raw<=-h*Q(3*r-1,16) and raw+bnd>0 and E==15368*h-64
    assert test(r,a[::-1])[:3]==(M,K,neg)
    a2=[2*d,2*d,75*h,900*h,1425*h+2,75*h+3,900*h-12,2*d,2*d]
    assert test(r,a2)[3]>0
