"""Closed construction, no searches or classification certificates."""
t=11
P=(3*t+1)//2
m=P-1
slope=[668,28363,32482,38024,44215,51104,56493,57917,62820,65584,66161,67049,67379,70941,72922,75462,78050,79441,82240,82846]
directions=[[16,18,1],[16,17,1],[14,18,1],[15,17,1],[17,16,1],[18,16,1],[15,17,1],[13,18,1],[12,18,2],[11,18,2],[10,19,2],[9,19,2],[8,20,2],[10,18,3],[8,19,3],[9,18,4],[7,19,4],[6,20,4],[6,19,5],[5,20,5]]
order=[2,1,3,4,5,6,7,8,9,10,12,11,14,15,17,16,18,19,13,0]
base=[32813,28470,37820,43287,50589,56085,57503,62573,65205,65894,67362,66744,72134,75206,79340,77329,81818,82501,70552,1294]
U=[[50,75,0,0,0,0,0,0,-6,0,0,16,0,0,6,0,0,9,26,36],
   [0,50,50,0,0,0,0,0,-6,0,7,17,0,0,6,0,0,10,29,44],
   [0,0,50,-17,40,0,0,0,0,0,6,14,0,0,0,0,0,8,23,26],
   [0,0,0,50,62,0,0,0,-8,6,9,22,0,0,8,0,0,12,36,68],
   [0,0,0,0,50,-30,0,-5,-5,-8,16,46,14,0,0,0,0,6,48,68],
   [0,0,0,0,0,50,0,-7,0,-13,18,55,18,0,0,0,0,4,53,68],
   [0,0,0,0,0,0,50,-7,0,0,18,55,19,0,0,0,0,0,53,68],
   [0,0,0,0,0,0,0,50,-6,0,13,37,9,0,6,0,0,8,43,68],
   [0,0,0,0,0,0,0,0,50,0,17,49,16,0,4,0,0,0,50,68],
   [0,0,0,0,0,0,0,0,0,50,13,35,8,0,6,0,0,9,42,68],
   [0,0,0,0,0,0,0,0,0,0,50,158,10,0,0,0,0,8,44,68],
   [0,0,0,0,0,0,0,0,0,0,0,50,15,0,4,0,0,5,49,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,50,50,0,0,0,-128,50,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,50,6,0,0,31,41,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,50,50,47,41,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,0,216,47,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,54,47,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,44,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,68],
   [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50]]
def symbolic():
    # vector columns, scaled by M, encode constant, r-500, H-1, l, e1..e20, f1..f20
    M=5000000
    class Form(tuple):
        def __add__(self,v):return Form(a+b for a,b in zip(self,form(v)))
        __radd__=__add__
        def __mul__(self,k):return Form(k*a for a in self)
        __rmul__=__mul__
        def __neg__(self):return self*(-1)
        def __sub__(self,v):return self+-v
        def __rsub__(self,v):return v+-self
    def var(i,k=M):return Form(k if i==j else 0 for j in range(44))
    def form(v):return var(0,v*M) if isinstance(v,int) else v
    r=500+var(1)
    H=1+var(2)
    d=33*r-11
    c=[0]*21
    for j,i in enumerate(order):
        c[i+1]=var(0,25000*base[j])+var(1,50*slope[i])+sum(var(4+h,a) for h,a in enumerate(U[j]))+var(24+j,1)
    c[5]+=var(3)
    n=[b-a for a,b in zip(c,c[1:])]
    D=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    G=sum(a*(3*t-p-q-w) for a,(p,q,w) in zip(n,directions))
    forms=[d+1-3*H-2*D,(2*r-H)*P-(d+1-D-2*H),132+4*D+32*G-66*r+6*H]
    X=D+H
    B=H
    for a,(p,q,w) in zip(n,directions):
        forms.append(a-1)
        for j in (0,a-1):
            x=X-(q-w)*j
            L=B+(q-p)*j
            y=d+p-x-L;z=L+q-p
            forms.extend([x-1,2*d-x,r*p-x,z-1,2*d-z,r*w-z,y-1,2*d-y,2*r*p*q-q*(x+p-1)-p*y,2*r*w*q-q*(z+w-1)-w*y])
        X-=a*(q-w);B+=a*(q-p)
    assert X==B
    def lower(v):
        return v[0]+min(0,5*v[2])-abs(v[3])-50000*sum(map(abs,v[4:24]))-25*sum(map(abs,v[24:]))
    assert all(v[1]>=0 and lower(v)>=0 for v in forms)
    print("affine bounds",len(forms),"slope and margin minima scaled by",M,min(v[1] for v in forms),min(map(lower,forms)))
symbolic()
def make(r,full=True):
    c=[0]*21
    e=[0]*20
    for j in reversed(range(20)):
        i=order[j]
        V=50*(slope[i]*(r-500)+500*base[j])+sum(U[j][a]*e[a] for a in range(j+1,20))
        c[i+1]=(V+2500000)//5000000
        e[j]=(5000000*c[i+1]-V+25)//50
        f=5000000*c[i+1]-V-50*e[j]
        assert abs(e[j])<=50000 and abs(f)<=25
    D0=sum((b-a)*(2*q-p-w) for a,b,(p,q,w) in zip(c,c[1:],directions))
    v=33*r-10-2*D0
    z=1+(11*(v-3))%16
    l,H=(0,z) if z<=6 else ((1,z-6) if z<=12 else (-1,z-10))
    assert 1<=H<=6
    c[5]+=l
    n=[v-u for u,v in zip(c,c[1:])]
    assert min(n)>=1
    d=t*(3*r-1)
    D=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    G=sum(a*(3*t-p-q-w) for a,(p,q,w) in zip(n,directions))
    assert D==D0+l
    k=(d+1-3*H-2*D)//m
    assert 2*D+3*H+m*k==d+1 and k>=0
    assert d+1-H-(D+H)<=(2*r-H)*P and d-H+P<=2*r*P
    net=1-t+k*(2*P+1-3*t)-2*G
    assert net<0 and net%3==0
    X=D+H
    B=H
    left=[]
    for a,(p,q,w) in zip(n,directions):
        for j in (0,a-1):
            x=X-(q-w)*j
            L=B+(q-p)*j
            y=d+p-x-L;z=L+q-p
            assert 1<=x<=min(2*d,r*p) and 1<=z<=min(2*d,r*w)
            assert 1<=y<=2*d
            assert q*(x+p-1)+p*y<=2*r*p*q and q*(z+w-1)+w*y<=2*r*w*q
        if full:
            for j in range(a):
                x=X-(q-w)*j;L=B+(q-p)*j
                left.extend((x,d+p-x-L,L+q-p))
        X-=a*(q-w);B+=a*(q-p)
    assert X==B
    length=6*c[-1]+3*k+1
    print("rank",r,"H",H,"D",D,"G",G,"k",k,"length",length,"balance",net//3,"full" if full else "endpoints")
    if not full:return
    b=D+H
    A=left+left[::-1]+[H]
    for _ in range(k):
        A.extend((d+1-H-b,b+m,H));b+=m
    assert b+D+H==d+1-H
    assert len(A)==length and sum(A)-r*t*length==net//3
    assert 1<=min(A)<=max(A)<=2*d
    u=[A[i-1]+A[i]+A[(i+1)%length]-d for i in range(length)]
    assert min(u)>0 and sum(u)-t*length==net
    for i,x in enumerate(A):
        j=(x-1)//u[i]+1
        assert j<=2*r and x+sum(max(0,A[l]-(2*r-j)*u[l]) for l in (i-1,(i+1)%length))<=j*u[i]
for r in (500,501,573,999,1000,1057,10007,20177):make(r)
for r in (10**7+7,10**15+13):make(r,False)
print("direct controls passed")
