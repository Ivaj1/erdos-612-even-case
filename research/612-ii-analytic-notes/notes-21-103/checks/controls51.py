"""Closed construction, no searches or classification certificates."""
t=11
P=(3*t+1)//2
m=P-1
slope=[668,28363,32482,38024,44215,51104,56493,57917,62820,65584,66161,67049,67379,70941,72922,75462,78050,79441,82240,82846]
directions=[[16,18,1],[16,17,1],[14,18,1],[15,17,1],[17,16,1],[18,16,1],[15,17,1],[13,18,1],[12,18,2],[11,18,2],[10,19,2],[9,19,2],[8,20,2],[10,18,3],[8,19,3],[9,18,4],[7,19,4],[6,20,4],[6,19,5],[5,20,5]]
def make(r,full=True):
    c=[0]+[(r*k+50000)//100000 for k in slope]
    n=[v-u for u,v in zip(c,c[1:])]
    assert min(n)>=1
    d=t*(3*r-1)
    D=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    G=sum(a*(3*t-p-q-w) for a,(p,q,w) in zip(n,directions))
    H=1+(pow(3,-1,m)*(d+1-2*D-3*1))%m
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
for r in (1000,1001,1057,1149,10007,20177):make(r)
for r in (10**7+7,10**15+13):make(r,False)
print("direct controls passed")
