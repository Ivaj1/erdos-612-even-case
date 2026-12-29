"""Direct checks of representative periods from Note LXX, including the equality example."""
def three(t):
    d=8*t
    P=d//5
    H=max(1,d-5*P)
    G=P-H
    A=(2*(d+3*H)+6)//13
    B=d+3*H-3*P-A
    p=max((A+1)//2, (d+3*H-5*A+2)//3)
    u=(B+1)//2
    v=max((d-H+u-B+3)//4, (2*B+u-H+2)//3)
    z=H+v-u
    X,Y,Z=A+2*G,A+G,B+G
    def a(x):return d+G-x
    return [H,X,a(X),H,Y,a(Y),H,A,d-H+p-A,A,H,a(Y),Y,H,a(X),X,
            H,Z,a(Z),H,B,d-H+u-B,z,z,d-H+u-B,B,H,a(Z),Z]

def link(d,P,H,k,X,Z):
    J=d+1-H
    out=[H]
    for _ in range(k):
        out.extend([J-X,X+P-1,H])
        X+=P-1
    assert X+Z==J
    return out

def double(r,t):
    d=t*(3*r-1)
    j=3+(r>=7)+(r>=12)
    l=j+int(r in (5,6,9,10,11,13,14,15))
    k=2*r-3
    P=(d+2*r-3)//(2*r-1)
    p=(d+2*r-j-1+j*(2*r-j)+2*r-2)//(j*(2*r-j)+2*r-1)
    X=j*p
    Z=d-(P-1)*k-X
    w=max((Z+l-1)//l,(d+2*r-l-1-(2*r-l+1)*Z+2*r-l-2)//(2*r-l-1))
    a=([X,d+p-1-X,X]+link(d,P,1,k,X,Z)+
       [Z,d+w-1-Z,Z]+link(d,P,1,k,Z,X))
    assert len(a)==8+6*k
    assert sum(a)-r*t*len(a)==p+w+2*t-2*P+(2*r-1)*P-d+2*r-3
    return a

def long(r,t):
    d=t*(3*r-1)
    n=2 if r<=30 else max(3,r//11)
    K=10 if r==16 else 11 if r<=19 else 6*n
    P=(d+2*r-2)//(2*r-1)
    e=(2*r-1)*P-d
    H=1+(3*(2*r-4*n-e-3))%4
    C=(2*r-4*n-e-3*H)//2
    D=n*P+C//2
    F=(2*r+e-H)//(4*n)
    b=P-t-F
    p=(4*b+1)//3
    w=2*b-p
    j=C//(2*n) if r<=21 or r in (31,32) else (-3 if n==2 else -2)
    k=2*r-1-4*n
    X=2*D+H
    assert X<=K*p and H+D-n*(p-b)<=K*w
    L,x=H,X
    path=[]
    for v in [P+j]*(n-1)+[D-(n-1)*(P+j)]:
        q=b+v
        y=d+p-x-L
        z=L+q-p
        assert x<=K*p and z<=K*w and y<=(2*r-K)*q
        path.extend((x,y,z))
        x,L=x+w-q,z
    assert x==L==H+D-n*(p-b)
    a=path+path[::-1]+link(d,P,H,k,X,X)
    assert len(a)==6*n+3*k+1
    assert 2*(sum(a)-r*t*len(a))==2*r+e-H-4*n*(F+1)
    return a

def check(r,t):
    d=t*(3*r-1)
    a=three(t) if r==3 else double(r,t) if r<=15 else long(r,t)
    N=len(a)
    u=[a[i-1]+a[i]+a[(i+1)%N]-d for i in range(N)]
    assert min(u)>0 and min(a)>=1 and max(a)<=2*d
    m=[(x+q-1)//q for x,q in zip(a,u)]
    assert max(m)<=2*r
    for i in range(N):
        tax=sum(max(0,a[j]-(2*r-m[i])*u[j]) for j in (i-1,(i+1)%N))
        assert a[i]+tax<=m[i]*u[i]
    loss=r*t*N-sum(a)
    assert sum(u)-N*t==-3*loss
    assert (loss==0 if (r,t)==(4,102) else loss>0)
    print(f"r={r}, t={t}, N={N}, rtN-sum={loss}")

if __name__=="__main__":
    assert __debug__
    for r,t in ((3,103),(4,102),(4,103),(5,103),(13,104),(15,103),(16,103),(17,104),
                (21,103),(22,104),(30,115),(31,103),(32,103),(33,103),(43,112),
                (44,103),(555,103),(1202,9001)):
        check(r,t)
