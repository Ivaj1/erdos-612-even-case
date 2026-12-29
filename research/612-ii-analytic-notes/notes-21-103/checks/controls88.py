"""Direct cyclic checks of examples for note LXXXI, independent of Lean."""
def ceil(a,b):
    return -(-a//b)

def word(r,t):
    d=t*(3*r-1)
    def link(X,Z,k,H,P,U=1):
        a=[H]
        for _ in range(k):
            a.extend([d+U-H-X,X+P-U,H])
            X+=P-U
        assert X+Z==d+U-H
        return a
    if r==3:
        P=(8*t+2)//5
        H=2 if 8*t-5*P==2 else 1
        u=(24*t+H)//23
        B=2*u
        A=d+3*H-3*P-B
        p=max(ceil(A,2),ceil(d+3*H-4*A,5))
        v=max(ceil(d-H-u,4),ceil(5*u-H,3))
        z=H+v-u
        wing=[B,d+u-H-B,z]
        arc=link(A,B,3,H,P,H)
        return [A,d+p-A-H,A]+arc+wing+wing[::-1]+arc[::-1], 3*(H+6*P+p+A+2*v-15*t)
    if r<=10:
        h,H,K,J,a={4:(3,1,2,2,0),5:(4,2,4,4,2 if t==60 else 0),
            6:(4,2,5,4,0),7:(4,2 if t==58 else 1,4,5,0),8:(4,1,5,5,0),
            9:(4,1,6,5,-1),10:(4,2,5,6,-1)}[r]
        P=ceil(d-H,2*r-1)
        k=2*r-h
        X=K*ceil(d+(2*r-K-1)*H,K*(2*r-K)+2*r-1)+a
        Z=d+1-H-k*(P-1)-X
        p=max(ceil(X,K),ceil(d+(2*r-K-1)*H-(2*r-K+1)*X,2*r-K-1))
        u=ceil(Z,J)
        v=max(ceil(d+u-Z-H,2*r-J),ceil(J*Z+(J-1)*(u-H),2*J-1))
        z=H+v-u
        w=v+z-Z
        wing=[Z,d+u-Z-H,z]
        arc=link(X,Z,k,H,P)
        S=2*(1-t+k*(2*P+1-3*t))+3*p+X-H-3*t+2*(u+v+w-3*t)
        return [X,d+p-X-H,X]+arc+wing+wing[::-1]+arc[::-1], S
    n=2 if r<=15 else (r+6)//10 if r<60 else r//10
    k=2*r-1-4*n
    P=ceil(d,2*r-1)
    e=(2*r-1)*P-d
    H=1+(3*(2*r-4*n-e-3))%4
    C=(2*r-4*n-e-3*H)//2
    assert C%2==0
    F=(2*r+e-H)//(4*n)
    b=P-t-F
    j=C//(2*n)
    D=n*P+C//2
    X=2*D+H
    if r<=15:
        K,J,a={11:(8,8,-2),12:(9,8,1),13:(9,8,0),14:(9,9,0),15:(9,9,0)}[r]
        route=[(K,P+j+a),(J,D-P-j-a)]
    else:
        K=11 if 19<=r<=23 else 14 if 24<=r<=25 else 5*n
        route=[(K,P+j+int(i<D-n*(P+j))) for i in range(n)]
    x,L=X,H
    wing=[]
    for K,v in route:
        p=ceil(x,K)
        if r>=16:p=max(b,p)
        q=b+v
        w=2*b-p
        y=d+p-x-L
        z=L+q-p
        assert x<=K*p and z<=K*w and y<=(2*r-K)*q
        wing.extend([x,y,z])
        x,L=x+w-q,z
    assert x==L
    S=3*(2*r+e-H-4*n*(F+1))//2
    return wing+wing[::-1]+link(X,X,k,H,P), S

def verify(r,t):
    d=t*(3*r-1)
    a,S=word(r,t)
    N=len(a)
    u=[a[i-1]+a[i]+a[(i+1)%N]-d for i in range(N)]
    assert min(a)>=1 and max(a)<=2*d and min(u)>=1
    m=[ceil(x,p) for x,p in zip(a,u)]
    assert max(m)<=2*r
    for i in range(N):
        tax=sum(max(0,a[j]-(2*r-m[i])*u[j]) for j in (i-1,(i+1)%N))
        assert a[i]+tax<=m[i]*u[i]
    assert sum(u)-N*t==S==3*(sum(a)-r*t*N)<0
    return N,S//3,sum(int(m[i]+m[i-1]>2*r) for i in range(N))

if __name__=="__main__":
    print('r t period width_balance overloaded_pairs')
    for r,t in [(3,57),(3,59),(4,58),(5,60),(7,58),(9,59),(11,58),(12,58),
                (15,58),(16,58),(19,59),(24,63),(59,58),(60,58),(701,58),(5000,10**18)]:
        print(r,t,*verify(r,t))
