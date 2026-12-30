"""Integer controls for CXIV, separate from the Lean proof."""

def word(r,m):
    assert m>=1 and r>=407*m+23
    Y=23*r-37*m-23
    a=[Y-1,2*r+1]
    for j in range(m):
        X=2*r+37*(m-j)+16
        Z=2*r+37*j+16
        a.extend((X,Y,Z,X-15,Y-1,Z+22))
    a.extend((2*r+16,23*r+24,2*r-31,2*r+37*m+48))
    return a

def check(r,m,k):
    a=word(r,m)
    n=len(a)
    d=27*r-9
    assert n==6*m+6 and 1<=min(a)<=max(a)<=2*d and 0<=5*k<=m
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    assert u==[34,2]+[3,18,3,2,24,2]*m+[37*m+50,18,37*m+50,2]
    c=[(x+p-1)//p for x,p in zip(a,u)]
    assert all((v<r if i%2==0 else v>r) for i,v in enumerate(c))
    assert all(c[i-1]+c[i]<=2*r for i in range(n))
    assert sum(a)-9*r*n==24*m+34
    assert sum(a[2:2+6*m])-54*r*m==24*m
    assert sum(a[3:3+6*m])-54*r*m==-13*m
    v=[x-r*p for x,p in zip(a,u)]
    assert sum(v)==-(3*r-1)*(24*m+34)
    for i in range(n):
        P,s,p,q,w,f,Q=[u[j%n] for j in range(i-3,i+4)]
        C=p+w+s+f
        T=2*q+P+Q
        assert -v[i-3]-2*sum(v[j%n] for j in range(i-2,i+3))-v[(i+3)%n]==r*(T+2*C-108)+36-C
        assert a[(i+2)%n]-a[(i+4)%n]-a[i-4]+a[i-2]==C-T
        assert a[(i+3)%n]-a[i-3]==p+f-w-s
    B=[max(0,x) for x in v]
    D=[max(0,-x) for x in v]
    assert sum(B[2:2+6*m])==m*(5*r+16)
    assert sum(D[2:2+6*m])==m*(3*r-8)
    demand=sum(B[2+6*k:2+6*(m-k)])
    capacity=sum(D[2:2+6*m])
    assert demand-capacity==(m-5*k)*(2*r+24)+88*k>0
    return n,demand-capacity,(demand-capacity+6*k)//(6*k+1)

for m in [1,2,5,10,25,37,100,252]:
    for r in [407*m+23,407*m+24,10**15+13]:
        for k in sorted({0,m//10,m//5}):
            n,loss,bound=check(r,m,k)
            if r==407*m+23:
                print('r',r,'m',m,'n',n,'radius',6*k,'uncovered',loss,'min oscillation bound',bound)
print('All exact controls passed.')
