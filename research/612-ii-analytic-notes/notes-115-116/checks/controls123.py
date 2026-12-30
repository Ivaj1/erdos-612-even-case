"""CXVI, exact controls on the explicit words of CI. No input file required."""
# Independent exact control of the cyclic optimum using a two-state
# dynamic program, rather than the local assignment used by the theorem.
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



def word(r,seq,H=5,t=10):
    d=t*(3*r-1);v=3*t//2-1;j=d+1-3*H
    out=[]
    for i,(_,a,b,m) in enumerate(seq):
        L=H;X=a+H
        for p,q,w in m:
            z=L+q-p;Y=d+q-X-z
            out.extend((X,Y,z))
            X,L=X+w-q,z
        assert X==H and L==H+b
        out.append(H)
        k,e=divmod(j-b-seq[(i+1)%len(seq)][1],v);assert not e and k>=0
        for _ in range(k):
            out.extend([d+1-H-L,L+v,H]);L+=v
    return out

witnesses={
    10:[[36,58,58,[[9,18,2],[8,17,4],[6,17,6],[4,17,8],[2,18,9]]],[6,64,64,[[11,17,2],[9,17,4],[7,17,5],[5,17,7],[4,17,9],[2,17,11]]]],
    11:[[18,57,57,[[10,17,2],[8,17,4],[5,18,5],[4,17,8],[2,17,10]]],[24,81,81,[[11,17,2],[9,18,3],[7,18,4],[6,17,6],[4,18,7],[3,18,9],[2,17,11]]]],
    12:[[12,97,97,[[13,16,1],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[1,16,13]]],[-12,57,57,[[12,16,2],[8,17,3],[4,20,4],[3,17,8],[2,16,12]]]],
    13:[[15,98,101,[[13,16,1],[10,18,2],[9,17,3],[7,18,4],[5,18,6],[4,18,7],[3,18,9],[2,16,12],[1,16,13]]],[24,97,97,[[13,16,1],[11,17,2],[9,17,3],[7,18,4],[6,17,6],[4,18,7],[3,17,9],[2,17,11],[1,16,13]]],[3,101,100,[[13,16,1],[12,16,2],[9,18,3],[7,18,4],[5,19,5],[4,18,7],[3,19,8],[2,16,12],[1,16,13]]]],
    14:[[24,98,98,[[13,16,1],[10,17,2],[9,17,3],[8,17,4],[5,19,5],[4,17,8],[3,17,9],[2,17,10],[1,16,13]]],[18,88,88,[[13,16,2],[10,17,2],[8,17,3],[6,18,4],[4,18,6],[3,17,8],[2,17,10],[2,16,13]]]],
    15:[[18,98,108,[[11,17,2],[11,16,2],[7,19,3],[6,18,4],[4,19,5],[3,18,7],[3,17,10],[2,16,12],[1,16,13]]],[24,122,118,[[13,16,1],[13,16,2],[10,17,2],[8,18,3],[7,18,4],[6,17,6],[5,17,7],[3,19,7],[2,18,9],[2,16,12],[1,16,13]]]],
    16:[[42,116,116,[[11,17,1],[9,18,2],[9,17,3],[8,17,4],[6,18,5],[5,18,6],[4,17,8],[3,17,9],[2,18,9],[1,17,11]]]],
}



def sides(a,r,t):
    d=t*(3*r-1);n=len(a)
    u=[a[j-1]+a[j]+a[(j+1)%n]-d for j in range(n)]
    k=[c(x,y) for x,y in zip(a,u)]
    def cost(K,x,p):
        return max(0,x-(2*r-K)*p)
    def fits(i,j):
        p=a[i]+2*a[j]-d
        if p<=0:return False
        K=c(a[i],p)
        return K<=2*r and a[i]+2*cost(K,a[j],u[j])<=K*p and cost(k[j],a[i],p)<=cost(k[j],a[i],u[i])
    return [(fits(i,i-1),fits(i,(i+1)%n)) for i in range(n)],u,k
def alternating(a,r,t):
    n=len(a);s,u,k=sides(a,r,t)
    a0=[]
    for i in range(n):
        j=(i+3)%n
        flag=('G' if s[i][1] else 'B')+('G' if s[j][0] else 'B')
        a0.append((flag,u[(i+1)%n]+u[(i+2)%n]-2*t))
    assert all(c>=0 for f,c in a0 if f=='GG')
    assert sum(c for f,c in a0)==6*(sum(a)-r*t*n)
    from collections import Counter
    return Counter(f for f,c in a0),[(i,c) for i,(f,c) in enumerate(a0) if f=='BB' and c<0],a0

def account(r):
    a=word(r,witnesses[r])
    t=10;d=30*r-10;n=len(a)
    assert accept(a,t,r) and 1<=min(a)<=max(a)<=2*d
    s,u,k=sides(a,r,t)
    assert all(l or h for l,h in s)
    counts,bills,steps=alternating(a,r,t)
    def mass(i,dir):
        return a[i]+2*a[(i+dir)%n]-d-t
    def side(x,p,y,w):
        assert 2*r*p>x
        m=p+x-y
        q=max(1,1+m//2,c((d+p-x-y)*p,2*r*p-x))
        return q,min(2*t-p-w,max(0,2*q-m-t-1))
    paid={}
    for i,neg in bills:
        j=(i+3)%n
        x,y=a[(i+1)%n],a[(i+2)%n]
        p,w=u[(i+1)%n],u[(i+2)%n]
        q1,h=side(x,p,y,w);q2,g=side(y,w,x,p)
        assert 2*t<q1+q2<=u[i]+u[j]
        assert q1<=u[i] and q2<=u[j]
        assert mass(i,-1)+mass(j,1)+neg==2*(u[i]+u[j]-2*t)>=2
        assert h+g>=-neg
        for v,L,q in [(i,-1,h-g-neg),(j,1,g-h-neg)]:
            assert 0<=q<=-2*neg
            if q:assert q+2<=2*mass(v,L)
            paid[v,L]=q
    result=[]
    for i,(f,b) in enumerate(steps):
        if f!='GG':continue
        total=b;charge=0;estimated=0;drift=0
        assert b==mass(i,1)+mass((i+3)%n,-1)
        for h,di in [(i,-1),((i+3)%n,1)]:
            j=h;m=0
            while not s[j][int(di>0)]:
                l=(j+3*di)%n
                typ,cost=steps[l if di<0 else j]
                if typ=='BB':break
                assert typ==('GB' if di<0 else 'BG')
                assert cost+mass(j,-di)==mass(l,-di)+2*(u[j]-t)
                drift+=u[j]-t;total+=cost;j=l;m+=1;assert m<=n
            estimated+=mass(j,-di)
            charge+=paid.get((j,-di),0)
        assert total==estimated+2*drift
        result.append((total,drift,charge))
    print('r',r,'demands',len(bills),'(pool, drift, twice proposed cost)',result)
    if r in [11,12,16]:
        assert result==[{11:(-3,-9,0),12:(0,-9,0),16:(2,-5,10)}[r]]*2
for r in witnesses:account(r)
for r,t,x,p in [(16,9,128,8),(12,10,108,9)]:
    a=t*(3*r-1)+p-2*x
    q=max(1,p//2+1,c(a*p,2*r*p-x))
    assert 2*q>2*t
    print('symmetric allocation',r,t,'lower q',q,'new cost',t-p,'former cost 7, pool 6')
print('Checks complete.')
