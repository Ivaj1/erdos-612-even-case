"""Independent checks of thresholds, words, and interrupted payments. No optimizer, floating-point arithmetic or rank files."""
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


from fractions import Fraction as F
def data(a,r,t):
    d=t*(3*r-1);n=len(a)
    u=[a[i-1]+x+a[(i+1)%n]-d for i,x in enumerate(a)]
    if min(a)<1 or max(a)>2*d or min(u)<1:return
    k=[(x+p-1)//p for x,p in zip(a,u)]
    if max(k)>2*r:return
    e=[]
    for i,x in enumerate(a):
        C=2*r-k[i]
        y,z=[a[j]-C*u[j] for j in (i-1,(i+1)%n)]
        if max(y,z,0)>k[i]*u[i]-x:return
        e.append(y+z+x-k[i]*u[i])
    return u,k,e


def base(x,k):
    return x if k<=1 else (x-1)%(k-1)+1
def score(d,r,x,p,y,i):
    k=c(x,p); l=x-(k-1)*p
    assert 0<=i<=k*p-x and x+y+1<=d+p
    a,b=base(x,k),base(y,2*r+1-k)
    v=2*d+1 if i<b else -min(2*d,i-b) if l==a else l-a
    return (2*k-1)*(2*d+2)+v
def check(a,r,t):
    d=t*(3*r-1)
    u,k,e=data(a,r,t)
    assert max(e)<=0 and accept(a,t,r)
    assert d<4*r*r
    C=4*r*(2*d+2)
    tight=0
    for m,y in enumerate(a):
        x=a[m-1]
        j=max(0,x-(2*r-k[m])*u[m-1])
        i=max(0,y-(2*r-k[m-1])*u[m])
        assert score(d,r,x,u[m-1],y,i)+score(d,r,y,u[m],x,j)<=C
        tight+=k[m]+k[m-1]==2*r+1
    return tight
def walk(r):
 x=27*r-10;n=0
 out=[]
 for p,u in [(14,26*r-13),(13,24*r-12),(12,22*r-11),(11,20*r-10),(10,17*r-1),(11,16*r),(12,15*r+1),(13,14*r+2)]:
   j=(x-u+p-2)//(p-1)
   assert j>=0
   x-=j*(p-1);n+=j;out.append((p,j))
 n2,m=divmod(x-1,13);n+=n2
 out.extend([(14,n2-1),(14+m,1)])
 return (8*n-18*r+10,out)

def need(d,r,x,p,y,v):
    k=c(x,p);l=x-(k-1)*p;s=k*p-x
    a,b=base(x,k),base(y,2*r+1-k)
    V=v-(2*k-1)*(2*d+2)
    if V>=2*d+1:t=0
    elif l==a:t=b+max(0,-V) if V>=-2*d else s+1
    elif V>=l-a:t=b
    else:t=s+1
    return max(y if k==2*r else 0,t)
def inverse_test(d,r,x,p,y):
    s=c(x,p)*p-x
    out=[score(d,r,x,p,y,i) for i in range(s+1)]
    assert all(a>=b for a,b in zip(out,out[1:]))
    for v in {t+j for t in out for j in (-1,0,1)}:
        got=need(d,r,x,p,y,v)
        want=next((i for i,g in enumerate(out) if g<=v and (c(x,p)!=2*r or i>=y)),s+1)
        assert min(s+1,got)==want
def projected(r,t,count):
    d=t*(3*r-1);x=d-1
    pts=[]
    fails=0
    for q,n in count:
        for _ in range(n):
            y=d+q-1-x
            assert 1<=x<=d-1 and q<=x and max(x,y)<=(2*r-1)*q
            assert y<=r*q or x+y<=2*r*q
            if x+y>2*r*q:fails+=1
            assert 1<=y<=d-1
            pts.extend([1,x,y])
            x-=q-1
    assert x==1
    pts.append(1)
    assert not accept(pts,t,r) and fails>0
    assert (len(pts)-1)//3==sum(n for q,n in count)
    gap=t*r*len(pts)-sum(pts)
    assert gap==(t-1)*sum(n for q,n in count)-(2*r-1)*t+1
    print('projection',r,t,'steps',len(pts)//3,'gap',gap,'missing edges',fails)
    return gap

def direct():
    for r,seq in witnesses.items():
        a=word(r,seq)
        gap=10*r*len(a)-sum(a)
        assert gap==int(r!=12)
        print('CI',r,'period',len(a),'deficit',gap,'tight',check(a,r,10))
        u,k,e=data(a,r,10)
        for i,x in enumerate(a):
            p=u[i]
            for y in (a[i-1],a[(i+1)%len(a)]):inverse_test(30*r-10,r,x,p,y)
            if k[i]>r:assert 0<c(x,r)-p<=15
    for r in [16,17,22,39,130,2000]:
        v,count=walk(r)
        assert projected(r,9,count)==v and v>=0 and (v==0)==(r==17)
    assert projected(12,10,[(16,1),(15,1),(14,2),(13,2),(12,2),(11,3),
                        (12,1),(13,1),(15,1),(16,12)])==5
    a=[846,220,211,2,211,220,846]
    assert accept(a,9,16)
    for j in (1,2,16,10**9):
        K=3*j+1;r=16*K
        b,x=211*K+8*j,2*K-j
        y=9*(3*r-1)+1-x-b
        z=b+9
        assert y==650*j+211 and z==641*j+220
        assert 2*r*10<y+z and x+j*(10-10)==2*K-j and y+j*(1-10)==211*K+8*j
    print('failed dilation checked')
    from fractions import Fraction as R
    def lo(r):
        w=[26*r-13,24*r-12,22*r-11,20*r-10,17*r-1,16*r,15*r+1,14*r+2]
        b=[13,12,11,10,9,10,11,12,13]
        return 8*(R(27*r-23,13)+sum((R(1,b[i+1])-R(1,b[i]))*(v-(b[i]-1 if i<4 else 0))
                   for i,v in enumerate(w)))-18*r+10
    print('lower bound',lo(0),lo(1)-lo(0),'at 22',lo(22))
    assert lo(22)>0 and lo(1)>lo(0)
    print('OK')
if __name__=='__main__':direct()
