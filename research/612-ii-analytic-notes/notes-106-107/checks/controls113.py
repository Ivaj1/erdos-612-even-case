"""Independent exact checks. No optimizer, floating-point arithmetic or rank files."""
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


L=100000
B=[[-1,1,-1,0,0,-1,0,0,-1,0,0,1],[1,-1,1,-2,0,1,0,0,1,0,-1,2],[0,0,0,1,0,0,0,0,0,0,1,-2],[1,0,2,2,0,0,0,1,-1,0,1,0],[-1,0,-1,-1,0,0,0,-1,1,-1,-1,0],[0,0,0,0,0,0,0,-1,1,1,0,0],[0,0,0,0,0,0,1,0,-1,0,0,0],[0,0,0,0,-1,0,-2,1,0,0,0,0],[0,0,-2,0,0,0,1,0,0,0,0,0],[0,0,2,0,0,-1,0,0,0,0,0,0],[0,-1,0,0,1,1,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0]]
U=[[100000,0,0,0,0,0,0,0,0,0,0,0],[16941,100000,0,0,0,0,0,0,0,0,0,0],[-3484,22091,100000,0,0,0,0,0,0,0,0,0],[-25088,-25150,19364,100000,0,0,0,0,0,0,0,0],[23048,-29469,-93415,-2903,100000,0,0,0,0,0,0,0],[-41216,35493,65740,7002,-95120,100000,0,0,0,0,0,0],[-6968,36069,87083,6537,-33603,-55275,100000,0,0,0,0,0],[-26720,42872,81822,10009,-13733,-62180,49485,100000,0,0,0,0],[-42353,27480,41565,13459,-25858,-57966,54998,111140,100000,0,0,0],[-29521,4431,-17827,5383,22009,-7647,-10006,-20219,10000,100000,0,0],[-58489,-25457,151470,-94929,-81475,28308,37039,74849,95312,0,100000,0],[-41788,-25391,85501,35184,-40748,14158,18524,37434,42349,0,30992,100000]]
T=[[11,17,1],[12,16,1],[10,17,1],[11,16,2],[9,17,2],[8,17,3],[7,17,3],[6,18,3],[5,19,3],[6,17,4],[5,18,4],[5,17,5]]
P=[13649943,116994,-1677792,4288980,3949945,-3545446,-3197161,-2245520,-3378889,1597994,-19481707,-7693992]
Q=[99926,1545,-11508,30134,27652,-24562,-21472,-13747,-23019,11721,-144906,-58158]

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
def dot(a,b):
    return sum(u*v for u,v in zip(a,b))
def counts(r):
    z=[];e=[]
    for j in range(12):
        v=F(P[j]+(r-130)*Q[j]+dot(U[j],e),L)
        y=(v+F(1,2))//1
        z.append(y);e.append(y-v)
    s=[dot(a,z)+(r+2)*(j==0)for j,a in enumerate(B)]
    assert min(s)>0
    return s,z[0]
def path(r,s):
    D=sum(n*(2*q-p-w) for n,(p,q,w) in zip(s,T))
    G=sum(n*(30-q-p-w) for n,(p,q,w) in zip(s,T))
    return D,G
def forms(r,s):
    D,G=path(r,s)
    t={'count':[],'left':[],'right':[],'height':[],'cap':[],'seal':[]}
    x,b=D+5,5
    for n,(p,q,w) in zip(s,T):
        assert 1<=p and 1<=w and p+w<=q
        y=30*r-10+p-x-b
        t['count'].append(n-1)
        t['height'].append(y-1)
        t['cap'].append(p*r-x)
        t['left'].append(2*r*p*q-q*x-p*y-(q-p)*(p-1))
        x-=n*(q-w);b+=n*(q-p)
        y=30*r-10+w-x-b
        t['right'].append(2*r*w*q-q*b-w*y-(q-w)*(w-1))
        t['cap'].append(w*r-b)
    assert x==b
    t['seal']=[D-56,15*r-12-D,D+14*G-15*r+74]
    return t
def affine(r,e):
    z=[F(p+(r-130)*q+dot(m,e),L)for p,q,m in zip(P,Q,U)]
    return forms(r,[dot(m,z)+(r+2)*(j==0)for j,m in enumerate(B)])
def proof():
    assert all(v==L if i==j else not v if j>i else True for i,m in enumerate(U)for j,v in enumerate(m))
    A=affine(130,[0]*12);C=affine(131,[0]*12)
    es=[[int(i==j)for i in range(12)]for j in range(12)]
    E=[affine(130,e)for e in es]
    for key in A:
        slopes=[];margin=[]
        for i,a in enumerate(A[key]):
            slopes.append(L*(C[key][i]-a))
            margin.append(2*L*(1+a)-sum(L*abs(j[key][i]-a)for j in E))
        assert min(slopes)>=0 and min(margin)>0
        print('bound',key,'slope',min(slopes),'twice margin',min(margin))
    J=[2*q-p-w+14*(30-p-q-w) for p,q,w in T]
    assert J[0]==36 and [dot(J,z)for z in zip(*B)]==[-21]+[0]*11
def ten(r):
    s,v=counts(r);D,G=path(r,s)
    assert D+14*G==36*(r+2)-21*v
    k=3*v-3*r-12+2*G
    assert k>=0 and 14*k==30*r-24-2*D and 9+2*G-k>0
    assert min(min(row)for row in forms(r,s).values())>=0
    if r>10000:
        print('large',r,D,G,k,(9+2*G-k)//3)
        return
    h=[step for step,n in zip(T,s) for _ in range(n)]
    a=word(r,[(0,D,D,h+[(w,q,p)for p,q,w in reversed(h)])])
    gap=10*r*len(a)-sum(a)
    assert 3*gap==9+2*G-k and len(a)==6*sum(s)+3*k+1
    print(r,s,D,G,k,'period',len(a),'deficit',gap,'tight',check(a,r,10))
def crossed():
    aa=[[128,29,17,25,29,128],[128,25,30,17,25,30,21,128],
        [128,29,17,25,30,21,128],[128,25,30,17,25,29,128]]
    assert [max(data(a,3,8)[2])for a in aa]==[-207,0,2,3]
    assert [accept(a,8,3)for a in aa]==[True,True,False,False]
    print('crossed', [max(data(a,3,8)[2])for a in aa])
def main():
    proof()
    for r in (130,131,239,240,1000,10**10):ten(r)
    for r,seq in witnesses.items():
        a=word(r,seq)
        gap=10*r*len(a)-sum(a)
        assert gap==int(r!=12)
        print('CI',r,'period',len(a),'deficit',gap,'tight',check(a,r,10))
    crossed()
    print('OK')
if __name__=='__main__':main()
