"""Direct integer controls. No graph search, floats or certificate files."""
from collections import Counter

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

def current(r,t,a):
    d=t*(3*r-1);n=len(a)
    u=[a[i-1]+x+a[(i+1)%n]-d for i,x in enumerate(a)]
    return [c(x,v) for x,v in zip(a,u)]

def blocks(r,t,a):
    k=current(r,t,a)
    n=len(a)
    cuts=[i for i in range(n) if max(k[i-1],k[i])<=r]
    assert cuts
    for i,j in zip(cuts,cuts[1:]+[cuts[0]+n]):
        v=(k+k)[i:j]
        assert len(v)%2==1 and all((x>r)==bool(h%2) for h,x in enumerate(v))
        yield a[i-1],(a+a)[i:j],a[j%n]

def close(r,t,L,s,R):
    d=t*(3*r-1);T=c(d,4*r-4)
    x=s[0];z=s[-1]
    B=max(2*T,L+R-min(x,z,d-1))
    out=[L]+s+[R,d+B-L-R]
    assert min(out)>=1 and max(out)<=2*d and accept(out,t,r)
    E=sum(s)-r*t*len(s)
    assert sum(out)-r*t*len(out)==E+B-t
    for j in {0,1,(d-1)//2}:
        U=lambda l,w:max(T,l-j,l+j-w)
        h=U(L,x)+U(R,z)
        out[-1]=d+h-L-R
        assert min(out)>=1 and max(out)<=2*d and accept(out,t,r)
        assert sum(out)-r*t*len(out)==E+h-t
    return E

for r,w in witnesses.items():
    a=word(r,w)
    assert accept(a,10,r)
    pieces=list(blocks(r,10,a))
    E=sum(close(r,10,L,s,R) for L,s,R in pieces)
    assert E==sum(a)-10*r*len(a)==-int(r!=12)
    print('t=10, rank, length, balance, lengths with multiplicities',r,len(a),E,
          sorted(Counter(len(s) for L,s,R in pieces).items()))
    if r==12:
        for i in [0,len(a)//2,1]:
            x=a[i:]+a[:i]
            assert sum(close(r,10,L,s,R) for L,s,R in blocks(r,10,x))==0

st=[(14,5),(15,5),(15,7),(16,7),(16,8),(16,9)]
def calc(r):
 D=14;cost=0
 out=[]
 for q,p in st:
    h=2*q-p-1;d=p*((2*q-27)*r+11-p-q)//(q-p)
    n=(d-D)//h
    D+=n*h;cost+=n*(q-9)
    out.append((q,p,n,D,cost))
 # 2(D6+3g)=r-11 (mod 13)
 g=(8*r-D)//3
 g-=(g-11*(r-11-2*D))%13
 a=(-g)%7;b=(g-6*a)//7
 assert min(a,b)>=0
 D+=3*g;cost+=g
 k=(27*r-11-2*D)//13
 assert 13*k+2*(D+1)==27*r-9
 return out,(a,b,D,k,cost),9*r-1-5*k-2*cost-6


for r in [288,500,2000]:
    out,(n,m,D,k,cost),margin=calc(r)
    count=0;rows=0;top=14
    for q,p,num in [row[:3] for row in out]+[(15,11,n),(16,10,m)]:
        h=2*q-p-1;top+=h*num;d0=top
        while num:
            g=min(num,r//144)
            assert g>=1
            L=1;d=27*r-9
            for i in range(g):
                x=L+d0;y=d+p-x-L;z=L+q-p;R=x+1-q
                assert R-z==d0-h and L+x<=8*r+2 and z+R<=8*r+2
                assert c(x,p)<=r and z<=r and 144*(z-1)<=10*r
                a=[2*d,L,x,y,z,R,2*d]
                assert accept(a,9,r)
                assert close(r,9,L,[x,y,z],R)==q-9
                L=z;d0-=h;count+=1
            rows+=1;num-=g
    assert top==D and 3000*margin>rows*r
    print('t=9, rank, short steps, groups, required total variation, bound passed',
          r,count,rows,margin,3000*margin>rows*r)
