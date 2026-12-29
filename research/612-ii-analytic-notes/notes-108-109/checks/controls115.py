# All checks below use Python integers. There is no input array other than
# the value of the formula just computed from r,t. No hypothesis about
# the optimizer, the number of Bellman rounds or their convergence is used.
import hashlib
import os, subprocess, tempfile
from collections import Counter

def ck(r,t,W):
    d=(3*r-1)*t
    m=r*t
    n=2*d
    U=(d-3)//(r-1)
    h=(3*t+1)//2
    assert len(W)==n+1
    for a in range(1,n+1):
        assert len(W[a])==n+1
        for x in range(1,n+1):
            b=max(1,d-a-x+(x+r-1)//r)
            w=W[a][x]
            assert -n<=w<=n and w<=x-m+W[x][b]
            if a>1:assert 0<=W[a-1][x]-w<=1
            if x>1:assert 0<=w-W[a][x-1]<=1
    # Largest single high gain without imposing any neighboring contacts.
    peak=0
    for y in range(r+1,d+U-1):
        q0=(y+2*r-1)//(2*r)
        for x in range(1,d+U-y):
            q=max(q0,x+y+1-d)
            if q*r<y:
                assert q<=U
                peak=max(peak,W[x][y]-W[y][d+q-x-y]-y+m)
    assert peak<=h
    # Seed the first stage by direct contact tests. Once Cp>=x the
    # available budget is maximal and larger p cannot increase the debt.
    records=set()
    highs=0
    for y in range(r+1,d+U-1):
        for q in range((y+2*r-1)//(2*r),min(U,(y-1)//r)+1):
            g=(y+q-1)//q
            C=2*r-g
            if not C and d+q-y>g*q-y:
                highs+=d+q-y-1
                continue
            for x in range(1,d+q-y):
                z=d+q-y-x
                highs+=1
                p=max((x+C)//(C+1),x+y+1-d)
                while True:
                    a=d+p-x-y
                    if a>n:break
                    j=W[a][x]-W[y][z]-x-y+2*m
                    if j<=0:break
                    e=(x+p-1)//p
                    R=g*q-y-max(0,x-C*p)
                    if R>=0 and (C or R>=z) and max(0,y-(2*r-e)*q)<=e*p-x:
                        assert 1<=e<=r and 1<=j<=h
                        records.add((y,z,q,R,j))
                    if C and x<=C*p:break
                    if not C and p>=x+y-(g-1)*q:break
                    p+=1
    print('high triples',highs,'high gain at most',peak)
    # Every new low is checked against the actual remaining budget.
    # No use here of req() or of the graph constructed by the generator.
    I=range(160,174)
    B={x:0 for x in I}
    def effort(J):
        if (r,t)==(12,10):
            for a,x,q,R,k in J:
                y=346-a
                if x==5 and y in I and a<=19*q:
                    B[y]=max(B[y],k)

    for depth in (1,2):
        effort(records)
        out=set()
        visits=0
        for a,x,s,R,k in sorted(records):
            i=(a+s-1)//s
            C=2*r-i
            assert 0<=C<r and 0<=R<=i*s-a and 1<=k<=h
            p=max(a+x+1-d,(x+C)//(C+1))
            start=W[a][x]+k-x+m
            while True:
                y=d+p-a-x
                if y>n:break
                delta=start-W[x][y]
                if delta<=-peak:break
                e=(x+p-1)//p
                L=e*p-x-max(0,a-(2*r-e)*s)
                if x-C*p<=R and L>=0:
                    assert 1<=e<=r and delta<=0, (depth,a,x,s,R,k,p,delta)
                    if y>d+U-2:break
                    q=max(x+y+1-d,(y+2*r-e)//(2*r-e+1))
                    end=min((y-1)//r,U)
                    while q<=end:
                        b=d+q-x-y
                        j=start-y+m-W[y][b]
                        if j<=0:break
                        visits+=1
                        g=(y+q-1)//q
                        E=2*r-g
                        if y-(2*r-e)*q<=L and E>=0:
                            rem=g*q-y-max(0,x-E*p)
                            if rem>=0 and (E or rem>=b):
                                assert r<g<=2*r and 1<=j<=h
                                out.add((y,b,q,rem,j))
                        q+=1
                p+=1
        print('depth',depth,len(records),'debts',sorted(Counter(w[-1] for w in records).items()),
              'pair trials',visits,'out',len(out))
        records=out
    if records:
        assert (r,t)==(30,9)
        third(r,t,W,records)
        diagnostic(W)
    else:assert (r,t) in [(12,10),(16,9)]
    if (r,t)==(12,10):
        C={x:j for j,rows in enumerate([[164,170],[173,167,165],[162,168],[171],[160,163,166,169,172],[161]]) for x in rows}
        F={x:W[346-x][5]+115+B[x] for x in I}
        fit=[k for k in range(6) if all(F[x]-F[164]==(5*(x-5)+3)//14-57+int(C[x]>k) for x in I)]
        assert fit==[5] and F[164]==55
        assert all(F[x]==55+(5*(x-5)+3)//14-57 for x in I)
        assert all(B[x]==int(x in [162,164]) for x in I)
        assert all(F[x]-F[332-x]-5==(5*(x-173)+3)//14+(5*(x-173)+10)//14 for x in range(160,173))
        print('margin',list(B.values()),'price',[F[x]-F[164] for x in I],'index',fit)
        print('symmetric',[F[x]-F[332-x]-5 for x in range(160,173)]+[0])


def get_rows(fp,n):
    W=[[0]]
    for a in range(n):
        W.append([0]+list(map(int,fp.readline().split())))
        assert len(W[-1])==n+1
    return W

def run(r,t,fp):
    n=2*(3*r-1)*t
    W=get_rows(fp,n)
    prices=[W]
    print('r,t',r,t)
    for step in (1,2):
        T=get_rows(fp,n)
        changes=[(a,x,T[a][x]-W[a][x]) for a in range(1,n+1) for x in range(1,n+1) if T[a][x]!=W[a][x]]
        print('repair',step,len(changes),changes if len(changes)<=6 else sorted(Counter(d for _,_,d in changes).items()))
        W=T
        prices.append(T)
    assert not fp.read().strip()
    print('formula SHA256',hashlib.sha256(''.join(' '.join(map(str,v[1:]))+'\n' for v in W[1:]).encode()).hexdigest())
    for R,T,J,P in bad:
        if (R,T)==(r,t): inspect(R,T,J,P,prices)
    ck(r,t,W)
bad=[
 (12,10,0,[55,256,62,37,255,76,27]),
 (16,9,0,[12,249,178,7,239,190,8]),
 (16,9,1,[9,196,232,8,184,242,13])]
def inspect(r,t,round,path,W):
 d=t*(3*r-1)
 a,*x,b=path
 z=[path[i]+path[i+1]+path[i+2]-d for i in range(len(x))]
 l=[(y+v-1)//v for y,v in zip(x,z)]
 assert min(path)>=1 and max(path)<=2*d and min(z)>=1 and max(l)<=2*r
 for j in range(len(x)):
    assert (l[j]>r)==(j%2==1)
    assert x[j]+sum(max(0,x[i]-(2*r-l[j])*z[i]) for i in (j-1,j+1) if 0<=i<len(x))<=l[j]*z[j]
 u=sum(x)-r*t*len(x)
 vals=[price[a][x[0]]-price[x[-1]][b]-u for price in W]
 print('path',r,round,path,z,l,'cost',u,'gaps',vals)
 assert vals[round]>0 and vals[-1]<=0

def third(r,t,W,records):
    m=r*t; d=(3*r-1)*t
    weak=relaxed=0
    low_room=pair_room=d
    # We use only the bound on the sum of the counts for the next pair.
    # Iterate over every low compatible with the previous debt.
    for a,x,q,R,k in records:
        g=(a+q-1)//q
        assert r<g<=2*r and 0<=R<=g*q-a and 1<=k<=(3*t+1)//2
        relaxed_now=False
        weak_now=False
        for y in range(1,2*d+1):
            p=a+x+y-d
            if p<=0 or x>r*p:continue
            e=(x+p-1)//p
            if x>(2*r-g)*p+R or a>(2*r-e)*q+e*p-x:continue
            ld=x+y  # width sum at the cut
            b=max(1,d+(y+2*r-e)//(2*r+1-e)-ld)
            assert 1<=b<=2*d
            L=x+W[x][y]-k-m-W[a][x]
            J=ld+W[y][b]-k-2*m-W[a][x]
            assert L>=0 and J>=0
            low_room=min(low_room,L);pair_room=min(pair_room,J)
            if ld+W[y][max(1,d+1-ld)]<k+2*m+W[a][x]:weak_now=True
            if ld+W[y][max(1,d+(y+2*r-1)//(2*r)-ld)]<k+2*m+W[a][x]:relaxed_now=True
        relaxed+=relaxed_now
        weak+=weak_now
    print('terminal margins',low_room,pair_room,'weaker bounds fail at',weak,relaxed)
    assert (358,423,8,2,1) in records and all(k==1 for a,x,q,R,k in records)
    assert low_room==pair_room==0 and weak==relaxed==2
def diagnostic(W):
    r=30; t=9
    a=[381,403,31,368,417,28,358,423]
    u=[sum(a[j:j+3])-801 for j in range(6)]
    ks=[(x+p-1)//p for x,p in zip(a[1:],u)]
    for j in range(6):
        assert (ks[j]>30)==bool(j%2)
        assert a[j+1]+sum(max(0,a[i+1]-(60-ks[j])*u[i]) for i in (j-1,j+1) if 0<=i<6)<=ks[j]*u[j]
    vs=[W[x][y] for x,y in zip(a,a[1:])]
    gs=[v-w-x+270 for v,w,x in zip(vs,vs[1:],a[1:])]
    assert gs==[0,1,-1,1,-1,1]
    assert vs[0::2]==[8,113,-132,22]
    print('third debt',u,ks,vs,gs)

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



if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with Python assertions enabled')
    for r,S in witnesses.items():
        a=word(r,S)
        assert accept(a,10,r)
        margin=10*r*len(a)-sum(a)
        assert margin==int(r!=12)
        print('CI',r,'length',len(a),'deficit',margin)
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,'formula')
        subprocess.run([os.environ.get("CXX","c++"),'-std=c++17','-O2','Formula115.cpp','-o',exe],check=True)
        for r,t in [(12,10),(16,9),(30,9)]:
            with tempfile.TemporaryFile() as fp:
                subprocess.run([exe,str(r),str(t)],check=True,stdout=fp)
                fp.seek(0)
                run(r,t,fp)
