"""Short examples. No classification data or optimizer is required."""
data={"10":[{"X":69,"end":69,"k":11,"h":42,"c":-2,"tps":[[11,17,2],[9,17,4],[7,17,5],[6,16,8],[3,18,8],[2,17,11]]},{"X":63,"end":63,"k":11,"h":37,"c":-12,"tps":[[9,18,2],[8,17,4],[6,17,6],[4,17,8],[2,18,9]]}],"11":[{"X":86,"end":86,"k":12,"h":53,"c":-8,"tps":[[11,17,2],[9,18,3],[7,18,4],[6,17,6],[4,18,7],[3,18,9],[2,17,11]]},{"X":62,"end":62,"k":12,"h":36,"c":-6,"tps":[[10,17,2],[8,17,4],[5,18,5],[4,17,8],[2,17,10]]}],"13":[{"X":69,"end":64,"k":15,"h":38,"c":-3,"tps":[[10,17,2],[8,17,3],[5,18,5],[4,18,6],[2,18,8]]},{"X":102,"end":102,"k":15,"h":63,"c":-8,"tps":[[13,16,1],[11,17,2],[9,17,3],[7,18,4],[6,17,6],[4,18,7],[3,17,9],[2,17,11],[1,16,13]]},{"X":64,"end":69,"k":17,"h":38,"c":-3,"tps":[[8,18,2],[6,18,4],[5,17,6],[3,18,7],[2,17,10]]}],"14":[{"X":98,"end":82,"k":16,"h":54,"c":-4,"tps":[[13,16,1],[10,17,2],[9,17,3],[6,18,4],[4,19,5],[3,19,7],[2,18,9]]},{"X":100,"end":98,"k":15,"h":60,"c":-10,"tps":[[13,16,1],[10,17,2],[10,16,3],[8,17,4],[5,18,5],[4,17,7],[4,16,10],[2,17,10],[1,16,13]]}],"15":[{"X":127,"end":123,"k":15,"h":78,"c":-8,"tps":[[13,16,1],[13,16,2],[10,17,2],[8,18,3],[7,18,4],[6,17,6],[5,17,7],[3,19,7],[2,18,9],[2,16,12],[1,16,13]]},{"X":103,"end":113,"k":14,"h":66,"c":-6,"tps":[[11,17,2],[11,16,2],[7,19,3],[6,18,4],[4,19,5],[3,18,7],[3,16,11],[2,16,12],[1,17,12]]}]}
def ck(a,r,t):
 d=t*(3*r-1);n=len(a)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<=0 or min(a)<1 or max(a)>2*d:return []
 k=[(x-1)//s+1 for x,s in zip(a,u)]
 return [(i,x,u[i],k[i],x+sum(max(0,a[j]-(2*r-k[i])*u[j]) for j in [i-1,(i+1)%n])-k[i]*u[i]) for i,x in enumerate(a)]
def OK(A,r,t):
 Q=ck(A,r,t)
 return bool(Q) and all(k<=2*r and v<=0 for _,x,u,k,v in Q)
def shifted(A,j):return [v+10*j for v in A]

def arcs(r,records):
    a=[];cost=0
    for i,row in enumerate(records):
        x=row["X"];b=5
        assert min(x,row["end"])>=61 and 2*max(x,row["end"])<=30*r-14
        a.append(b)
        qsum=0
        for p,q,w in row["tps"]:
            y=30*r-10+p-x-b;z=b+q-p
            a.extend((x,y,z))
            x+=w-q;b=z;qsum+=q-10
        assert x==5 and b==row["end"] and qsum==row["h"]
        assert row["c"]==14*qsum-5*(row["X"]+b-2*r)
        cost+=row["c"]
        assert row["k"]>=1
        if i==0: assert b+14 < 16*((r+6)//2)-r
        for _ in range(row["k"]):
            a.extend((5,30*r-14-b,b+14))
            b+=14
        assert b+records[(i+1)%len(records)]["X"]==30*r-14
    assert OK(a,r,10) and OK(a[::-1],r,10)
    assert cost==14*(sum(a)-10*r*len(a))==-14
    bad=[(i,s,k,e) for i,x,s,k,e in ck([x+r for x in a],r,11) if e>0 or k>2*r]
    assert bad
    print("r",r,"length",len(a),"sum",sum(a),"delta",-1,"costs",[e["c"] for e in records],"shift to 11 fails at",bad[0])
    return a
def up(x,j):return -(-x//j)
def cut(pairs):
    ans=[]
    for p,w in sorted(pairs):
        if not ans or w<ans[-1][1]: ans.append((p,w))
    return ans
def tips(r,t,B,C,D,direct=False):
    d=t*(3*r-1);q=B+C+D-d
    assert 1<=min(B,C,D) and max(B,C,D)<=2*d and q>=1
    L=d-(2*r-1)*q
    if L<=0:return [(max(1,q+1-D),max(1,q+1-B))]
    N=(B+D-L)//q
    if N<=0:return []
    f=set()
    def add(p,w):
        if 1<=D+p-q<=2*d and 1<=B+w-q<=2*d:f.add((p,w))
    if direct:
        for j in range(1,2*r):
            slack=(2*r-j)*q-C
            if slack<0:continue
            m=max(1,q+1-D,up(B-slack,j))
            n=max(1,q+1-B,up(D-slack,j))
            s=max(m+n,up(B+D-slack,j))
            for p in range(m,s-n+1):add(p,s-p)
    else:
        def wing(B,D,rev):
            for p in range(1,q):
                M=min(N,(D-L)//(q-p))
                for j in (M,B//p,up(B,p)):
                    if 1<=j<=M:
                        w=max(1,q+max(up(L-B,j),up(L,j)-p))
                        if rev:add(w,p)
                        else:add(p,w)
        wing(B,D,False);wing(D,B,True)
        x=max(0,up(L-D,N));y=max(0,up(L-B,N))
        g=max(0,up(L,N)-q-x-y)
        for i in range(g+1):add(q+x+i,q+y+g-i)
    ans=cut(f)
    assert len(ans)<=2*q-1
    return ans
def tile(r,t,B,C,D,p,w):
    d=t*(3*r-1);q=B+C+D-d
    return (D+p-q,B,C,D,B+w-q)
def local(r,t,T):
    d=t*(3*r-1)
    A,B,C,D,E=T
    p,q,w=A+B+C-d,B+C+D-d,C+D+E-d
    if min(T)<1 or max(T)>2*d or min(p,q,w)<1:return False
    return any(C+max(0,B-(2*r-k)*p)+max(0,D-(2*r-k)*w)<=k*q for k in range(1,2*r+1))
def tax(x): return 2*max(x,0)+max(-x,0)
def fee(T,U):
    A,B,C,D,E=T;a,b,c,g,h=U
    return 3*max(0,a-B)+tax(b-C)+tax(D-c)+3*max(0,E-g)
def check(W,r,t):
    d=t*(3*r-1);n=len(W)
    z=sum(sum(T[1:4])-d-t for T in W)
    j=cost=0
    for T,V in zip(W,W[1:]+W[:1]):
        assert local(r,t,T)
        j+=fee(T,V)
        cost+=T[-1]-r*t+sum(max(0,y-x) for x,y in zip(T[1:],V[:-1]))
    assert z+j==3*cost
    word=[max(W[(i-k)%n][k] for k in range(5)) for i in range(n)]
    assert OK(word,r,t)
    assert sum(word)-r*t*n<=cost
    return z,j,cost,word
for r in (10,11,13,14,15):
    a=arcs(r,data[str(r)])
    W=[]
    for i in range(len(a)):
        A,B,C,D,E=[a[(i+k)%len(a)] for k in range(5)]
        f=tips(r,10,B,C,D)
        assert f==tips(r,10,B,C,D,True)
        t=next(s for p,w in f if (s:=tile(r,10,B,C,D,p,w))[0]<=A and s[-1]<=E)
        W.append(t)
    z,j,cost,word=check(W,r,10)
    assert word==a and (z,j,cost)==(-3,0,-1)
    print("compressed",r,"centres",z,"fees",j,"total",cost)
W=[(147,143,144,144,146)]
assert tips(16,9,143,144,144)==[(11,11)]
assert check(W,16,9)==(-1,19,6,[147])
print("single local tile",check(W,16,9))
for r in (141,142,151,999,100000000):
    b=r+16;c=25*r-28
    s=[(13-i,i+up(r+4,12//i)) for i in range(1,13)]
    f=sorted(s+[(13,13)]+[(w,p) for p,w in s])
    assert f==tips(r,9,b,c,b) and len(f)==25
    if r<=151:assert f==tips(r,9,b,c,b,True)
    print("sharp",r,len(f),f[0],f[12])
# Deliberate change of order, includes positive seam penalties.
a=arcs(10,data["10"])
W=[tuple((a+a)[i:i+5]) for i in range(len(a))]
print("even then odd",check(W[::2]+W[1::2],10,10)[:3])
print("controls ok")
