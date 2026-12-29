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

def dp(b,d):
    # Variables are indexed by the high they select. A link of length
    # two sees a single cash account. Use one cycle for each orbit of +2.
    n=len(b)
    total=0
    seen=set()
    for root in range(n):
        if root in seen: continue
        orbit=[]
        i=root
        while i not in seen:
            seen.add(i)
            orbit.append(i)
            i=(i+2)%n
        assert i==root
        best=0
        for start in (0,1):
            row={start:b[root]*start}
            for j in orbit[1:]:
                row={x:b[j]*x+max(score-max(x,y)*d[j-1] for y,score in row.items())
                     for x in (0,1)}
            best=max(best,max(score-max(start,y)*d[root-1] for y,score in row.items()))
        total+=best
    return total

def check(a,r,t):
    assert accept(a,t,r)
    assert max(a)<=2*(3*r-1)*t
    n=len(a);J=range(n)
    u=[a[i-1]+a[i]+a[(i+1)%n]-(3*r-1)*t for i in J]
    v=[x-r*y for x,y in zip(a,u)]
    B=[max(x,0) for x in v]
    D=[max(-x,0) for x in v]
    def at(V,i):return V[i%n]
    due=[min(B[i],D[i-1]+at(D,i+1)) for i in J]
    e=[B[i]-due[i] for i in J]
    one=[max(0,due[i]-D[i-1]) for i in J]
    right=[max(0,due[i]-D[i-1]+at(one,i-2)) for i in J]
    left=[due[i]-right[i] for i in J]
    S=[D[i]-right[i-1]-at(left,i+1) for i in J]
    assert min(S+left+right)>=0
    for i in J:
        assert right[i]==max(0,due[i]-D[i-1]+at(right,i-2))
        if e[i]>0:
            assert u[i]>u[i-1]+at(u,i+1)
            assert not at(e,i+1) and not at(e,i+2)
        if one[i] and at(right,i+2):
            assert at(due,i+4)+at(right,i+2)<=at(D,i+3)
    select=[int(x>0) for x in e]
    score=sum(B[i]*select[i]-max(select[i-1],at(select,i+1))*D[i] for i in J)
    assert score==sum(e)==dp(B,D)
    assert sum(e)-sum(S)==sum(v)==(3*r-1)*(r*t*n-sum(a))
    return e,S,one,right

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Use Python with assertions enabled")
    for r,w in witnesses.items():
        seq=word(r,w)
        e,S,o,f=check(seq,r,10)
        assert sum(e)-sum(S)==(3*r-1)*int(r!=12)
        print('CI',r,len(seq),'unpaid',sum(e),'spare',sum(S),'delta',r*10*len(seq)-sum(seq))
    for r in (16,17,30,203,5000,10**10+1):
        d=27*r-9
        a=[4*r,22*r+7,r,4*r-14,22*r+8,r+30,d,d,r-8]
        e,S,o,f=check(a,r,9)
        assert (e[1],o[1],o[3],f[3],S[4])==(r+7,r,0,r-14,10*r+6)
        print('ring',r,'gap',e[1],'second',f[3],'spare V',S[4])
    for n in (1,2,3,4,5,6,7,8,9):
        check([144]*n,16,9)
    # Price values on a path from CVIII. Its two exterior widths can
    # be surrounded by two copies of d. Raw contacts remain valid.
    chain=[381,403,31,368,417,28,358,423]
    check(chain+[801,801],30,9)
    W=[8,-125,113,16,-132,111,22]
    gains=[w-z+270-x for w,z,x in zip(W,W[1:],chain[1:])]
    u=[sum(chain[j:j+3])-801 for j in range(6)]
    pair=[gains[i]*u[i+1]+gains[i+1]*u[i] for i in range(5)]
    assert gains==[0,1,-1,1,-1,1] and pair[0]==14
    print('CVIII gains',gains,'pair tests',pair)
