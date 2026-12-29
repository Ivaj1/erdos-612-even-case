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


from fractions import Fraction as F
from itertools import product
def testmain():
    margins=[]
    for i in range(4,12):
        l=(i+2)//2;q=13-i//4;D=26-2*q;h=10**12 if i==2*D else c(q*i,i-2*D)
        Q=max(15,c(52-i,3));W=c(Q*(i+1),4*Q-52+i+1)
        m=((Q-W)*(26-2*q)*h-l*(h-q)*(2*Q-25))
        n=((Q-W)*(q-1)*h+l*(h-q)*(Q-2))
        rate=10000*m//n-1
        slack=F(m,n)-F(rate,10000)
        # Eliminate Z and D using the error allowances.
        assert slack>=F((Q-W)*(3*h-q)+l*(h-q),n*10**8)
        margins.append(rate)
        print('interior',i,l,q,h,Q,W,'margin',rate)
    assert sum(margins)-2*125-14*57==104
    for K,cap in [(14,13072),(30,13034)]:
        assert F(13)+F(1,K)+F(1,10**10)<F(cap,1000)
    N=10**84*10**65
    assert (100*10**24+20000*10**12)*10**65*10**42*10**14<N
    print('net',sum(margins)-2*125-14*57)
def flow(v):
    b=[max(0,x) for x in v];d=[max(0,-x) for x in v]
    I=range(len(v));n=len(v)
    w=[min(b[i],d[(i+1)%n],max(0,b[i]-d[i-1],d[(i+1)%n]-b[(i+2)%n])) for i in I]
    x=[v[i]-w[i]+w[i-1] for i in I]
    assert sum(x)==sum(v)
    return x,w
def proof(v):
    z=list(v);n=len(v);limit=sum(max(0,x) for x in z)
    for j in range(limit+1):
        B=[max(0,x) for x in z];D=[max(0,-x) for x in z]
        if j==0:opt=dp(B,D)
        assert opt==dp(B,D)
        for i in range(n):
            if B[i]>D[i-1] and D[(i+1)%n]>0:
                g=0
                for k in range(j+1):
                    y=(i-2*j+2*k)%n
                    assert v[y]>0
                    g+=v[y]-max(0,-v[y-1])
                    assert g>0
        z,w=flow(z)
        if not any(w):
            e=sum(max(0,B[i]-D[i-1]-D[(i+1)%n]) for i in range(n))
            s=sum(max(0,D[i-1]-B[i]) for i in range(n))
            assert e==opt and sum(z)==e-s
            return j,e,s
    raise AssertionError('not stopped')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    testmain()
    count=0
    for n in range(1,6):
        for v in product(range(-2,3),repeat=n):
            proof(v);count+=1
    print('short signed cycles',count)
    for r,s in witnesses.items():
        a=word(r,s);check(a,r,10)
        n=len(a);d=(3*r-1)*10
        v=[x-r*(a[i-1]+x+a[(i+1)%n]-d) for i,x in enumerate(a)]
        j,e,w=proof(v)
        assert sum(v)==e-w==(3*r-1)*int(r!=12)
        print('CI',r,n,j,e,w)
    for m in (1,2,3,7,17,31):
        v=[0]+[1,-1]*(m-1)+[1,0]
        assert proof(v)==(m-1,1,0)
    a=[381,403,31,368,417,28,358,423]
    check(a+[801,801],30,9)
    W=[8,-125,113,16,-132,111,22]
    v=[w-z+270-x for w,z,x in zip(W,W[1:],a[1:])]
    assert v==[0,1,-1,1,-1,1]
    print('CVIII interior',v,'zero padded',proof(v+[0]))
    print('The two padding entries in the signed example do not evaluate the price outside the displayed path.')
