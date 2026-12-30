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


def accounts(a,r,t):
    assert accept(a,t,r)
    n=len(a)
    assert min(a)>=1 and max(a)<=2*(3*r-1)*t
    u=[a[i-1]+a[i]+a[(i+1)%n]-(3*r-1)*t for i in range(n)]
    v=[x-r*p for x,p in zip(a,u)]
    B=[max(0,b) for b in v]
    D=[max(0,-b) for b in v]
    assert sum(B)-sum(D)==(3*r-1)*(r*t*n-sum(a))
    return B,D,u

def frontier(B,D,L):
    # Compute the exact greatest solution for a periodic sequence.
    n=len(D)
    if sum(D)<sum(B):return None
    P=[]
    for i in range(n):
        A=C=sum(D[(i+s)%n] for s in range(2*L))
        for s in range(n):
            C+=D[(i+s+2*L)%n]-B[(i+s+L)%n]
            A=min(A,C)
        if A<0:return None
        P.append(A)
    # Independent check by assigning distinct reserve slots, modulo a period
    S=sum(D)
    if not S:assert not any(B);return P
    taken=set()
    edge=0
    for j,p in enumerate(P):
        width=B[(j+L)%n]
        assert p+width<=D[j]+P[(j+1)%n]
        assert p+width<=sum(D[(j+s)%n] for s in range(2*L+1))
        assert width<=S
        if width:
            A=(edge+p)%S
            # Store half-open intervals instead of expanding the mass.
            for a,b in [(A,min(A+width,S)),(0,A+width-S)]:
                if a<b:
                    assert all(b<=x or y<=a for x,y in taken)
                    taken.add((a,b))
        edge+=D[j]
    assert sum(b-a for a,b in taken)==sum(B)
    return P

def exact(B,D):
    if sum(B)>sum(D):return None
    i,j=-1,len(D)//2
    assert frontier(B,D,j)!=None
    while j-i>1:
        k=(i+j)//2
        if frontier(B,D,k)==None:i=k
        else:j=k
    return j

def alt(r,m):
    x=lambda j:2*r+35*(m-j)+13
    z=lambda j:2*r+35*j
    Y=23*r-35*m-6
    core=[]
    for j in range(m):core.extend((x(j),Y,z(j),x(j)-12,Y-2,z(j)+23))
    d=27*r-9
    a=[d,2*r-12]+core+[x(m),d]
    B,D,u=accounts(a,r,9)
    assert u[2:-2]==[4,16,4,2,25,2]*m
    count=[c(x,p) for x,p in zip(a,u)]
    assert all(o+count[i-1]<=2*r for i,o in enumerate(count))
    assert all((count[j]>r)==bool(j%2) for j in range(2,2+6*m))
    assert all(sum(B[i:i+6])==7*r+18 and sum(D[i:i+6])==6*r-5 for i in range(2,len(a)-2,6))
    assert sum(B)<sum(D)
    k=m//14
    assert sum(B[2+6*k:len(a)-2-6*k])>sum(D[2:-2])
    j=exact(B,D)
    assert j>6*k
    print("alternating",r,m,len(a),"need",sum(B[2:-2]),"minus",sum(D[2:-2]),"minimum radius",j)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    assert 6000*256*512**2==402653184000
    for r,s in witnesses.items():
        a=word(r,s);B,D,u=accounts(a,r,10)
        j=exact(B,D)
        assert (j is None)==(r!=12)
        print("CI",r,len(a),"delta",10*r*len(a)-sum(a),"minimum radius",j)
    for m in (1,5,14,28,43,70):
        for r in (256*m,271*m+99):alt(r,m)
