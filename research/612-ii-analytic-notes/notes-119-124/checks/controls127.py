"""Integer controls, independent of Lean. The seven example words are those of Note CI."""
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




def price(x,a,u):
    h=5-x
    raw=11040*a-27*(max(a-h,0)**2-a*a)+405*h-1890*(u-1)*(h<0)
    return min(132480+30912*(120-x),max(132480,raw))
def check(A):
    n=len(A)
    assert max(A)<=700 and accept(A,10,12)
    def a(i):return A[i%n]
    def u(i):return a(i-1)+a(i)+a(i+1)-350
    def val(i):return price(a(i),a(i+1),u(i))
    def fee(i,j):return sum(a(k)-120 for k in range(i+1,j+1))
    def delta(i,j):return 30912*fee(i,j)+val(j)-val(i)
    for i in range(n):
        if max(a(i),a(i+3))<=20:assert delta(i,i+3)>=0
        if a(i)<=5:
            for l in range(1,24):
                if a(i+l)>5:continue
                if l<=8 or l%3==2 or l%3==0 and max(a(k) for k in range(i,i+l+1,3))<=20:
                    assert delta(i,i+l)>=0
    anchors=[i for i in range(n) if a(i)<=5]
    if not anchors:return
    for e in (3,10):
        def cash(i):return (val(i)+2208*(e-865))//30912
        gaps=[]
        for i,j in zip(anchors,anchors[1:]+[anchors[0]+n]):
            invoice=fee(i,j)+cash(j)-cash(i)
            if j-i>=4:
                gaps.append((j-i,a(i+1),a(j+1),fee(i,j),delta(i,j),invoice))
            assert invoice>=0
        print('Period, phase, nontrivial gaps (length, in, out, cost, raw, integer)',n,e,gaps)
        if n==122:
            assert [g[:4] for g in gaps]==[(16,62,284,-79),(28,102,244,-51)]
            assert all(g[-1]==0 for g in gaps)
for r,seq in witnesses.items():
    A=word(r,seq);N=len(A)
    assert min(A)>=1 and max(A)<=20*(3*r-1) and accept(A,10,r)
    assert sum(A)-10*r*N==-(r!=12)
    print('r period E',r,N,sum(A)-10*r*N)
    if r==12:check(A)
for k in (1,3,7,10):
    A=[20,172,173]*k
    check(A)
    assert min(A)>5 and sum(A)-120*len(A)==5*k
for m in range(1,9):
    A=[5]+[180]*(m-1)+[5]+[180]*6
    if accept(A,10,12):check(A)
print('Contact, rank comparison, width, gap and phase checks passed.')
