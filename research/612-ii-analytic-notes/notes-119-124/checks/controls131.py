"""Independent rational checks for Note CXXIV. The ten controls are from Note CI."""
from fractions import Fraction as Q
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





def price(t,r,x,L,angle=True):
    H=3*t*r-4*t+4-2*(x+L)
    a=7*(r-3) if t==8 else 6*(r-3-(r==16))
    b=a*max(0,H)
    if angle and t==9:
        b=max(b,((r-4)*(120*(14*H-3*r)+273*max(0,H-26*L)))//260)
    return Q(b,168)
def case(t,r,a,verbose=True):
    N=len(a);d=t*(3*r-1)
    assert accept(a,t,r) and max(a)<=2*d and t in (8,9) and r>=16
    x=lambda i:a[i%N]
    u=lambda i:x(i-1)+x(i)+x(i+1)-d
    pair=lambda i:2*(x(i)+x(i+1))<d
    m=lambda i:u(i+1)+u(i+2)+u(i+3)-3*t
    c=lambda i:r*m(i)+t-u(i+2)
    delta=lambda i:x(i+1)-x(i)
    def guards(i):
        return price(t,r,x(i+1),x(i)),price(t,r,x(i),x(i+1))
    def credit(i,j,angular):
        return price(t,r,x(i+1),x(i),angular)+price(t,r,x(j),x(j+1),angular)-Q(delta(i)-delta(j),3)
    M=0;K=0;Z=0;flat=0;raw=0;seen=set()
    for b in range(N):
        if not pair(b):continue
        for A,B in [(x(b+1),x(b)),(x(b),x(b+1))]:
            assert 0<=price(t,r,A,B)<=Q(r-1,10)*max(0,Q(d,2)+2-Q(3*t,2)-A-B)
        if pair(b-3):continue
        cuts=[b]
        while pair(cuts[-1]+3):
            cuts.append(cuts[-1]+3)
            assert len(cuts)<=N
        seen.update(i%N for i in cuts)
        steps=cuts[:-1]
        low=[i for i in steps if m(i)<=int(r==16)]
        for i in steps:
            if i in low:continue
            p,s=guards(i);v,w=guards(i+3)
            assert max(v-p,s-w)<=c(i)
        if not low:continue
        i,j=low[0],low[-1]+3
        val=sum(m(k) for k in range(i,j,3))
        assert credit(i,j,True)+(r-Q(1,3))*val==guards(i)[0]+guards(j)[1]+sum(c(k) for k in range(i,j,3))
        M+=1;K+=val
        Z+=credit(i,j,True)+(r-Q(1,3))*val
        flat+=credit(i,j,False)+(r-Q(1,3))*val
        def reserve(A,B):return Q(r-1,10)*max(0,Q(d,2)+2-Q(3*t,2)-A-B+max(0,Q(B,r)-2))
        raw+=sum(c(k) for k in steps)+reserve(x(b+1),x(b))+reserve(x(cuts[-1]),x(cuts[-1]+1))
    for i in range(N):
        if pair(i) and i not in seen:
            assert pair(i+3) and Q(9*r+4,21)*(delta(i+3)-delta(i))<=c(i)
    E=sum(a)-t*r*N
    assert Z<=raw<=(3*r-1)*E
    light=None
    if r>=26:
        floor=Q(r*r-22*r+25,12) if t==8 else Q(min(3*r*r-11*r+566,9*r*r-235*r+232),84)
        light=2*M*floor+(r-Q(1,3))*K
        assert floor>0 and light<=Z
    if verbose:print("t r N M net simple flat new raw E",t,r,N,M,K,light,flat,Z,raw,E)
    return M,K,flat,Z,raw,E
for r in (16,17,26,200):
    for t in (8,9):
        case(t,r,[r*t]*5,False)
        case(t,r,[r,10*r,(3*t-11)*r+11],False)
for h in (6,9):
    r=100*h;d=24*r-8
    A=[2*d,2*d,75*h]+[v for j in range(h) for v in (900*h-12*j,1425*h+2+9*j,75*h+3*j+3)]+[888*h,2*d,2*d]
    M,K,flat,Z,raw,E=case(8,r,A)
    assert (M,K)==(1,0) and flat==Z and Z>0
for r in [16,17,26,320]:
    d=27*r-9;n=r-5
    A=[2*d,2*d,n-2,12*n,14*(r+5),n,12*n-13,2*d,2*d]
    case(9,r,A)
for k in [25]:
    for q,cf in [(15,26),(16,13)]:
        r=cf*k;d=27*r-9;h=r-6;l=q-4;x=h+k*l;z=d+1-h-x
        A=[2*d,2*d,z,h]+[b for j in range(k) for b in (x-j*l,d+4-x-h,h+(j+1)*l)]+[h,z,2*d,2*d]
        case(9,r,A)
arm=[[11,15,1],[12,14,1],[9,15,1],[9,15,2],[8,15,2],[7,16,2],[7,15,3],[6,16,3],[6,15,4],[4,17,4],[5,15,5]]
reps=[95,284,31,92,64,38,78,21,85,14,40]
def family(h):
    r=2000*h;d=27*r-9
    x,L=15400*h,h
    out=[2*d,2*d,L]
    pattern=list(zip(arm,reps))
    for (p,q,w),k in pattern+[([w,q,p],j) for (p,q,w),j in pattern[::-1]]:
        a,b=x,L
        for j in range(k*h):
            z=L+q-p;out.extend([x,d+q-x-z,z]);x,L=x+w-q,z
        assert p*((2*q-27)*r+b)-(q-p)*a>=p*(p-9+2*q)
        assert w*((2*q-27)*r+x)-(q-w)*L>=w*(w-9+2*q)
        assert a<=p*r and L<=w*r
    assert x==h and L==15400*h
    out.extend([h,2*d,2*d])
    return out
for h in (1,2):
    a=family(h)
    M,K,flat,Z,raw,E=case(9,h*2000,a)
    assert len(a)==5052*h+6 and (M,K)==(1,-1668*h)
    assert 168*flat==-3696000*h*h-3234408*h+1152<0
    assert 260*168*Z>=32597904000*h*h-1030745568*h+499450>0
    assert raw==Q(6518000*h*h-92149*h+16,5) and E==333712*h-72
for r,seq in witnesses.items():
    a=word(r,seq)
    assert accept(a,10,r) and max(a)<=20*(3*r-1)
    E=sum(a)-10*r*len(a)
    assert E==-(r!=12)
    print('Separate t=10 control r N E',r,len(a),E)
