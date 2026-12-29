"""Exact rational propagation along the contact lines, using Python 3."""
if not __debug__:raise RuntimeError("Run with assertions enabled")
from fractions import Fraction as F
def moves():
 for q in range(14,26):
    E=2*q-27
    for p in range(1,27-q):
        for w in range(1,min(p,27-p-q)+1):
            k=27-q-p-w
            yield p,q,w,k,E

zero=F(0)
def plane(a=0,b=0,h=0):return F(a),F(b),F(h)
def line(v):return v if isinstance(v,tuple) else plane(h=v)
def val(L,P):
  a,b,h=line(L);x,y=P
  return a*x+b*y+h
def lin(*args):
  a=b=c=zero
  for j in range(0,len(args),2):
    u,v,w=line(args[j+1]);k=args[j]
    a+=k*u;b+=k*v;c+=k*w
  return a,b,c
def neg(L):return lin(-1,L)
def sub(L,M):return lin(1,L,-1,M)
def cut(poly,h):
  if not poly:return []
  def push(p):
    if not W or W[-1]!=p:W.append(p)
  W=[];u=poly[-1];a=val(h,u)
  for v in poly:
    b=val(h,v)
    if a*b<0:
        push(tuple((b*x-a*y)/(b-a) for x,y in zip(u,v)))
    if b>=0:push(v)
    u=v;a=b
  if len(W)>1 and W[0]==W[-1]:W.pop()
  return W
def clip(poly,*hs):
  for h in hs:
    poly=cut(poly,h)
    if not poly:break
  return poly
def area(P):
  return len(P)>=3 and sum(x*v-y*u for (x,y),(u,v) in zip(P,P[1:]+P[:1]))!=0

def bext(p,q,w,k,E):
    return F(p*E,q-p-w)
ACTIONS=list(moves())
def bound(A):
    return min([F(q-p-2*k,2*(q-w)) for p,q,w,k,E in ACTIONS if A<bext(p,q,w,k,E)]+[F(1,13)])
As={bext(*v) for v in ACTIONS}
z=F(1,13)
ks=[]
for a in sorted(As,reverse=True):
    m=min(F(q-p-2*k,2*(q-w)) for p,q,w,k,E in ACTIONS if bext(p,q,w,k,E)==a)
    if m<z:ks.append(a);z=m
def thresh():
    for p,q,w,k,E in ACTIONS:
        yield (q-p,-p,-p*E)
        yield (w,w-q,w*E)
def arrange():
    R=[[(F(0),F(0)),(F(6),F(0)),(F(6),F(6))]]
    for a,b,c in sorted(set(thresh()))+[(1,0,-k) for k in ks]:
        S=[]
        for r in R:
            s=[val((a,b,c),p) for p in r]
            if min(s)<0<max(s):S.extend([cut(r,(a,b,c)),cut(r,(-a,-b,-c))])
            else:S.append(r)
        R=S
    return R

from functools import lru_cache
@lru_cache(None)
def fan(actions,cap):
    # vertices of the lower boundary in the (c,s) plane in increasing order of c
    m={F(0):F(0),F(1):F(0)}
    for a,b,k in actions:
        d=F(a,b)
        m[d]=max(F(k,b),m.get(d,0))
    R=[]
    for d,u in sorted(m.items()):
        x=None
        while R:
            v,w,z=R[-1]
            x=(w-u)/(d-v)
            if z is None or z<x:break
            R.pop()
        R.append((d,u,x))
    V=[(x,d*x+u) for d,u,x in R if x is not None and x<cap]
    V.append((cap,max(d*cap+u for d,u,x in R)))
    assert V[-1][1]<=F(1,2)
    return tuple(V)
def region(poly):
    a=sum(x for x,y in poly)/len(poly)
    b=sum(y for x,y in poly)/len(poly)
    actions=[]
    for p,q,w,k,E in ACTIONS:
        if q*a<p*(a+b+E) and q*b<w*(a+b+E):
            actions.append((q-w,q-p,k))
    return fan(tuple(actions),bound(a))
def solve(V,d,e,g): # max c with d c+e s = g in the decreasing-cost cone, select the lowest s
    z=None
    for c,s in V:
        t=d*c+e*s
        if t==g:return c,s
        if t>g:
            if z is None:
                assert d>0
                return g/d,zero
            h,k,b=z
            v=(g-b)/(t-b)
            return h+v*(c-h),k+v*(s-k)
        z=c,s,t
    assert e>0
    return c,(g-c*d)/e
def valid(c,s):
    return F(-1,2)<=c<=F(1,13) and max(0,c)<=s<=F(1,2)
def dp(P,fun):
    for i,b in enumerate(P):
        a=P[i-1]
        assert a!=b
        if a[0]<=b[0] and a[1]<=b[1]:yield (a,b),False
        else:yield (b,a),True
def edges(P,Q):
    # increasing parameter A+B. Return a list of adjacent pieces.
    return sorted((e for e,v in dp(P,None) if v==Q),key=lambda x:sum(x[0]))
def push(W,a,b,h,k):
    if a>=b:return
    if W and W[-1][1]==a and W[-1][2:]==(h,k):W[-1]=(W[-1][0],b,h,k)
    else:W.append((a,b,h,k))
def union(U,V,sgn=1):
    if not V:return U
    if not U:return V
    i=j=0;W=[]
    a=U[0][0];b=V[0][0]
    while i<len(U) and j<len(V):
        _,x,h,k=U[i]
        _,y,f,g=V[j]
        if a<b:
            push(W,a,min(x,b),h,k)
            a=min(x,b)
        elif b<a:
            push(W,b,min(y,a),f,g)
            b=min(y,a)
        else:
            z=min(x,y)
            if h==f or k==g:
                if sgn*(h-f+(k-g)*(z+a)/2)>=0:push(W,a,z,h,k)
                else:push(W,a,z,f,g)
            else:
                p=(f-h)/(k-g)
                if sgn*(k-g)>0:
                    push(W,a,min(z,p),f,g)
                    push(W,max(a,p),z,h,k)
                else:
                    push(W,a,min(z,p),h,k)
                    push(W,max(a,p),z,f,g)
            a=b=z
        if a==x:
            i+=1
            if i<len(U):a=U[i][0]
        if b==y:
            j+=1
            if j<len(V):b=V[j][0]
    if i<len(U):
        for l,r,h,k in U[i:]:
            push(W,max(l,a),r,h,k)
    if j<len(V):
        for l,r,h,k in V[j:]:
            push(W,max(l,b),r,h,k)
    return W
def pt(E,t):
    (a,b),(c,d)=E
    return (a+t*(c-a),b+t*(d-b))
def propagate(V,H,e):
    (l,q),(r,s)=e
    dx=r-l;dy=s-q
    W=[]
    for a,b,h,x,y,z,c0,s0 in H:
        if l<a:
            if r<=a:continue
            lo=(a-l)/dx
        else:lo=zero
        if s>y:
            if q>=y:continue
            hi=(y-q)/dy
        else:hi=F(1)
        if lo>=hi:continue
        U=[]
        for c,d in V+((c0,s0),):
            g=max(h+c*a+d*b,z+c*x+d*y)-c*l-d*q
            k=-c*dx-d*dy
            U=union(U,[(lo,hi,g,k)],-1)
        W=union(W,U)
    return W
def run(R):
    traces={}
    from collections import defaultdict,deque
    nextlayer={}
    waiting=defaultdict(int)
    q=deque([])
    for i,P in enumerate(R):
        for e in edges(P,True):
            assert e not in nextlayer
            nextlayer[e]=i
            if e[0][0]==e[0][1] and e[1][0]==e[1][1]:traces[e]=[(zero,F(1),zero,zero)]
            else:waiting[i]+=1
        if not waiting[i]:q.append(i)
    v=0;size=0
    inv=(F(10),)
    G=[]
    while q:
        i=q.popleft();P=R[i];V=region(P)
        assert area(P)
        H=[]
        for e in edges(P,True):
          for l,r,h,k in traces[e]:
            a,b=pt(e,l);x,y=pt(e,r);g=h+l*k;z=h+r*k
            c,s=solve(V,x-a,y-b,g-z)
            assert valid(c,s) and 10*c+4*s>=-3,(e,c,s,V)
            inv=min(inv,(c+F(2,5)*s,c,s))
            H.append((a,b,g,x,y,z,c,s))
        assert H
        for e in edges(P,False):
            U=propagate(V,H,e)
            assert U and U[0][0]==0 and U[-1][1]==1,(P,e,U)
            for (a,b,h,k),(x,y,f,g) in zip(U,U[1:]):assert b==x and h+k*b==f+g*b
            size+=len(U)
            traces[e]=U
            j=nextlayer.get(e)
            if j is not None:
                waiting[j]-=1
                if waiting[j]==0:q.append(j)
            elif e[0][0]==6 and e[1][0]==6:
                for l,r,h,k in U:
                    x,y=pt(e,l);a,b=pt(e,r)
                    D=(e[1][1]-e[0][1])
                    G.append((y,b,h-k*e[0][1]/D,k/D))
        v+=1
        if v%400==0:print('processed',v,size,flush=True)
    print(v,size,inv,flush=True)
    assert v==len(R) and len(R)==2257
    W=[]
    for l,r,h,k in sorted(G):push(W,l,r,h,k)
    assert W[0][0]==0 and W[-1][1]==6
    for l,r,h,k in W:assert -F(1,2)<=k<=0
    for (l,r,h,k),(a,b,x,y) in zip(W,W[1:]):assert a==r and h+r*k==x+a*y
    print('final linear segments',len(W))
    return W,traces

def maximum(P,U,V):
  h=sub(U,V)
  if all(val(h,p)>=0 for p in P):yield P,line(U);return
  if all(val(h,p)<=0 for p in P):yield P,line(V);return
  yield cut(P,h),line(U);yield cut(P,neg(h)),line(V)
def minimum(P,U,V):
  for Q,L in maximum(P,neg(U),neg(V)):yield Q,neg(L)
def project(P,X,Y,r,h,s):
  # slope r, project as long as x<h+s*b
  I=lin(1,X,r,Y)
  for Q,H in maximum(P,0,lin(1/(F(r)+s),sub(I,h))):
    for S,B in minimum(Q,Y,H):
        yield S,lin(1,I,-r,B),B
def cap(P,X,Y):
  H=lin(1,X,13,Y)
  V=lin(F(1,25),27,F(-2,25),X,F(-1,25),Y)
  a=(F(2,31)-F('.0416'))/F('2.52')
  b=(F(2,37)/F('.76')-F('.0416'))/F('2.52')
  c=F(2,19)-F('.08')
  prev=zero
  for lim,u in [(F('13.49'),a),(F('12.12'),b),(F('10.67'),c),(F('9.50'),F(0))]:
    L=sub(H,lim)
    Q=cut(P,L)
    if area(Q):yield Q,V
    P=cut(P,neg(L))
    if not area(P):return
    V=lin(1,V,prev-u,L)
    prev=u
  yield P,V
X=plane(1);Y=plane(0,1)
Delta=[(zero,zero),(F(27,2),zero),(F(13),F(1)),(F(7),F(7))]
def roof(P=Delta):
  for lo,hi,d,e in [(0,1,0,0),(1,2,4,-4),(2,3,F(11,4),F('-1.5')),(3,4,2,F('.75')),(4,7,F(3,2),F('2.75'))]:
    W=clip(P,sub(Y,lo),sub(hi,Y))
    if not area(W):continue
    U=lin(1,X,d,Y,1,e);B=Y if lo==0 else line(1)
    J=0 if lo==0 else sub(Y,1) if lo==1 else line(1)
    for Q,aux in maximum(W,0,lin(F(1,7),sub(U,8))):
     for V,L in minimum(Q,J,aux):
      A=lin(1,U,-3,L)
      for R,K in minimum(V,B,lin(F(1,17),A,F(4,17),B,F(1,17),1)):
       xx=lin(1,A,4,B,-4,K)
       for R1,x1,y1 in project(R,xx,K,F(13,2),6,6):
        for R2,x2,y2 in project(R1,x1,y1,F(7,2),F(33,4),F(11,4)):
         for R3,x3,y3 in project(R2,x2,y2,F(5,2),F(25,3),F(5,3)):
          yield from cap(R3,x3,y3)
def bridge(P=Delta,Z=F('.7193'),V=F('.9500'),W=F('.2247')):
  P=clip(P,sub(X,6),sub(F(15,2),X))
  for Q,J in maximum(P,0,lin(F(8,11),X,F(-12,11),Y,1,-F(36,11))):
   for R,K in maximum(Q,0,plane(1,-15,5)):
    for U,H in maximum(R,0,plane(1,-14,3)):
      lines=[lin(1,V,F(-2,37),X,F(-13,37),Y),line(F('.05'))]
      d=F(203,880);c=(6*d-1)/13
      for c,d,y in [(c,d,Z-6*c-F(3,2)*d),(-F('.012'),F('.141'),W),(-F('.02'),F('.09'),F('.2082'))]:
        h=(d+F(3,2)*c)*8/11
        d2=(1+F(19,4)*h)/8
        c2=(7*d2-1)/15
        d3=(14*c2+d2+1)/6
        c3=(5*d3-1)/14
        lines.append(lin(1,y,-c,sub(sub(X,6),J),-d,sub(lin(1,Y,F(1,4),J),F(3,2)),h/4-c2,K,c2-c3,H))
      for L in lines:
        S=clip(U,*[sub(L,T) for T in lines if L!=T])
        if area(S):yield S,L
def cond(p,q,w,pad=zero):
  return (plane(p-q,p,p*(2*q-27)+pad),plane(w,w-q,w*(2*q-27)+pad))
def err(p,q,w):return max(0,p*(9-p-4*(2*q-27))+(2*p-q)+max(0,(p-q)*(q+p-w)))
def on(poly,p,q,w,pad=zero):
  return clip(poly,cond(p,q,w,err(p,q,w)*pad)[0],cond(p,q,w,err(w,q,p)*pad)[1])
def plusMoves():
  for q,n in [(13,1),(12,1),(11,2),(10,4),(9,8),(8,19),(7,79)]:
    for m in range(n,38):
     for w in range(1,27+m-q):
        p=27+m-q-w
        yield p,q,w,m
def nonpos():
  for q in range(14,26):
    for w in range(1,27-q):
      for p in range(1,28-q-w):yield p,q,w,p+q+w-27
def inspect(Ps,check=0,pad=F(1,1000)):
   bad={};n=0
   for P,(u,v,h) in Ps:
      c=-u;d=-v
      assert c<=2*d and d>=0 and d<=F(7,10) and c>=-F(1,2) and c<=F(2,15) and 13*c-d<=1,(c,d)
      for p,q,w,m in list(plusMoves())+list(nonpos()):
        if m<check or c*(q-w)-d*(q-p)<=m:continue
        n+=1
        Q=on(P,p,q,w,pad if m>0 else 0)
        if (p,q,w)==(14,13,1):Q=cut(Q,sub(1,Y))
        if area(Q):bad.setdefault((p,q,w),[c,d,Q[0]])
   assert not bad, bad
   print("Position exclusions",n)
def gaps(U,B):
   mn=100;arg=0
   for P,L in U:
     for Q,W in B:
      T=clip(Q)
      for (x,y),(u,v) in zip(P,P[1:]+P[:1]):
        T=cut(T,plane(y-v,u-x,x*v-y*u))
        if not T:break
      if not area(T):continue
      for q in range(15,19):
       for w in range(1,3):
        p=26-q-w
        Z=on(T,p,q,w)
        if not area(Z):continue
        e,r=min((val(sub(L,W),point),point) for point in Z)
        if e<mn:mn=e;arg=(r,q,w,L,W)
   assert mn==F(460283,38192000)>F(3,250)
   print("Minimum reserve difference",mn,arg[:3])


def size(P):return sum(x*v-y*u for (x,y),(u,v) in zip(P,P[1:]+P[:1]))/2
def confirm():
 U=list(roof());B=list(bridge())
 assert all(area(P) and size(P)>0 for P,V in U+B)
 assert sum(size(P) for P,V in U)==size(Delta)
 assert sum(size(P) for P,V in B)==size(clip(Delta,sub(X,6),sub(F(15,2),X)))
 print("Roof and bridge",len(U),len(B))
 for P,(a,b,c) in B:
    assert 0<=-b<=F(1,2)
 for P,V in U:
    for Z in [plane(-2,-2,28),plane(-2,-1,27)]:
        assert all(19*val(V,u)<=val(Z,u) for u in P)
        assert all(22*val(V,u)<=val(Z,u) for u in cut(P,sub(F(6,5),Z)))
    for x,y in P:
        if x==y and y>=6:assert val(V,(x,y))<=0
 print("Roof")
 inspect(U)
 print("Bridge")
 inspect(B,-1)
 I=[(clip(Delta,sub(6,X)),plane(-c,-d))
     for c,d in [(F(-1,2),0),(F(-1,2),F(1,2)),(0,0),(F(1,13),F(1,13)),(F(1,13),F(1,2))]]
 print("Interior")
 inspect(I,1)
 gaps(U,B)
 print("Exterior complete")
confirm()
U,tr=run(arrange())

H=[(min(y for x,y in P if x==6),max(y for x,y in P if x==6),L) for P,L in bridge() if any(x==6 for x,y in P)]
def gap(U,H):
 return min((val(L,(6,b))-h-b*k,b) for l,r,h,k in U for m,n,L in H for b in (max(l,m),min(r,n)) if max(l,m)<=min(r,n))
print("Bridge gap times 10^6, rounded down",int(10**6*gap(U,H)[0]));assert gap(U,H)[0]>F(3,10000)

def inner():
  best=(1,)
  line=zero;bars=[]
  for j in sorted(ks)+[F(6)]:
      bars.append((line,j,bound((j+line)/2)))
      line=j
  for P,L in roof():
    QQ=clip(P,sub(6,X),sub(F(25,6),Y))
    if not area(QQ):continue
    c=zero
    for l,r,t in bars[::-1]:
       Q=clip(QQ,sub(X,l),sub(r,X))
       if area(Q):
        for a,b,h,k in U:
            V=clip(Q,sub(Y,a),sub(b,Y))
            if not area(V):continue
            for x,y in V:
               g=val(L,(x,y))-(h+k*y)-(c+(r-x)*t)
               best=min(best,(g,x,y))
       c+=(r-l)*t
  print('direct roof margin',best[:3]);assert best[0]>F(3,250)
inner()
print('All rational checks passed')
