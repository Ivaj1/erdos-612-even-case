"""Piecewise affine recurrence. Python 3, exact rational arithmetic."""
from fractions import Fraction as F
from bisect import bisect_left
if not __debug__:raise RuntimeError("Run with assertions enabled")
D=F(25,6);O=F(0);T=F(27)
def push(R,r,h,k):
  if R and R[-1][1]==h and R[-1][2]==k:R[-1]=(r,h,k)
  else:R.append((r,h,k))
def aff(R,r):
  _,h,k=R[bisect_left(R,(r,))]
  return h,k
def at(R,r):
  h,k=aff(R,r);return h-r*k
def plus(R,H,K=0):return [(r,h+H,k+K) for r,h,k in R]
def merge(R,S,sgn=1):
  if not R:return S
  if not S:return R
  out=[]
  i=j=0;l=O
  while i<len(R) and j<len(S):
    r,h,k=R[i];s,f,g=S[j]
    b=min(r,s)
    if k==g:
        if (h-f)*sgn<=0:push(out,b,h,k)
        else:push(out,b,f,g)
    else:
        u=(h-f)/(k-g)
        if (k-g)*sgn<0:
            if l<u:push(out,min(u,b),h,k)
            if u<b:push(out,b,f,g)
        else:
            if l<u:push(out,min(u,b),f,g)
            if u<b:push(out,b,h,k)
    l=b
    if r==b:i+=1
    if s==b:j+=1
  return out
def rad(A,C):
  for q in range(14,26):
    E=2*q-27
    for p in range(1,27-q):
        for w in range(1,min(p,27-p-q)+1):
            k=27-q-p-w
            v=F(p*E,q-p);a=F(p,q-p)
            lo=max(O,(A-v)/a)
            hi=min(D,C,F(w*E,E+k),w*(C+E)/(q-w))
            if a<1:hi=min(hi,v/(1-a))
            if hi<=lo:continue
            b=(C-v)/a
            if lo<b:yield lo,min(b,hi),v,a,p,q,w,k
            if b<hi:yield max(b,lo),hi,C,O,p,q,w,k
def linecover(A,C):
  # Record the lower envelope at each possible right endpoint.
  edge={};edges=[]
  for l,r,v,a,p,q,w,k in rad(A,C):
    edge[v,a]=[]
    edges.append((l,r,v,a,p,q,w,k))
  edge[C,O]=[]
  return edge,edges
def extend(E,R,c):
  for v,a in E:
    E[v,a]=merge(E[v,a],plus(R,-c*v,c*a))
def domain(A,G,c):
  bound=[]
  for r,h,k in G:
    if A>0:push(bound,min(A,r),h+c*A,k)
    if r>=A:break
  if A<D:push(bound,D,O,-c)
  return bound
def profile(A,C,E,edges,G,c):
  dom=domain(A,G,c)
  base=max(0,c)
  # The constraint to reach dom has infinite priority.
  events={}
  def add(l,u,h,k,t):
    if l>=u:return
    line=(h,k,t)
    events.setdefault(l,[]).append((False,line))
    events.setdefault(u,[]).append((True,line))
  l=O
  for r,h,k in dom:
    add(l,r,h,k,F(100))
    l=r
  for l,r,v,a,p,q,w,k in edges:
    t=(k+c*(q-w))/(q-p)
    if t<=base:continue
    L=l
    W=E[v,a]
    for b,h,d in W[bisect_left(W,(l,)):]:
        u=min(r,b)
        if L<u:add(L,u,h+c*v,d-c*a,t)
        if u==r:break
        L=u
  H=at(dom,D)
  Z=sorted(events,reverse=True)
  active={};out=[]
  for r,l in zip(Z,Z[1:]):
    for ins,z in events[r]:
        n=active.get(z,0)+(1 if ins else -1)
        if n:active[z]=n
        else:active.pop(z,None)
    b=r
    while b>l:
        v=base
        for h,d,t in active:
            if t<=v:continue
            gap=h-H-d*b
            if gap>0:v=t
            elif gap==0:v=max(v,min(t,d))
        j=H+b*v
        nxt=l
        for h,d,t in active:
            # If an inactive constraint never reaches its trigger, skip it.
            if t<v or d==v:continue
            cut=(j-h)/(v-d)
            if nxt<cut<b:nxt=cut
        assert l<=nxt<b and base<=v<=F(1,2)
        for h,d,t in active:
            # A slope which misses the charge is permitted only above its obstacle.
            if t>v:assert j-b*v>=h-b*d and j-nxt*v>=h-nxt*d
        if not out or v!=out[-1][2]:out.append((b,j,v))
        H=j-nxt*v
        b=nxt
  W=out[::-1]
  assert all(0<=d<=1 for _,h,d in W),(A,C,c,max(u[2] for u in W))
  return W
def build(grid,slopes):
  G=[(D,O,O)];A=O;out=[]
  for C in grid:
    E,edges=linecover(A,C)
    cs=slopes(A,C)
    hh=[]
    for i,c in enumerate(cs):
        if not i:W=domain(A,G,c)
        else:W=profile(A,C,E,edges,G,c)
        assert W[-1][0]==D and at(W,D)==at(domain(A,G,c),D)
        left=O
        for r,h,k in W:
            assert left<r and 0<=k<=F(1,2)
            assert h-k*left==at(W,left)
            left=r
        extend(E,W,c)
        hh.append(W)
    G=merge(E[C,O],[(D,O,O)],-1)
    out.append((A,C,cs,hh,G,E,edges))
    A=C
  return out

arr=[F(i,4) for i in range(12,25)]
def gen(A,C):
 return [F(n,200)for n in [-100,-54,-40,-33,-28,-25]+list(range(-23,16))]+[F(1,13)]
from fractions import Fraction as F
import itertools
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
  for lim,u in [(F('13.49'),a),(F('12.14'),b),(F('10.6946'),c),(F('9.50'),F(0))]:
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
def bridge(P=Delta,Z=F('.7281'),V=F('.9588'),W=F('.2335')):
  P=clip(P,sub(X,6),sub(F(15,2),X))
  for Q,J in maximum(P,0,lin(F(8,11),X,F(-12,11),Y,1,-F(36,11))):
   for R,K in maximum(Q,0,plane(1,-15,5)):
    for U,H in maximum(R,0,plane(1,-14,3)):
      lines=[lin(1,V,F(-2,37),X,F(-13,37),Y),line(F('.05'))]
      d=F(203,880);c=(6*d-1)/13
      for c,d,y in [(c,d,Z-6*c-F(3,2)*d),(-F('.012'),F('.141'),W),(-F('.02'),F('.09'),F('.217'))]:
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
def inspect(Ps,check=0,pad=F(1,4600)):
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
   assert not bad,bad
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
   assert mn==F(620967,190960000)>F(2,625)
   print("Minimum reserve difference",mn,arg[:3])

def hulltest(data,U,B):
    safety=F(2,625)
    sumlines=0
    for a,c,C,L,G,es,ee in data:
      dmax=max(d for W in L for r,h,d in W)
      D0=max(max(d for r,h,d in W) for W in L)
      ms=10
      for P,V in U:
        S=clip(P,sub(X,a),sub(c,X),sub(D,Y))
        if not area(S):continue
        l=0
        for b,h,k in G:
            q=clip(S,sub(Y,l),sub(b,Y))
            if area(q):
                W=lin(1,V,-1,plane(-F(1,13),-k,h+c/13))
                m=min(val(W,x) for x in q)
                ms=min(ms,m)
            l=b
      sumlines+=sum(map(len,L))
      print('band',c,'maximum rate',dmax,'scaled margin floor',int(10**6*ms),flush=True)
      assert ms>safety
      assert D0<=F(1,2)
    print("length",sumlines)
    hmin=1
    for P,V in B:
        Vp=[y for x,y in P if x==6]
        if not Vp:continue
        m,n=min(Vp),max(Vp)
        H=[m,n]+[b for b,h,k in G if m<b<n]
        for b in H:
            g=at(G,b) if b<=D else F(0)
            gap=val(V,(6,b))-g
            hmin=min(hmin,gap)
    print("Bridge margin times 10^6, rounded down",int(hmin*10**6))
    assert hmin>F(1,10000)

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
        assert all(22*val(V,u)<=val(Z,u) for u in cut(P,sub(F(1,10),Z)))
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
 data=build(arr,gen)
 hulltest(data,U,B)
 print("All rational checks passed")
if __name__=="__main__":confirm()
