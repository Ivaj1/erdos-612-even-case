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

def eps(p,q):return max(F(0),F(p*(9-p-1*(2*q-27))+1*(2*p-q),500))
def bext(p,q,w,k,E):
    return F(p*E,q-p-w)+((q-w)*eps(p,q)+p*eps(w,q))/(q*(q-p-w))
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
        yield (q-p,-p,-p*E-eps(p,q))
        yield (w,w-q,w*E+eps(w,q))
def arrange():
    R=[[(F(0),F(0)),(HV,F(0)),(HV,HV)]]
    for a,b,c in sorted(set(thresh()))+[(1,0,-k) for k in ks+[F(6),ss]]:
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
HV=F(38,5)
ss=F(7)
K2=F(1,24)
def region(poly):
    a=sum(x for x,y in poly)/len(poly)
    b=sum(y for x,y in poly)/len(poly)
    actions=[]
    for p,q,w,k,E in ACTIONS:
        if q*a<p*(a+b+E)+eps(p,q) and q*b<w*(a+b+E)+eps(w,q):
            actions.append((q-w,q-p,k))
    return fan(tuple(actions),min(bound(a),K2 if a>ss else F(1,13)))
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
            elif e[0][0]==HV and e[1][0]==HV:
                for l,r,h,k in U:
                    x,y=pt(e,l);a,b=pt(e,r)
                    D=(e[1][1]-e[0][1])
                    G.append((y,b,h-k*e[0][1]/D,k/D))
        v+=1
        if v%400==0:print('processed',v,size,flush=True)
    print(v,size,inv,flush=True)
    assert v==len(R)==2715 
    W=[]
    for l,r,h,k in sorted(G):push(W,l,r,h,k)
    assert W[0][0]==0 and W[-1][1]==HV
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
  a,b,c=F(1,500),F(3,500),F(6,500)
  u=5*a/4
  v=u+3*b/4
  for lo,hi,d,e in [(0,1,0,0),(1,2,4,-4),(2,2+a,4,-4),(2+a,3+b,F(11,4),F('-1.5')+u),(3+b,4+c,2,F('.75')+v),(4+c,7,F(3,2),F('2.75')+v+c/2)]:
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
def cond(p,q,w,pad=zero):
  return (plane(p-q,p,p*(2*q-27)+pad),plane(w,w-q,w*(2*q-27)+pad))
def err(p,q,w):return max(0,p*(9-p-1*(2*q-27))+1*(2*p-q)+max(0,(p-q)*(q+p-w)))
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
def inspect(Ps,check=0,pad=F(1,500)):
   bad={};n=0
   for P,(u,v,h) in Ps:
      c=-u;d=-v
      assert c<=2*d and d>=0 and d<=F(7,10) and c>=-F(1,2) and c<=F(2,15) and 13*c-d<=1,(c,d)
      for p,q,w,m in list(plusMoves())+list(nonpos()):
        if m<check or c*(q-w)-d*(q-p)<=m:continue
        n+=1
        Q=on(P,p,q,w,pad)
        if (p,q,w)==(14,13,1):Q=cut(Q,sub(1,Y))
        if area(Q):bad.setdefault((p,q,w),[c,d,Q[0]])
   assert not bad,bad
   print("Position exclusions",n)

def box(P):
 return (min(x for x,y in P),max(x for x,y in P),min(y for x,y in P),max(y for x,y in P))
def hits(a,b):
 return a[0]<b[1] and a[1]>b[0] and a[2]<b[3] and a[3]>b[2]
def gaptest(R,tr,U,safe=F(77,5000),low=6):
 seen=0;N=0;n=0
 roofs=[(P,V,box(P)) for P,V in U]
 for i,P in enumerate(R):
    bb=box(P)
    if bb[1]<=low:continue
    a=sum(x for x,y in P)/len(P)
    b=sum(y for x,y in P)/len(P)
    actions=[(p,q,w) for p,q,w,k,E in ACTIONS if k>0 and q*a<p*(a+b+E)+eps(p,q) and q*b<w*(a+b+E)+eps(w,q)]
    if not actions:continue
    V=region(P)
    seen+=1
    H=[]
    for e in edges(P,True):
          for l,r,h,k in tr[e]:
            a,b=pt(e,l);x,y=pt(e,r);g=h+l*k;z=h+r*k
            c,s=solve(V,x-a,y-b,g-z)
            H.append((a,b,g,x,y,z,c,s))
    for T,L,bc in roofs:
        if not hits(bb,bc):continue
        Q=P
        for (x,y),(u,v) in zip(T,T[1:]+T[:1]):
            Q=cut(Q,plane(y-v,u-x,x*v-y*u))
            if not Q:break
        if not area(Q):continue
        n+=1
        for a,b,h,x,y,z,c0,s0 in H:
            S=clip(Q,sub(X,a),sub(y,Y))
            if not area(S):continue
            N+=1
            for c,d in ((c0,s0),)+V:
                g=max(h+c*a+d*b,z+c*x+d*y)
                W=sub(plane(-c,-d,g+safe),L)
                S=cut(S,W)
                if not area(S):break
            if area(S):
                if all(any(val(sub(plane(-c,-d,max(h+c*a+d*b,z+c*x+d*y)+safe),L),u)>0 for u in S)for c,d in ((c0,s0),)+V):
                    print('FAILED',i,actions,[(float(x),float(y))for x,y in S][:4],flush=True)
                    return False
 print("gaptest",safe,seen,n,N,flush=True)
 return True
def interior(tr):
  U=[]
  for e,W in tr.items():
    (x,b),(y,d)=e
    if x==y==6:
        for l,r,h,k in W:U.append((b+l*(d-b),b+r*(d-b),h-b*k/(d-b),k/(d-b)))
  U.sort()
  assert U[0][0]==0 and U[-1][1]==6
  assert all(x[1]==y[0] for x,y in zip(U,U[1:]))
  return U

def size(P):return sum(x*v-y*u for (x,y),(u,v) in zip(P,P[1:]+P[:1]))/2
def confirm():
 U=list(roof())
 assert all(area(P) and size(P)>0 for P,V in U)
 assert sum(size(P) for P,V in U)==size(Delta)
 print('Roof',len(U))
 for P,V in U:
    for Z in [plane(-2,-2,28),plane(-2,-1,27)]:
        assert all(19*val(V,u)<=val(Z,u) for u in P)
        assert all(22*val(V,u)<=val(Z,u) for u in cut(P,sub(F(6,5),Z)))
    for x,y in P:
        if x==y and y>=6:assert val(V,(x,y))<=0
 print("Roof")
 inspect(U)
 for l,h,K in [(0,ss,F(1,13)),(ss,HV,K2)]:
    P=clip(Delta,sub(h,X),sub(X,l))
    I=[(P,plane(-c,-d))
       for c,d in [(F(-1,2),0),(F(-1,2),F(1,2)),(0,0),(K,K),(K,F(1,2))]]
    inspect(I,1)
confirm()

def main():
 R=arrange()
 G,tr=run(R)
 U=list(roof())
 assert gaptest(R,tr,U,F(77,5000))
 return G,tr,R
G,tr,R=main()
U=interior(tr)

def inner():
  best=(1,)
  line=zero;bars=[]
  for j in sorted(ks)+[F(6)]:
      bars.append((line,j,bound((j+line)/2)))
      line=j
  for P,L in roof():
    QQ=clip(P,sub(6,X),sub(F(17,4),Y))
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
  print('direct roof margin',best[:3]);assert best[0]>F(9,500)
inner()
print("All exact comparisons passed")
