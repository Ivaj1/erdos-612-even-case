"""External exact comparison, Note LXXXVIII. No input data. Python 3."""
if not __debug__: raise RuntimeError("Enable assertions for this check.")
from fractions import Fraction as F
st=[(F(0),F(17,2)),(F(1,2),F(13,2)),(F(2,3),F(5)),(F(3,4),F(17,4)),(F(1),F(4)),(F(3,2),F(11,4)),(F(7,3),F(2)),(F(4),F(3,2))]
def G(l):return min(a*l+b for a,b in forms)
forms=[(F(17,2),0)]
for l,a in st[1:]:
 forms.append((a,G(l)-a*l))

def trim(P,a,b,c): # ax+by<=c
 Q=[]
 for t,(x,y) in enumerate(P):
  X,Y=P[t-1]
  f=a*x+b*y-c;g=a*X+b*Y-c
  if (f>0)!=(g>0):
   u=F(f,f-g);Q.append((x+u*(X-x),y+u*(Y-y)))
  if f<=0:Q.append((x,y))
 return Q

def supports(w0,d0):
 for q in range(14,25):
  E=2*q-27
  for p in range(1,26-q):
   for j in range(1,27-q-p):
    k=27-q-p-j
    xcap=F(p*E,k+E);ycap=F(j*E,k+E)
    if xcap+G(ycap)<w0:continue
    P=[(F(0),F(0)),(xcap,F(0)),(xcap,ycap),(F(0),ycap)]
    P=trim(trim(P,-1,1,0),1,-1,d0)
    for u,v,rev in ((p,j,False),(j,p,True)):
     e=max(0,9-u)
     a=(q-9)*(q-u)+(E+k)*e
     b=-(q-9)*u
     c=u*(q-9+e)*E
     P=trim(P,b,a,c) if rev else trim(P,a,b,c)
    for i,(l,rho) in enumerate(st):
     if l>ycap:break
     P1=trim(P,0,-1,-l)
     if i+1<len(st):P1=trim(P1,0,1,st[i+1][0])
     P1=trim(P1,-1,-rho,forms[i][1]-w0)
     if P1:
      Q=[(x+rho*y+forms[i][1],x-y) for x,y in P1]
      a=F(2*q-p-j,k);b=F(rho*(q-p)-(q-j),k)
      assert a>0 and b>0
      yield (a,b,(p,q,j),i,Q)


def vertices(H):
 # Independent intersections of the supporting lines of a bounded polygon.
 S=set()
 for i,(a,b,c) in enumerate(H):
  for d,e,f in H[:i]:
   det=a*e-b*d
   if det:
    x=F(c*e-b*f,det);y=F(a*f-c*d,det)
    if all(u*x+v*y<=t for u,v,t in H):
     S.add((x+G(y),x-y))
 return S

def verify(T,w0,d0):
 assert [c*576 for a,c in forms]==[0,576,1152,1476,1620,2700,3708,4860]
 assert [a*576 for a,c in forms]==[4896,3744,2880,2448,2304,1584,1152,864]
 found={(n,i):set(P) for a,b,n,i,P in T}
 assert len(found)==len(T)
 count=0
 for p in range(1,12):
  for q in range(14,25):
   for j in range(1,12):
    if p+q+j>=27:continue
    count+=1
    E=2*q-27;e=q-p-j
    H=[(-1,1,0),(1,-1,d0),(0,-1,0),(e,0,p*E),(0,e,j*E)]
    for u,s in [(p,0),(j,1)]:
     a=(q-u)*(q-9)+e*max(9-u,0);b=-(q-9)*u
     H.append(((b,a) if s else (a,b))+(u*max(q-9,q-u)*E,))
    H.extend((-1,-a,c-w0) for a,c in forms)
    if F(p*E,e)+G(F(j*E,e))<w0:
     assert not any(((p,q,j),i) in found for i in range(8))
     continue
    for i,(l,rho) in enumerate(st):
     extra=[(0,-1,-l)]
     if i<7:extra.append((0,1,st[i+1][0]))
     assert vertices(H+extra)==found.pop(((p,q,j),i),set())
 assert not found
 print("integer directions tested",count,"directions meeting the region",len(set(t[2] for t in T)),"polygons",len(T))


def up(x):return x.__ceil__()
def down(x):return x.__floor__()

def run(n=2250,m=25,step=200):
 w0=F(12);d0=F(15,2);scale=10**12
 T=list(supports(w0,d0))
 verify(T,w0,d0)
 tiny=d0/n
 bands=[[] for _ in range(n)]
 for a,b,nm,l,P in T:
  gain=[max(0,up(tiny*scale*(1-F(i,step)*b)/a))for i in range(m)]
  start=max(0,up(min(d for u,d in P)/tiny)-1)
  end=min(n,down(max(d for u,d in P)/tiny)+1)
  for j in range(start,end):
   q=trim(trim(P,0,1,(j+1)*tiny),0,-1,-j*tiny)
   assert q
   x=down((min(u for u,d in q)-w0)*scale/step)
   y=up((max(u for u,d in q)-w0)*scale/step)
   assert 0<=x<=y
   bands[j].append((gain,x,y))
 B=[max(0,up((F(1,40)-F(i,step))*2*scale)) for i in range(m)]
 comparisons=0
 for Q in reversed(bands):
  prices=[]
  for gain,x,y in Q:
   right=B.copy()
   for i in range(m-2,-1,-1):right[i]=min(B[i],right[i+1]+y)
   prices.append((right,0))
  H=B.copy()
  for i in range(m):
   for j,(gain,x,y) in enumerate(Q):
    right,left=prices[j]
    upper=right[i]+gain[i]
    H[i]=max(H[i],min(left,upper) if i else upper)
    comparisons+=1
   for j,(gain,x,y) in enumerate(Q):
    right,left=prices[j]
    # Check the two inequalities again by direct search, without using the
    # indices or values of the cached running minima as witnesses.
    assert H[i]>=B[i]
    assert (any(H[i]>=B[k]+(k-i)*y+gain[i] for k in range(i,m)) or
            any(H[i]>=H[k]+(k-i)*x for k in range(i)))
    prices[j]=(right,(min(left,H[i]) if i else H[i])-x)
  assert all(new>=old for new,old in zip(H,B))
  B=H
 print(n,m,step,comparisons,B[0],F(B[0],scale),flush=True)
 return F(B[0],scale)

if __name__=="__main__":
 result=run()
 assert result==F(369665058522,10**12)<F(1479,4000)
 print("strict gap",F(1479,4000)-result)
 assert 125*(6912+2016*F(1479,4000))==957177
 assert 25*(6912+23040*F(1479,4000))==385776
 assert F(1479,4000)+F(9,400000)<F(37,100)
 print("thresholds verified")
