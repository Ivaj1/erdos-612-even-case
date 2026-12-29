"""External exact comparison, Note LXXXIV. No input data. Python 3."""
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
      assert b>0
      yield (a,b,(p,q,j),i,Q)


def pieces(T,c,rev):
 events=[]
 for a,b,n,i,P in T:
  if rev:Q=trim(P,-1,0,-c);v=a
  else:Q=trim(P,0,-1,-c);v=b
  if Q:
   x=min(u[int(rev)] for u in Q);y=max(u[int(rev)] for u in Q)
   if x<y:events.extend([(x,1,v),(y,0,v)])
 last=F(0); vs=[F(100)];B=[]
 for x,z,v in sorted(events):
  if x>last:B.append((last,x,min(vs)))
  if z:vs.append(v)
  else:vs.remove(v)
  last=x
 assert vs==[F(100)] and last<100
 B.append((last,F(100),F(100)))
 return B
def push(x,h,B):
 for l,r,v in B:
  if r<=x:continue
  if x+h*v<=r:return x+h*v
  h-=(r-x)/v;x=r
 return x+h*B[-1][2]
def tick(x,h,B,scale=10000):
 y=push(x,h,B)
 z=F((y*scale).__ceil__()-1,scale)
 assert x<=z<100 and sum(max(F(0),min(z,b)-max(x,a))/v for a,b,v in B)<h
 return z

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

def run():
 w0=F(95,8);d0=F(15,2);n=50;dt=F(2,5*n)
 T=list(supports(w0,d0))
 verify(T,w0,d0)
 w=[w0]*(n+1);d=[F(0)]*(n+1)
 for z in range(9):
  for i in range(n):
   w[i+1]=tick(w[i],dt,pieces(T,d[i+1],False),10**5)
  for i in range(n-1,-1,-1):
   d[i]=tick(d[i+1],dt,pieces(T,w[i],True),10**5)
  print("round",z+1,"terminal W",w[-1],"initial distance",d[0])
 assert d[0]==F(49317,6250)>d0
 print("strict comparisons",2*n*(z+1),"gap",d[0]-d0)
if __name__=="__main__":run()
