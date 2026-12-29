"""External exact comparison, Note XCI. No input data. Python 3."""
if not __debug__: raise RuntimeError("Enable assertions for this check.")
from fractions import Fraction as F
st=[(F(0),F(17,2)),(F(1,2),F(13,2)),(F(2,3),F(5)),(F(3,4),F(17,4)),(F(1),F(4)),(F(3,2),F(11,4)),(F(7,3),F(2)),(F(4),F(3,2))]
def G(l):return min(a*l+b for a,b in forms)
forms=[(F(17,2),0)]
for l,a in st[1:]:
 forms.append((a,G(l)-a*l))


# coordinates (d,y); x=d+y. H=(A,B,C) means A*d+B*y <= C.
def shadow(H,D):
 u=[];l=[];L=F(0);R=D
 for a,b,c in H:
  if b>0:u.append((F(-a,b),F(c,b)))
  elif b<0:l.append((F(-a,b),F(c,b)))
  elif a>0:R=min(R,F(c,a))
  elif a<0:L=max(L,F(c,a))
  elif c<0:return
 for a,b in u:
  for e,f in l:
   if a>e:L=max(L,(f-b)/(a-e))
   elif a<e:R=min(R,(f-b)/(a-e))
   elif b<f:return
 if L>=R:return
 assert all(a<=-1 or a>=0 for a,b in u)
 return (L,R,u)
def shapes(U,D,K,r0=200):
 floor=[(-1,-rho-1,c-U)for rho,c in forms]+[(0,-1,0)]
 for q in range(14,25):
  E=2*q-27
  for p in range(1,26-q):
   for w in range(1,27-q-p):
    v=27-q-p-w;s=2*q-p-w;e=q-p-w
    H=floor+[(e,e,p*E),(0,e,w*E)]
    for j,k in [(p,1),(w,-1)]:
     a=max(9-j,0);b=q-2*j;c=(q-j if k==1 else -j)
     H.append((c,b,j*(E+F(a,r0))))
    A=shadow(H,D)
    if A:yield (p,q,w),F(v,s),F(q-p-K*v,s),A

def yStart(U,D):return max([F(0)]+[(U-D-c)/(1+a)for a,c in forms])
def germs(V,D,U):
 # modes list of (M,m, lower cuts,upper cuts); add free movements
 T=[]
 for n,M,m,(L,R,u) in V:
  T.append((M,m,L,R,sorted(set(u)),n))
 for j,(l,rho) in enumerate(st):
  if j+1<len(st):
   z=st[j+1][0]
   xmin=max(F(0),U-z-G(z))
   if xmin>=D:continue
   T.append((F(0),1/(1+rho),xmin,D,[(F(0),z)],(j,)))
  else:T.append((F(0),1/(1+rho),F(0),D,[],(j,)))
 return T


# P entries (d0,d1,slope)
def segments(P,y0):
 for a,b,k in P:
  yield a,b,y0,k
  y0+=k*(a-b)
# Endpoint sweep at ONE shift. A mode contributes two rates. We use the
# adjusted rate before the maximum and the unadjusted one afterwards.
def value(P,T,K,y0,z):
 rows=[]
 for a,b,y,k in segments(P,y0-z):
  events={a:[],b:[]}
  for M,m,L,R,B,n in T:
   l=max(L,b);r=min(R,a)
   for f,g in B:
    assert f+k!=0
    if f+k>0:l=max(l,(y+k*a-g)/(f+k))
    else:r=min(r,(y+k*a-g)/(f+k))
   if l<r:
    events.setdefault(l,[]).append((0,n,0))
    events.setdefault(r,[]).append((1,n,(M,(k-m)/K)))
  A=sorted(events,reverse=True);vals={}
  for d,t in zip(A,A[1:]):
   for sig,n,p in events[d]:
    if sig:
     assert n not in vals
     vals[n]=p
    else:del vals[n]
   assert vals
   rows.append((d,t,max(p[0]for p in vals.values()),max(p[1]for p in vals.values())))
 tail=sum((a-b)*s for a,b,s,f in rows)
 out=tail;where=P[0][0];now=tail
 for a,b,s,f in rows:
  now+=(f-s)*(a-b)
  if now>out:out=now;where=b
 assert out>=tail and isinstance(out,F)
 return out-z/K,where,tail

# Each endpoint of a clipped interval is affine on its active subinterval.
# Record all endpoints of those domains and all crossings between segments.
def endpoints(P,T,K,U,zmax):
 lines=[] # (zlo,zhi,A,B) such that d=A*z+B
 for a,b,y,k in segments(P,U):
  lines.extend([(F(0),zmax,F(0),d,'#')for d in [a,b]])
  for M,m,L,R,B,n in T:
   l=max(L,b);r=min(R,a)
   if l>=r:continue
   low=[(F(0),l)];high=[(F(0),r)]
   for f,g in B:
    v=(-1/(k+f),(y+k*a-g)/(k+f))
    (low if f+k>0 else high).append(v)
   for sig in [1,-1]:
    C=low if sig==1 else high
    E=high if sig==1 else low
    for A,J in C:
     z=F(0);Z=zmax
     for sk,S in [(sig,C),(-sig,E)]:
      for u,v in S:
       # sk*((A-u)*z+J-v)>=0
       if sk*(A-u)>0:z=max(z,(v-J)/(A-u))
       elif sk*(A-u)<0:Z=min(Z,(v-J)/(A-u))
       elif sk*(J-v)<0:Z=-1
     if z<Z:lines.append((z,Z,A,J,(n,sig)))
 tt=set([F(0),zmax])
 for i,(l,r,A,B,n)in enumerate(lines):
  tt.update([l,r])
  for x,y,a,b,w in lines[:i]:
   if A==a:continue
   z=(b-B)/(A-a)
   if l<z<r and x<z<y:tt.add(z)
 print('endpoint segments',len(lines),'shifts',len(tt))
 return sorted(tt)

# Independent interval check. Regenerate the projections from the original
# inequalities, adding the shift to the lower bounds before projection.
def direct(P,K,U,D,y0,z):
 rows=[]
 for a,b,y,k in segments(P,y0-z):
  times=[a,b];parts=[]
  def add(H,s,m):
   # Same elimination with the shift present from the beginning.
   lo,hi=b,a
   for A,B,C in H:
    if B==0:
     if A>0:hi=min(hi,F(C,A))
     elif A<0:lo=max(lo,F(C,A))
     else:assert C>=0
    if B<=0:continue
    for A2,B2,C2 in H:
     if B2>=0:continue
     # (-B2) and B are positive multipliers cancelling y.
     l=A2*B-B2*A;r=C2*B-B2*C
     if l>0:hi=min(hi,F(r,l))
     elif l<0:lo=max(lo,F(r,l))
     elif r<0:return
   if lo<hi:
    parts.append((lo,hi,s,(k-m)/K))
    times.extend([lo,hi])
  floor=[(-k,-1,-y-k*a),(0,-1,0)]+[(-1,-1-t,c-U)for t,c in forms]
  for q in range(14,25):
   for p in range(1,26-q):
    for w in range(1,27-q-p):
     e=q-p-w;v=27-q-p-w;s=2*q-p-w;E=2*q-27
     if F(p*E,e)+G(F(w*E,e))<U:continue
     add(floor+[(e,e,p*E),(0,e,w*E),
                (q-p,q-2*p,p*(E+F(max(9-p,0),200))),
                (-w,q-2*w,w*(E+F(max(9-w,0),200)))],
         F(v,s),F(q-p-K*v,s))
  for j,(l,rho)in enumerate(st):
   add(floor+([(0,1,st[j+1][0])] if j+1<len(st) else []),F(0),1/(1+rho))
  times=sorted(set(times),reverse=True)
  for h,l in zip(times,times[1:]):
   vals=[(s,f)for lo,hi,s,f in parts if lo<=l and hi>=h]
   rows.append((h-l,max(v[0]for v in vals),max(v[1]for v in vals)))
 # Maximal total over all choices of the change, processing in reverse.
 a=b=F(0)
 for d,s,f in reversed(rows):
  a+=s*d
  b=max(a,b+f*d)
 return b-z/K

if __name__=="__main__":
 U=F(12);D=F(15,2);K=F(11,4);H=F(24,65)
 P=[(D,F(29,4),F(2,19)),(F(29,4),F(13,2),F(2,15)),
    (F(13,2),F(25,8),F(5,16)),(F(25,8),F(0),F(7,16))]
 y0=yStart(U,D)
 assert [y for a,b,y,k in segments(P,y0)]==[F(9,19),F(1,2),F(3,5),F(1059,640)]
 assert y0+sum((a-b)*k for a,b,k in P)<4
 T=germs(list(shapes(U,D,K)),D,U)
 print("active supports",len(T))
 mx=F(3,5)
 # A shift of four already contains all supports, since y>=0.
 far=value(P,T,K,y0,F(4))[0]+(4-mx)/K
 assert far<H
 print("tail",far)
 cuts=endpoints(P,T,K,y0,mx)
 result=[(*value(P,T,K,y0,z),z)for z in cuts]
 best=max(result)
 print("maximum, d, suffix without a switch, shift",*best)
 print("margin",H-best[0])
 assert best[0]<H and best[-1]==F(193,896)
 # Check independently using monotonicity of the integral before subtracting z/K.
 # If a narrower shift is used, both rates can only decrease.
 z=mx;count=0;scale=10000
 while z>=0:
  exact=direct(P,K,U,D,y0,z)
  assert exact==value(P,T,K,y0,z)[0]
  new=F((scale*(z+K*(exact-H))).__ceil__(),scale)
  assert new<z
  count+=1
  z=new
 print("second check",count,"intervals, final left endpoint",z)
