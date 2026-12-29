"""A rational envelope for the whole upper suffix in the multiplier nine problem."""
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Assertions must be enabled.')
D=F(17,2);C=F(178,5)
P=[(F(0),F(48)),(F(25,8),F(135,4)),(F(13,2),F(25)),(D,F(25))]
def project(H):
 l,h=F(0),D;u=[];v=[]
 for a,b,c in H:
  if b>0:u.append((F(-a,b),F(c,b)))
  elif b<0:v.append((F(-a,b),F(c,b)))
  elif a>0:h=min(h,F(c,a))
  elif a<0:l=max(l,F(c,a))
  elif c<0:return
 for a,b in u:
  for e,f in v:
   if a>e:l=max(l,(f-b)/(a-e))
   elif a<e:h=min(h,(f-b)/(a-e))
   elif b<f:return
 if l<h:return l,h,u
def diagram(r0):
 ans=[]
 for q in range(7,29):
  for p in range(1,30-q):
   for w in range(1,31-q-p):
    m=p+q+w-27;alpha=q-w;beta=q-p;s=alpha+beta
    if q<=10 or (q==11 and m<2)or (q<=13 and m<1):continue
    assert s>0
    M=F(-37*m,s);f=F(-37*m+2*alpha-13*beta,s)
    if M<=0 and f<=-5:continue
    def eps(p,w):
     return F(max(0,p*(9-p)+max(0,(p-q)*(q-w+p))),r0)
    H=[(0,-1,0),(1,2,14),(2,3,27),(q-p,q-2*p,p*(2*q-27)+eps(p,w)),(-w,q-2*w,w*(2*q-27)+eps(w,p))]
    z=project(H)
    if not z:continue
    l,h,u=z
    U=sorted(set((2+15*a,15*b)for a,b in u))
    assert f<=11 and M<=16 and (m<0 or f<=0)
    ans.append((M,f,l,h,U,(p,q,w)))
 ans.append((F(0),F(0),F(0),D,[(F(37,11),F(-54,11)+F(432,r0))],(0,0,0)))
 return ans

def measure(T,z):
 H=[]
 for (a,y),(b,v)in zip(P,P[1:]):
  q=(v-y)/(b-a);J=y-z-q*a
  ev=[(a,0,(),0),(b,0,(),0)]
  for M,f,L,R,U,n in T:
   l=max(a,L);r=min(b,R)
   if l>=r:continue
   for j,k in U:
    if j>q:l=max(l,(J-k)/(j-q))
    elif j<q:r=min(r,(J-k)/(j-q))
    elif J>k:r=l;break
   if l<r:ev.extend([(l,2,n,(M,f)),(r,1,n,0)])
  ev.sort();ds={(): (F(0),-2+F(3,5)*q)}
  for (d,sig,n,m),(t,_,_,_) in zip(ev,ev[1:]):
   if sig==1:del ds[n]
   if sig==2:ds[n]=m
   if d==t:continue
   u=max(e[0]for e in ds.values());f=max(e[1]for e in ds.values())
   if H and H[-1][2:5]==(u,f,q):H[-1]=(H[-1][0],t,u,f,q,J)
   else:H.append((d,t,u,f,q,J))
 right=sum(f*(t-d)for d,t,u,f,q,J in H)
 now=right+P[0][1]-z
 best=now;mass=0
 for d,t,u,f,q,J in H:
  mass+=u*(t-d)
  now+=(q+u-f)*(t-d)
  best=max(best,now)
 assert mass+P[-1][1]-z==now
 return best+min(0,F(14,51)*(F(47,2)-25+z)),mass


# Second implementation. Eliminate Y with integer coefficients, include
# all three support lines for P before projection, then integrate right to left.
def modes():
 for total in range(3,31):
  for q in range(11,total-1):
   if total<29 and q==11:continue
   if q<14 and total<28:continue
   for w in range(1,total-q):
    p=total-q-w
    m=total-27;s=3*q-total
    assert 0<s<=54
    M=F(-37*m,s)
    f=M+F(2*(q-w)-13*(q-p),s)
    if f<=-5 and m>=0:continue
    def err(b,c):
     return max(0,b*(9-b),b*(9-b)+(b-q)*(q+b-c))
    # coordinates d,Y scaled by 10000
    H=[(0,-1,0),(1,2,140000),(2,3,270000),
       (q-p,q-2*p,p*(2*q-27)*10000+err(p,w)),
       (-w,q-2*w,w*(2*q-27)*10000+err(w,p))]
    yield (M,f,H)
def span(H):
 lo,hi=(0,1),(85000,1)
 for a,b,c in H:
  if b>0:continue
  for i,j,k in ([(0,1,0)] if b==0 else H):
   if j<=0:continue
   u=j*a-b*i;v=j*c-b*k
   if u==0:
    if v<0:return
   elif u<0:
    if v*lo[1]<u*lo[0]:lo=(-v,-u)
   else:
    if v*hi[1]<u*hi[0]:hi=(v,u)
 if lo[0]*hi[1]<lo[1]*hi[0]:return F(*lo)/10000,F(*hi)/10000
lines=[(114,1200,25),(70,1130,27),(0,25,1)]
def independent(U,a):
 z=10000*a
 assert z.denominator==1
 z=int(z)
 L=[(-i-2*k,-15*k,k*z-10000*j) for i,j,k in lines]
 intervals=[]
 for M,f,H in U:
  u=span(H+L)
  if u:
   assert M<=16 and f<=11
   intervals.append((*u,M,f))
 v=span([(-11*i-37*k,0,11*(k*(z+432)-10000*j)-540000*k)for i,j,k in lines])
 if v: intervals.append((*v,0,0))
 borders=[F(0),F(25,8),F(13,2),F(17,2)]
 edges=sorted(set(borders+[x for u in intervals for x in u[:2]]),reverse=True)
 # Evaluate on open intervals, choosing the largest price first.
 im=sorted(((m,x,y)for x,y,m,f in intervals if m>0),reverse=True)
 ih=sorted(((f,x,y)for x,y,m,f in intervals),reverse=True)
 mass=0;debt=0;peak=25
 for y,x in zip(edges,edges[1:]):
  t=(y+x)/2
  M=next((m for m,l,r in im if l<t<r),0)
  price=next((f for f,l,r in ih if l<t<r),-5)
  slope=F(114,25) if t<borders[1] else F(70,27) if t<borders[2] else F(0)
  f=max(price,-2-F(3,5)*slope)
  assert 0<=M<=16 and -5<=f<=11
  mass+=M*(y-x)
  debt+=(f-M)*(y-x)
  peak=max(peak,debt+max((j-i*x)/k for i,j,k in lines))
 return peak+mass-a+min(0,(14*a-21)/51),mass

def check():
 T=diagram(10000);U=list(modes())
 print('projected intervals (including extra), modes before projection',len(T),len(U))
 def checked(a):
  t=measure(T,a)
  u=independent(U,a)
  assert t==u,(a,t,u)
  return t
 # Beyond 48 the shift can only decrease the objective relative
 # to densities evaluated at 54 and the subtraction evaluated at 48.
 tail=checked(F(54))[0]+6
 assert tail<C
 print('tail',tail)
 a=F(48);count=0;worst=(0,0)
 while a>=-10:
  v,_=checked(a)
  worst=max(worst,(v,a))
  b=F((10000*(a+v-C)).__ceil__(),10000)
  assert b<a and v+a-b<=C
  count+=1
  a=b
 mass=checked(F(-10))[1]
 assert mass<=2
 print('intervals',count,'lowest left endpoint',a)
 print('largest sampled value and shift',*worst)
 print('mass for shift -10',mass)
 print('All exact comparisons passed.')
if __name__=='__main__':check()
