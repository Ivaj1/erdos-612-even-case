"""Exact controls for the signed sum and for the oriented cuts. No search."""
def control(r,t,a):
    n=len(a)
    d=t*(3*r-1)
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    assert min(u)>0 and min(a)>0 and max(a)<=2*d
    k=[(v+s-1)//s for v,s in zip(a,u)]
    assert max(k)<=2*r
    for i in range(n):
        assert a[i]+sum(max(0,a[j]-(2*r-k[i])*u[j]) for j in (i-1,(i+1)%n))<=k[i]*u[i]
    b=[v-r*s for v,s in zip(a,u)]
    peaks=[i for i in range(n) if b[i]>0 and u[i]>=u[i-1]+u[(i+1)%n]]
    assert len({(i+j)%n for i in peaks for j in (-1,0,1)})==3*len(peaks)
    strict=[i for i in peaks if u[i]>u[i-1]+u[(i+1)%n]]
    strict_sum=sum(sum(b[(i+j)%n] for j in (-1,0,1)) for i in strict)
    payouts=[sum(b[(i+j)%n] for j in (-1,0,1)) for i in peaks]
    excess=sum(a)-r*t*n
    assert sum(b)==-(3*r-1)*excess<=sum(payouts)<=strict_sum
    return (n,excess,sum(b),strict_sum,len(peaks),sum(payouts),sum(payouts)-sum(b))

# From Ivaj, check_612_arcs.py, rank 16. One copy of the earlier period.
rank16=[
        5, 219, 261, 5, 205, 275, 5, 191, 289, 5, 177, 303, 5, 163, 317, 5,
        149, 331, 5, 135, 345, 5, 121, 355, 11, 105, 363, 20, 89, 370, 28, 75,
        375, 37, 62, 377, 49, 49, 377, 62, 37, 375, 75, 28, 370, 89, 20, 363,
        105, 11, 355, 121, 5, 345, 135, 5, 331, 149, 5, 317, 163, 5, 303, 177,
        5, 289, 191, 5, 275, 205, 5, 261, 219, 5, 247, 233, 5, 233, 247,
    ]


from fractions import Fraction as Q
def report(a,r,t=9,detail=0):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 b=[x-r*y for x,y in zip(a,u)]
 h=[Q(max(0,b[i]),u[i]) for i in range(n)]
 mark=[b[i]>0 and u[i-1]+u[(i+1)%n]<=u[i] for i in range(n)]
 P=sum(b[i-1]+b[i]+b[(i+1)%n] for i in range(n) if mark[i])
 W=0
 credits=[0]*n
 for i in range(n):
  j=(i+1)%n
  if b[i]>=0 or mark[i-1] or mark[j]: continue
  v=min((u[i]-Q(1,2))*z+u[i-1]*max(0,h[i-1]-z)+u[j]*max(0,h[j]-z) for z in (0,h[i-1],h[j]))
  assert -b[i]-v >= -Q(b[i],2*u[i])
  credits[i]=-b[i]-v
  W+=credits[i]
  if detail:print(i,'a',a[i],'u',u[i],'b',b[i],'pay',round(float(v),2),'res',round(float(-b[i]-v),2))
 # Globally indexed split, including possible chains through index zero.
 D=[2*u[(i+1)%n] if b[(i+1)%n]>0 and not mark[(i+1)%n] else 0 for i in range(n)]
 R=[2*u[i]-1 if b[i]<0 and not mark[i-1] and not mark[(i+1)%n] else 0 for i in range(n)]
 e=[x-y for x,y in zip(D,R)]
 C=[max(0,e[(i-2)%n],e[(i-2)%n]+e[(i-4)%n]) for i in range(n)]
 exact=0
 for i in range(n):
  z=C[(i+2)%n]
  assert z==max(0,C[i]+e[i]) and C[i]<=R[i] and z<=D[i]
  sent=Q(C[i],2)*h[i-1]+Q(D[i]-z,2)*h[(i+1)%n]
  credit=(-b[i] if R[i] else 0)-sent
  assert credit>=credits[i]
  exact+=credit
 assert sum(b)==P-exact<=P-W
 return (sum(b),P,W,P-W,P-W-sum(b))


def link(r,A,k,L,chk=True):
 d=27*r-9;T=d+1-A-25*k+L
 assert T%2==0
 B=T//2
 start=[2*d,B-14,A+5,d+15-B-A-5,B]
 chain=[A];s=A;X=d+1-B-A
 for i in range(k):
  Y=d+14-s-X
  s-=1+(i<L)
  chain.extend([X,Y,s])
  X-=12-(i<L)
 g=chain+chain[-2::-1]
 a=start+g+start[::-1]
 u=[a[i-1]+a[i]+a[(i+1)%len(a)]-d for i in range(len(a))]
 assert u[2:-2]==[1,15,10]+[1,14,12]*L+[1,14,13]*(k-L)+[1,13,14]*(k-L)+[1,12,14]*L+[1,10,15,1]
 if chk:control(r,9,a)
 E=sum(g)-len(g)*9*r
 assert 3*E-2*(A-B)==2*(k-L-4)
 return B,k-L-4, max((a[i]+u[i]-1)//u[i]+(a[i-1]+u[i-1]-1)//u[i-1]-2*r for i in range(len(a))),a,u

# Cyclic comparison. No scaled instance of a failed theorem is assumed.
assert control(16,10,rank16)[1]==-1
assert report(rank16,16,10)==(47,234,187,47,0)
print("historical t10",report(rank16,16,10))
def paid(r,n,p=4):
 d=27*r-9
 v=14-p
 B=1+v*n
 assert (d-2*B)%13==0
 k=(d-2*B)//13
 a=[]
 for i in range(n):
  x=B-v*i; z=1+v*(i+1)
  a.extend([x,d+14-x-z,z])
 a.append(1)
 for i in range(k):
  X=d-B-13*i
  a.extend([X,d+13-X,1])
 u=[a[i-1]+a[i]+a[(i+1)%len(a)]-d for i in range(len(a))]
 assert u==[p,14,p]*n+[1]+[14,14,1]*k
 credit=2*(3*(5*r-64)+15*(15*r-21-2*B))
 out=control(r,9,a)
 assert credit<=624*out[1]
 print('paid',r,n,k,len(a),credit,out[1])
paid(210,8)

def obstruction(r):
 t=(r+199)//200
 k=(27*r-8-2964*t)//25
 L=25*k-27*r+8+2983*t
 A=125*t
 B,h,s,a,u=link(r,A,k,L)
 assert h<80*t and B==1429*t and s<=0
 d=27*r-9
 assert max(a)<=2*d
 j=5
 gap_len=1+6*k
 E=sum(a[j:j+gap_len])-gap_len*9*r
 assert E==A-9*r+9*k-L
 assert sum(a)-9*r*len(a)>0
 def P(x):return Q(-x,16)-Q(475*(r-1)**2,16*(15*(r-1)+4*x+8))
 net3=3*E-2*(A-B)+2*(P(A)-P(B))
 assert net3<0
 print("conflict",r,t,A,B,k,L,len(a),gap_len,E,2*h,160*t,net3,sum(a)-9*r*len(a))
 if r==200:
  print("oriented",report(a,r))
  assert len(a)==593 and gap_len==583 and sum(a)-9*r*len(a)==16388
 # Prove no finite value by sampling here. These are checks of the formulas.
 H=0; X=A
 def pocket(x,z,q,p,w):
  L=z-q+p;R=x-q+w; y=d+q-x-z
  assert x<=9*(r-1) and z<=9*(r-1)
  assert max((x+p-1)//p,(z+w-1)//w)+(y+q-1)//q<=2*r
  if r==200:
   control(r,9,[2*d,L,x,y,z,R,2*d])
   assert q*L>0 and q*R>0
  return 27-q-p-w
 for q,p,reps,end in [[16,2,2,153],[15,3,3,189],[16,3,8,293],[15,4,3,326],[17,3,3,368],[16,4,10,488],[15,5,10,588],[17,4,2,614],[16,5,10,724]]:
  for _ in range(reps*t):
   X+=q-p
   H+=pocket(X,X,q,p,p)
  assert X==end*t
 assert X==724*t and H==160*t
 X=898*t
 for i in range(30*t):
  X+=9
  assert pocket(X,X,15,6,6)==0
 assert X==1168*t
 Z=724*t
 for i in range(29*t):
  X+=9;Z+=6
  assert pocket(X,Z,14,8,5)==0
 assert (X,Z)==(B,898*t)
obstruction(200)
obstruction(19801)

# Simpler variant without a (14,12) step.
B,h,s,a,u=link(200,120,98,0)
assert len(a)==599 and B==1411
print("variant",len(a),1+6*98,B,h,sum(a)-1800*len(a))
