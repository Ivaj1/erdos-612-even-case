from fractions import Fraction as F
from heapq import heappush,heappop
def ceil(n,m):return -(-n//m)
def intervals(r,h):
 out=[]
 for k,i,j,l in [(13,0,14000,0),(10,14000,28000,420),(6,28000,56000,1540)]:
  if h<=110000*r:out.append((i*r,j*r,300*k-1000))
  for q in range(10,25):
   for p in range(1,26-q):
    for w in range(1,27-p-q):
     m=p+q+w-24;u=q-w;v=q-p;s=u+v
     if s<=0 or m<=0 and q<=12 or m<=1 and q==10:continue
     g=ceil(max(-45000*m,300*k*s+3000*(u-4*v-15*m)),s)
     if g<=0:continue
     M=[(1,2,120000*r),(0,-1,0),
        (v,v-p,(10000*p*(2*q-24)+50*max(0,p*(8-p),p*(8-q)-u*v))*r),
        (-w,u-w,(10000*w*(2*q-24)+50*max(0,w*(8-w),w*(8-q)-u*v))*r),
        (-10-k,-50,100*l*r-10*h+10)]
     P=[(a,c) for a,z,c in M if not z]
     P+=[(z*t-c*a,z*o-c*e) for a,z,e in M for t,c,o in M if c<0 and z>0]
     L=i*r;R=j*r
     for a,c in P:
       if a>0:R=min(R,c//a+1)
       if a<0:L=max(L,ceil(-c,-a))
       if a==0 and c<0:R=-1
     if L<R:out.append((L,R,g))
 return out
def exact(r,h):
    v=sorted(intervals(r,h), reverse=True)
    a=[(0,56000*r)];y=0;cost=0
    while y<56000*r:
        while v and v[-1][0]<=y:
            left,right,u=v.pop()
            heappush(a,(-u,right))
        while a[0][1]<=y:heappop(a)
        z=min(a[0][1],v[-1][0] if v else 56000*r)
        cost+=(z-y)*(-a[0][0]);y=z
    return cost
def wall(r,a,b):
 u=12*r-14-a-b
 return (r-4)*max(0,F(u,12),F(9*u-2*r,99),F(4*u-5*b,44))
def check(r,b):
 assert r%5==0
 x=36*r//5;L=1;R=x-13;z=6;y=24*r-x
 assert L==z+9-14 and R==x+1-14 and x+y+z==24*r-8+14 and 14*x+9*y==2*r*14*9 and 14*z+y<=2*r*14
 assert max(x+L,R+z)*2<24*r-8 and min(x,L,R,z,y)>0
 D=10000*(R-z);h=b*r;I=10000*(R+4*z)
 assert D>=56000*r and h<=min(180000*r,I+3*D//5+15400*r)
 Fh=exact(r,h)
 Q=Fh+3000*h-147000000*r-3000*I
 raw=F(R-z,3)+F((3*r-1)*Q,1350000000)
 W=wall(r,x,L);W1=wall(r,R,z)
 return (min(raw,W1)-W+6, Fh,Q,raw,W,W1)

# Test the actual periodic contacts with both adjacent terms.
r=150
a=[7184,7184,1,1080,2520,6,1067,7184,7184]
u=[a[i-1]+a[i]+a[(i+1)%9]-3592 for i in range(9)]
assert (u[3],u[4],u[5])==(9,14,1)
for i in range(9):
 k=ceil(a[i],u[i])
 assert 1<=a[i]<=7184 and u[i]>0 and k<=300
 assert a[i]+sum(max(0,a[j]-(300-k)*u[j]) for j in (i-1,(i+1)%9))<=k*u[i]
E=sum(a)-r*8*9
assert E==22610
margin,area,Q,raw,capS,capT=check(150,86000)
assert area==43218273582 and Q==27138273582 and raw>capT
assert margin==F(643,22)
print("N E =",len(a),E,"arrival mass lower bound =",Q)
print("raw arrival lower bound, caps, violation lower bound:",raw,capS,capT,margin)
