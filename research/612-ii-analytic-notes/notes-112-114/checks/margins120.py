"""Auxiliary minima for section 4. Use Python 3. No Lean dependencies."""
from controls120 import formula, ceil

def slacks(r,t):
 a,c=formula(r,t);d=(3*r-1)*t
 z,y,A=a[:3];B,x,l=a[-3:]
 h=a[3];u=(A+2)//3;w=(B+2)//3
 v0=ceil(y,2*r-3);f0=ceil(x,2*r-3)
 U=A+B-t-2*r+2
 b=3*(A+w-h)+h-u;g=3*(B+u-h)+h-w
 p=[a[i-1]+a[i]+a[(i+1)%len(a)]-d for i in range(len(a))]
 l1=min((2*r-2-j)*p[4+3*j]-a[4+3*j] for j in range(r-2))
 l2=min((3+j)*p[-(6+3*j)]-a[-(6+3*j)] for j in range(r-2))
 return [l1,l2,U-v0-f0,3*U-b-v0,3*U-g-f0,5*U-b-g,v0-u,f0-w]
expected=[
 (14,13,0,1,0,2,21,20),
 (22,19,0,0,0,0,28,28),
 (26,19,3,2,2,0,31,31),
 (33,26,4,2,2,0,39,39),
 (36,35,8,4,3,0,45,45)]
for r,b in enumerate([22,30,36,46,54],5):
 result=tuple(min(x) for x in zip(*(slacks(r,t) for t in range(b,b+4*r-2))))
 assert result==expected[r-5]
 print(r,result)
