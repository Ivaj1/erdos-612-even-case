"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))


from fractions import Fraction as Q
assert __debug__
def support(a,p,q,w,l,h,k):
 L,x,y,z,R,d,_=a
 A=x-l*(q-w)-h;B=L+l*(q-p)-h
 T=A+B+(2*q-27)*(43-k)
 return A,B,p*T-q*A,w*T-q*B
l=Q(2758,5554);h=Q(8312,5554);k=Q(7608,5554)
for i,(L,x,y,z,R,p,q,w) in enumerate([(484,33,636,495,36,1,12,15),(1,2,1150,14,1,1,14,13),(1,430,731,8,414,10,17,1),(517,31,605,527,37,1,11,17)]):
 a=[L,x,y,z,R,1152,1152]
 assert contacts(a,9,43)
 assert max(x+L,R+z)*2<1152 and max(x+L+max(x,L),R+z+max(R,z))<1152
 if i<3:
  for u in [l,1-l]:
   assert min(support(a,p,q,w,u,h,k))>=0
  assert min(support(a,p,q,w,1-l if i<2 else l,h,k))==0
  assert min(support(a,p,q,w,Q(1,2),Q(3,2),Q(4,3)))>=0
 else:assert min(support(a,p,q,w,Q(1,2),h,k))<0
 print('sharpness',i+1,'contacts ok')
r=10000
d=27*r-9
heavy=[]
for p,q,w in [(1,27,1),(17,11,1),(20,10,1),(26,9,1),(37,8,2),(35,8,3)]:
 C=1000 if q==27 else ((27-2*q)*r+q-10)//(p+w-q)+1
 x=p*C;z=w*C;L=z+p-q;R=x+w-q;y=d+q-x-z
 a=[L,x,y,z,R,d,d]
 assert min(a)>0 and contacts(a,9,r) and max(x+L,R+z)<14*r-9 and max(x+L+max(x,L),R+z+max(R,z))<d
 v=[L,x,y,z,R,p,q,w]
 print(v)
 heavy.append(v)
def facets(U,V,m):
 return [26*m-3*U-V,46*m-9*U+13*V,146*m-27*U+71*V,
         260*m-27*U+185*V,34*m-3*U+25*V,22*m+19*V]
for i,(L,x,y,z,R,p,q,w) in enumerate(heavy):
 U=p-w;V=2*q-p-w;m=p+q+w-27
 assert min(facets(U,V,m)+facets(-U,V,m))==0
 assert facets(U,V,m)[i]==0
 if i:assert facets(U,V,m)[i-1]==0
 assert contacts([R,z,y,x,L,d,d],9,r)
series=[[14,13,1,3306],[11,15,1,237],[14,13,1,384],[12,14,1,682],[14,13,1,384],[12,14,1,384],[11,15,1,203],[10,15,2,64],[11,14,2,398],[9,15,2,658],[8,16,2,16],[7,16,2,166]]
def zone(k,r,expand=False):
 c=27*(r-10000*k)//25
 assert k>=1 and 10000*k<=r and 7*r<=70407*k-214
 d=27*r-9;x=131600*k-5+12*c;B=6800*k-3+c
 assert 0<d-2*x-B<=28 and 4*(x-B)>max(0,11*r-12*B)
 count=cost=0;a=[B];prev=1
 for i,(p,q,w,n) in enumerate(series):
  n=n*k+(c if not i else 0);count+=n;cost+=n*(p+q+w-27)
  for j in (range(n) if expand else (0,n-1)):
   A=x-j*(q-w);L=B+j*(q-p)
   y=d+p-A-L;z=L+q-p;R=A+w-q;v=1 if i<8 else 2
   assert min(A,L,y,z,R)>0
   assert max(A+L,R+z)+9<14*r and max(A+L+max(A,L),R+z+max(R,z))<d
   assert q*(A+p-1)+p*(y+q-1)<=2*r*q*p
   assert q*(z+w-1)+w*(y+q-1)<=2*r*q*w
   assert (prev if j==0 else w)>=v
   assert v*(A+p-1)+p*(L+v-1)<=2*r*v*p
   if expand:a.extend([A,y,z])
  x-=n*(q-w);B+=n*(q-p);prev=w
 assert cost==3068*k+c and x==45984*k-5 and B==13702*k-3
 assert x+B==59686*k-8 and 10*cost<x-B
 u=29843*k+1;v=u-10;y=d+5-u-v
 assert x+B==u+v and contacts([v,u,y,u,v,d,d],9,r)
 a.extend([x,d,d])
 if expand:
  assert len(a)==3*count+4 and contacts(a,9,r)
  assert contacts(a[::-1],9,r)
 print('r',r,'steps',count,'cost',cost,'D - 10 cost',x-B-10*cost,'expanded',expand)
zone(1,10000,True)
zone(1,10027,True)
zone(173,1739999)
zone(1000,10050000)
