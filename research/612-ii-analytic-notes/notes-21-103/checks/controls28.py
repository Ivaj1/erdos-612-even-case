"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))


def curve(r,x):
 return min(34*x,24*x+5*r,16*x+13*r,12*x+19*r,6*x+31*r,4*x+36*r,2*x+42*r,49*r)
def potential(r,A,B):
 if A<B:return -potential(r,B,A)
 shade=min(13*(curve(r,A)-curve(r,B)),max(0,970*r-96*A-288*B))
 return min(1248*(A-B)+(3*r-1)*shade,208*(r-2)*max(0,18*r-24-2*(A+B)))
for r in (64,65,100):
 assert contacts([6*r],6,r)
 print('Equality at',r,'with width',6*r)
r=64
d=18*r-6
p,q,w=6,10,1
x,z=240,40
L,R=z+p-q,x+w-q
a=[L,x,d+q-x-z,z,R,d,d]
assert contacts(a,6,r)
assert 2*max(x+L,z+R)<d
assert [sum(a[i-1:i+2])-d for i in (1,2,3)]==[p,q,w]
value=potential(r,R,z)-potential(r,x,L)
required=3744*(r*(p+q+w-18)+6-q)
assert value<=required
print('A marked step with strict loss in the cyclic contact word',a)
print('Potential variation',value,'upper bound',required)
