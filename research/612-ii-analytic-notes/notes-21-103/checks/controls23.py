"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))

def new(r,A):
 return min(36*A,32*A+r,24*A+6*r,16*A+14*r,6*A+29*r,39*r)
def old(r,A):
 return min(36*A,16*A+15*r,43*r)
def drop(f,r,A,B,C,D):
 return f(r,A)-f(r,B)+f(r,C)-f(r,D)
def tent(r,A,B):
 if A<B:return -tent(r,B,A)
 return min(32*(A-B)+r*min(new(r,A)-new(r,B),max(0,63*r-8*A-28*B)),
            6*(r-1)*max(0,15*r-25-2*(A+B)))
r=103;d=15*r-5
p,q,w=4,8,2
x,z=200,100
L,R=z+p-q,x+w-q
a=[L,x,d+q-x-z,z,R,d,d]
assert contacts(a,5,r)
assert 2*max(x+L,z+R)<d
assert [sum(a[i-1:i+2])-d for i in (1,2,3)]==[p,q,w]
print('Valid cyclic control:',a)
print('Required curve drop:',96*(15-p-q-w))
for f in (old,new):
 print(f.__name__,'drop',drop(f,r,x,R,z,L))
assert drop(old,r,x,R,z,L)==64
assert drop(new,r,x,R,z,L)==96
assert tent(r,R,z)-tent(r,x,L)<=96*(r*(p+q+w-15)+5-q)
for r in (27,103):
 assert contacts([5*r],5,r)
 print('Equality example at r =',r,'with a =',[5*r])
