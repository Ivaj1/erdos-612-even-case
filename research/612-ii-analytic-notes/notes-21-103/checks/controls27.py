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
 return min(32*(A-B)+r*min(new(r,A)-new(r,B),max(0,75*r-(240 if r<=11 else 254)-8*A-32*B)),
            6*(r-1)*max(0,15*r-17-2*(A+B)))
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
for r in (2,3,4,5,6,7,8,9,11,12,27,103):
 assert contacts([5*r],5,r)
 print('Equality example at r =',r,'with a =',[5*r])

r=24; d=15*r-5
x,y,z,L,R=91,268,5,1,83
assert x+y+z==d+9 and y+x+L==d+5 and R+y+z==d+1
assert 9*x+5*y<=2*r*5*9 and 9*z+y<=2*r*9
assert 2*max(x+L,R+z)<d
extra=32*(x-L)+r*min(new(r,x)-new(r,L),max(0,63*r-8*x-28*L))-6*(r-1)*max(0,15*r-25-2*(x+L))
assert extra==186
assert tent(r,R,z)-tent(r,x,L)<=96*(5-9)
print("Former face exceeds reserve by",extra,"in the neutral window at r = 24.")

# A rational cut satisfies the pair inequalities but has negative endpoint value.
from fractions import Fraction as Q
r=3; d=40
p,q,w=7,8,1
x,y,z=Q(147,8),Q(27),Q(21,8)
L,R=z+p-q,x+w-q
assert 2*(x+L)==d and 2*(R+z)<d
assert x+y+z==d+q and L+x+y==d+p and y+z+R==d+w
assert x/p+y/q==y/q+z/w==2*r
e=Q(1,r)
g,h,B=1-x*e/p,y*e/q-1,1-z*e/w
v=y*e-d*e/2
J=p*g*g/2+(x*e+v)*(g-h)+(3*Q(q,2)+2*w)*h*h-2*(v-w*e)*h+2*w*(1+e+h)*(B-h)
assert J==Q(-29,128)
print("Rational relaxation, J =",J)
# Positive remainders of the lower bound after completing the square.
for r in range(4,9):
 e=Q(1,r)
 a,b,K=(Q(1),4,8*r-3) if r<=5 else (Q(3,2),3,18*r-55)
 F=Q(1) if r<=5 else (2+e)**2
 C=6+3*e+4*(1+e)*a
 B=45-15*e
 U=Q(15,2)+Q(25,2)*e
 A=6+C*e
 D=4*(1+e)*(3+a*(15-4*e)-K*e)+15*e-F
 gap=4*A*B*U-(D-C*U-B*(1+e))**2
 assert gap>0 and 0<=B<=4*C and C*e<=3
 print('r =',r,'square remainder =',gap)
