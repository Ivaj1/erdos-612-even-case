"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))


def basic(t):
 Amod,Pmod=6,1
 d=8*t
 P=(d-1+Pmod)//5
 H=max(1,d-5*P)
 A=(2*(d+3*H)+Amod)//13
 p=max((A+1)//2,(d+3*H-5*A+2)//3)
 q=p+A-H
 B=d+3*H-3*P-A
 u=(B+1)//2;v=max((d-H+u-B+3)//4,(2*B+u-H+2)//3)
 z=H+v-u;w=v+z-B
 E=2*H+6*(2*P+H)+(2*p+q)+2*(u+v+w)-29*t
 return E, (P,H,A,B,p,q,u,v,z,w)

def word(t):
 E,(P,H,A,B,p,q,u,v,z,w)=basic(t)
 d=8*t;G=P-H
 X=A+2*G;Y=A+G;Z=B+G
 a=[H,X,d+G-X,H,Y,d+G-Y,H,A,d-H+p-A,A,H,d+G-Y,Y,H,d+G-X,X,
    H,Z,d+G-Z,H,B,d-H+u-B,z,z,d-H+u-B,B,H,d+G-Z,Z]
 U=[H,P,P,H,P,P,H,p,q,p,H,P,P,H,P,P,H,P,P,H,u,v,w,w,v,u,H,P,P]
 assert len(a)==29 and min(a)>0 and max(a)<=2*d
 assert U==[a[i-1]+b+a[(i+1)%29]-d for i,b in enumerate(a)]
 assert contacts(a,t,3)
 assert 3*(sum(a)-87*t)==sum(U)-29*t==E==3*(H+6*P+p+A+2*v-15*t)
 if t>=74 or t%5==2:assert E<0
 print('t',t,'balance',E//3,'P,H,A,B,p,q,u,v,z,w',P,H,A,B,p,q,u,v,z,w)
 if t==22:print('witness',a)
for t in [22,23,27,32,37,42,47,73,74,75,78,83,216,10**12+7]:
 word(t)
