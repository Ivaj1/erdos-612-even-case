# Independent exact control of the cyclic optimum using a two-state
# dynamic program, rather than the local assignment used by the theorem.
def c(a,b):return -(-a//b)
def accept(a,t,R):
 d=(3*R-1)*t;n=len(a)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1 or min(a)<1:return False
 m=[c(x,p) for x,p in zip(a,u)]
 if max(m)>2*R:return False
 for i in range(n):
    if a[i]+sum(max(0,a[j]-(2*R-m[i])*u[j]) for j in (i-1,(i+1)%n))>m[i]*u[i]:return False
 return True




def heights(t):
 j=11*t%7
 if j<=2:return (2,2,2,2,2)
 if j==3:return (2,3,3,3,2)
 if j==4:return (1,1,2,1,1)
 return (2,1,1,1,1)
def piece(t):
 d=11*t
 H=heights(t)
 P=[c(d-x-(2+i)*(y-x)-min(0,y-x),7) for i,(x,y) in enumerate(zip(H,H[1:]))]
 B=2*t-(t-32)//12
 A=d+5-H[-1]-sum(P)-B
 j=(6*A+7*(A//2)+7*H[0]-d)//24
 b=c(d+10*j-6*A,7)
 u=c(B,2)
 v=max(c(d+u-B-H[-1],6),c(2*B+u-H[-1],3))
 Y=d-b-2*j;V=d-2*b-j
 C=[A,Y,2*b,2*j,V,2*j,2*b,Y,A]
 L=[H[0]];W=A
 for i,p in enumerate(P):
    G=d+1-H[i]-W;W+=p-1
    assert 1<=G<=(6-i)*p and 1<=W<=(3+i)*(p+H[i+1]-H[i])
    L.extend([G,W,H[i+1]])
 assert W==d+1-H[-1]-B
 D=[B,d+u-H[-1]-B,H[-1]+v-u]
 a=C+L+D+D[::-1]+L[::-1]
 assert len(a)==41 and max(a)<=2*d and accept(a,t,4)
 assert t+10-2*B+2*v-j==sum(a)-164*t<0
 return 164*t-sum(a)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for t in [*range(32,46),58,101,1000,10**18+7,10**60+39]:
        print(t,'heights',heights(t),'deficit',piece(t))
