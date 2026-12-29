"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))




def trial(r,t):
 assert 500<=r and t<=143 and (t>=67 if t%2 else t>=50)
 n=r//12
 d=t*(3*r-1)
 P=(3*t+1)//2
 b=(t+1)//2-6-3*(t%2)
 p=(4*b+1)//3
 w=2*b-p
 j=4-2*(t%2)
 e=(2*r-1)*P-d
 L=1 if t%2 else t//2
 H=L+(3*(2*r-4*n-e-3*L))%4
 C=(2*r-4*n-e-3*H)//2
 D=n*P+C//2
 assert 2*D==2*n*P+C
 A=2*D+H
 X=A;B=H
 a=[];u=[]
 for v in [P+j]*(n-1)+[D-(n-1)*(P+j)]:
    q=b+v;Z=B+q-p
    Y=d+p-X-B
    K=(13*n+3)//2
    assert X+p-1<=K*p and Z+w-1<=K*w and Y<=(2*r-K)*q
    a.extend([X,Y,Z]);u.extend([p,q,w])
    X,B=X+w-q,Z
 assert X==B==H+D-n*(p-b)
 k=2*r-1-4*n
 a+=a[::-1]+[H];u+=u[::-1]+[1]
 for i in range(k):
    a.extend([d+1-H-A,A+P-1,H])
    u.extend([P,P,1]);A+=P-1
 assert A+2*D+2*H==d+1
 N=len(a)
 assert N==6*n+3*k+1 and min(a)>0 and max(a)<=2*d
 assert u==[a[i-1]+v+a[(i+1)%N]-d for i,v in enumerate(a)]
 assert contacts(a,t,r)
 B=sum(u)-N*t
 assert B==3*(sum(a)-N*r*t)<0
 assert 2*B==6*r+3*e-3*H-12*n*(P-b-t+1)
 print("r,t",r,t,"n,P,p,w,H,C",n,P,p,w,H,C,"length",N,"balance",B//3)
for r,t in [(500,50),(500,67),(500,142),(500,143),(503,50),(503,67),(504,95),(1077,122),(10001,83)]:
 trial(r,t)
