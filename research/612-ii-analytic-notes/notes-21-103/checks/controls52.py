"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))



def example(r,t):
 assert r>=87 and t>=142
 d=(3*r-1)*t
 n=max(1,(r+1)//8)
 P=(d-1)//(2*r-1)+1
 e=(2*r-1)*P-d
 H=1+(2*r-2*n-e-3)%2
 C=(2*r-2*n-e-3*H)//2
 T=n*P+C
 p=(P+12)//4
 left=r-n-1; right=r-n
 assert left>0
 D=[];W=T
 for m in range(n,0,-1):
  b=W//m
  assert P-2<=b<=P+13
  D.append(b);W-=b
 assert W==0
 assert 6*r-6*n+3*e-3*H-6*n*(P-p-t)<0
 assert sum(D)==T and max(D)-min(D)<=1
 steps=[(P,P,1)]*left+[(p,p+b,p) for b in D]+[(1,P,P)]*right
 x=H+T+left*(P-1);B=H
 u=[1];a=[H]
 for i,(f,q,w) in enumerate(steps):
  y=d+f-x-B;z=B+q-f
  a.extend((x,y,z));u.extend((f,q,w))
  x-=q-w;B=z
 assert x==H and B==H+T+right*(P-1)
 assert len(a)==1+3*(2*r-1-n) and min(a)>0 and max(a)<=2*d
 assert u==[a[i-1]+v+a[(i+1)%len(a)]-d for i,v in enumerate(a)]
 assert contacts(a,t,r)
 diff=sum(a)-r*t*len(a)
 assert 3*diff==sum(u)-len(a)*t==1-t+(left+right)*(2*P+1-3*t)+(3*p-3*t)*n+T<0
 print('r,t',r,t,'n,P,e,H,C,p',n,P,e,H,C,p,'layers',len(a),'E',diff,'increments',sorted(set(D)))
for r,t in [(87,142),(88,142),(94,142),(95,143),(1000,142),(202,911),(3000,215),(7001,1000000000003)]:
 example(r,t)
