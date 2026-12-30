"""CXXVII independent checks. Only standard Python 3. Lean uses its own arithmetic proof."""
from fractions import Fraction as F
def ceil(n,m):return -(-n//m)
def local(b,k,i,j,l,lo=200):
    # b integer height lower limit in 1/10000. i,j exclusive in 1/10000. chi=(k*d+100*l)/10
    out=[]
    if b<=110000:out.append((i,j-1,300*k-1000))
    for q in range(10,25):
     for p in range(1,26-q):
      for w in range(1,27-p-q):
       m=p+q+w-24;u=q-w;v=q-p;s=u+v
       if s<=0 or m<=0 and q<=12 or m<=1 and q==10:continue
       g=ceil(max(-45000*m,300*k*s+3000*(u-4*v-15*m)),s)
       if g<=0:continue
       # A*d+B*Y<=C/10000
       M=[(1,2,120000),(0,-1,0),
          (v,v-p,10000*p*(2*q-24)+ceil(10000*max(0,p*(8-p),p*(8-q)-u*v),lo)),
          (-w,u-w,10000*w*(2*q-24)+ceil(10000*max(0,w*(8-w),w*(8-q)-u*v),lo)),
          (-10-k,-50,100*l-10*b+1)]
       P=[(a,c) for a,z,c in M if not z]
       P+=[(z*t-c*a,z*o-c*e) for a,z,e in M for t,c,o in M if c<0 and z>0]
       L=i;R=j-1
       for a,c in P:
         if a>0:R=min(R,c//a)
         if a<0:L=max(L,(-c)//(-a))
         if a==0 and c<0:R=-1
       if L<=R:out.append((L,R,g))
    return out
def layer(b,lo=200):
 d=[]
 for k,i,j,l in [(13,0,14000,0),(10,14000,28000,420),(6,28000,56000,1540)]:d.extend(local(b,k,i,j,l,lo))
 return d
def area(v):
    v=sorted(v,reverse=True)
    a=[(0,100000)];y=0;cost=0
    import heapq
    while y<56000:
        while v and v[-1][0]<=y:
            left,right,u=v.pop()
            heapq.heappush(a,(-u,right+1))
        while a[0][1]<=y:heapq.heappop(a)
        z=min(a[0][1],v[-1][0] if v else 56000)
        cost+=(z-y)*(-a[0][0]);y=z
    return cost
def test(lo=200,C=133500):
 b=0;cnt=0;out=[]
 while b<180000 and cnt<160:
    z=layer(b,lo)
    assert max(i[-1] for i in z)<=18000
    A=area(z)
    t=C+49000-ceil(A,3000)
    out.append((b,t,A,len(z)))
    if t<=b:break
    b=t;cnt+=1
 return out

steps=test()
assert len(steps)==67
assert [i for i,(_,t,_,_) in enumerate(steps) if t<=0]==[]
assert [steps[i-1][1] for i in (8,16,24,32,40,48,56,64,67)]==[83710,87703,101140,108806,114400,125111,148576,167489,180903]
print("steps, minimum increase, final height, active strips:", len(steps),min(t-b for b,t,a,n in steps),steps[-1][1],sum(n for b,t,a,n in steps))
# Independent summation by horizontal slices, without any sort of the strips.
def horizontal(z):
    low=result=0
    for u in sorted(set(t for a,b,t in z)):
        union=0
        for a,b,t in z:
            if t>=u:union |= ((1<<(b-a+1))-1)<<a
        result+=bin(union).count('1')*(u-low);low=u
    return result
for b,t,val,N in steps:
    assert horizontal(layer(b))==val and 3000*t+val<=547500000 and b<t
print("Two layer sums agree. Conservative outward rounding check:")
from fractions import Fraction as F
def ceil(n,m):return -(-n//m)
def local(b,k,i,j,l,lo=200):
    # b integer height lower limit in 1/10000. i,j inclusive in 1/10000. chi=(k*d+100*l)/10
    out=[]
    if b<=110000:out.append((i,j,300*k-1000))
    for q in range(10,25):
     for p in range(1,26-q):
      for w in range(1,27-p-q):
       m=p+q+w-24;u=q-w;v=q-p;s=u+v
       if s<=0 or m<=0 and q<=12 or m<=1 and q==10:continue
       g=ceil(max(-45000*m,300*k*s+3000*(u-4*v-15*m)),s)
       if g<=0:continue
       # A*d+B*Y<=C/10000
       M=[(1,2,120000),(0,-1,0),
          (v,v-p,10000*p*(2*q-24)+ceil(10000*max(0,p*(8-p),p*(8-q)-u*v),lo)),
          (-w,u-w,10000*w*(2*q-24)+ceil(10000*max(0,w*(8-w),w*(8-q)-u*v),lo)),
          (-10-k,-50,100*l-10*b+1)]
       P=[(a,c) for a,z,c in M if not z]
       P+=[(z*t-c*a,z*o-c*e) for a,z,e in M for t,c,o in M if c<0 and z>0]
       L=i;R=j
       for a,c in P:
         if a>0:R=min(R,ceil(c,a))
         if a<0:L=max(L,(-c)//(-a))
         if a==0 and c<0:R=-1
       if L<=R:out.append((L,R,g))
    return out
def layer(b,lo=200):
 d=[]
 for k,i,j,l in [(13,0,14000,0),(10,14000,28000,420),(6,28000,56000,1540)]:d.extend(local(b,k,i,j,l,lo))
 return d
def area(v):
    v=sorted(v,reverse=True)
    a=[(0,100000)];y=0;cost=0
    import heapq
    while y<56001:
        while v and v[-1][0]<=y:
            left,right,u=v.pop()
            heapq.heappush(a,(-u,right+1))
        while a[0][1]<=y:heapq.heappop(a)
        z=min(a[0][1],v[-1][0] if v else 56001)
        cost+=(z-y)*(-a[0][0]);y=z
    return cost
def test(lo=200,C=133500):
 b=0;cnt=0;out=[]
 while b<180000 and cnt<160:
    z=layer(b,lo)
    assert max(i[-1] for i in z)<=18000
    A=area(z)
    t=C+49000-ceil(A,3000)
    out.append((b,t,A,len(z)))
    if t<=b:break
    b=t;cnt+=1
 return out

alt=test()
assert alt[-1][1]>=180000
print("steps, minimum increase, final height, active strips:",len(alt),min(t-b for b,t,a,n in alt),alt[-1][1],sum(n for b,t,a,n in alt))
# Contacts in the independent t=10 controls of CI.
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



def word(r,seq,H=5,t=10):
    d=t*(3*r-1);v=3*t//2-1;j=d+1-3*H
    out=[]
    for i,(_,a,b,m) in enumerate(seq):
        L=H;X=a+H
        for p,q,w in m:
            z=L+q-p;Y=d+q-X-z
            out.extend((X,Y,z))
            X,L=X+w-q,z
        assert X==H and L==H+b
        out.append(H)
        k,e=divmod(j-b-seq[(i+1)%len(seq)][1],v);assert not e and k>=0
        for _ in range(k):
            out.extend([d+1-H-L,L+v,H]);L+=v
    return out

witnesses={
    10:[[36,58,58,[[9,18,2],[8,17,4],[6,17,6],[4,17,8],[2,18,9]]],[6,64,64,[[11,17,2],[9,17,4],[7,17,5],[5,17,7],[4,17,9],[2,17,11]]]],
    11:[[18,57,57,[[10,17,2],[8,17,4],[5,18,5],[4,17,8],[2,17,10]]],[24,81,81,[[11,17,2],[9,18,3],[7,18,4],[6,17,6],[4,18,7],[3,18,9],[2,17,11]]]],
    12:[[12,97,97,[[13,16,1],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[1,16,13]]],[-12,57,57,[[12,16,2],[8,17,3],[4,20,4],[3,17,8],[2,16,12]]]],
    13:[[15,98,101,[[13,16,1],[10,18,2],[9,17,3],[7,18,4],[5,18,6],[4,18,7],[3,18,9],[2,16,12],[1,16,13]]],[24,97,97,[[13,16,1],[11,17,2],[9,17,3],[7,18,4],[6,17,6],[4,18,7],[3,17,9],[2,17,11],[1,16,13]]],[3,101,100,[[13,16,1],[12,16,2],[9,18,3],[7,18,4],[5,19,5],[4,18,7],[3,19,8],[2,16,12],[1,16,13]]]],
    14:[[24,98,98,[[13,16,1],[10,17,2],[9,17,3],[8,17,4],[5,19,5],[4,17,8],[3,17,9],[2,17,10],[1,16,13]]],[18,88,88,[[13,16,2],[10,17,2],[8,17,3],[6,18,4],[4,18,6],[3,17,8],[2,17,10],[2,16,13]]]],
    15:[[18,98,108,[[11,17,2],[11,16,2],[7,19,3],[6,18,4],[4,19,5],[3,18,7],[3,17,10],[2,16,12],[1,16,13]]],[24,122,118,[[13,16,1],[13,16,2],[10,17,2],[8,18,3],[7,18,4],[6,17,6],[5,17,7],[3,19,7],[2,18,9],[2,16,12],[1,16,13]]]],
    16:[[42,116,116,[[11,17,1],[9,18,2],[9,17,3],[8,17,4],[6,18,5],[5,18,6],[4,17,8],[3,17,9],[2,18,9],[1,17,11]]]],
}





for r,seq in witnesses.items():
    a=word(r,seq)
    assert accept(a,10,r) and max(a)<=20*(3*r-1)
    E=sum(a)-10*r*len(a)
    assert E==-(r!=12)
    print('Separate t=10 control r N E',r,len(a),E)
