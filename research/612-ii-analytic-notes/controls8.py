"""Exact controls for the signed sum and for the oriented cuts. No search."""
def control(r,t,a):
    n=len(a)
    d=t*(3*r-1)
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    assert min(u)>0 and min(a)>0 and max(a)<=2*d
    k=[(v+s-1)//s for v,s in zip(a,u)]
    assert max(k)<=2*r
    for i in range(n):
        assert a[i]+sum(max(0,a[j]-(2*r-k[i])*u[j]) for j in (i-1,(i+1)%n))<=k[i]*u[i]
    b=[v-r*s for v,s in zip(a,u)]
    peaks=[i for i in range(n) if b[i]>0 and u[i]>=u[i-1]+u[(i+1)%n]]
    assert len({(i+j)%n for i in peaks for j in (-1,0,1)})==3*len(peaks)
    strict=[i for i in peaks if u[i]>u[i-1]+u[(i+1)%n]]
    strict_sum=sum(sum(b[(i+j)%n] for j in (-1,0,1)) for i in strict)
    payouts=[sum(b[(i+j)%n] for j in (-1,0,1)) for i in peaks]
    excess=sum(a)-r*t*n
    assert sum(b)==-(3*r-1)*excess<=sum(payouts)<=strict_sum
    return (n,excess,sum(b),strict_sum,len(peaks),sum(payouts),sum(payouts)-sum(b))

# From Ivaj, check_612_arcs.py, rank 16. One copy of the earlier period.
rank16=[
        5, 219, 261, 5, 205, 275, 5, 191, 289, 5, 177, 303, 5, 163, 317, 5,
        149, 331, 5, 135, 345, 5, 121, 355, 11, 105, 363, 20, 89, 370, 28, 75,
        375, 37, 62, 377, 49, 49, 377, 62, 37, 375, 75, 28, 370, 89, 20, 363,
        105, 11, 355, 121, 5, 345, 135, 5, 331, 149, 5, 317, 163, 5, 303, 177,
        5, 289, 191, 5, 275, 205, 5, 261, 219, 5, 247, 233, 5, 233, 247,
    ]


from fractions import Fraction as Q
def report(a,r,t=9,detail=0):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 b=[x-r*y for x,y in zip(a,u)]
 h=[Q(max(0,b[i]),u[i]) for i in range(n)]
 mark=[b[i]>0 and u[i-1]+u[(i+1)%n]<=u[i] for i in range(n)]
 P=sum(b[i-1]+b[i]+b[(i+1)%n] for i in range(n) if mark[i])
 W=0
 credits=[0]*n
 for i in range(n):
  j=(i+1)%n
  if b[i]>=0 or mark[i-1] or mark[j]: continue
  v=min((u[i]-Q(1,2))*z+u[i-1]*max(0,h[i-1]-z)+u[j]*max(0,h[j]-z) for z in (0,h[i-1],h[j]))
  assert -b[i]-v >= -Q(b[i],2*u[i])
  credits[i]=-b[i]-v
  W+=credits[i]
  if detail:print(i,'a',a[i],'u',u[i],'b',b[i],'pay',round(float(v),2),'res',round(float(-b[i]-v),2))
 # Globally indexed split, including possible chains through index zero.
 D=[2*u[(i+1)%n] if b[(i+1)%n]>0 and not mark[(i+1)%n] else 0 for i in range(n)]
 R=[2*u[i]-1 if b[i]<0 and not mark[i-1] and not mark[(i+1)%n] else 0 for i in range(n)]
 e=[x-y for x,y in zip(D,R)]
 C=[max(0,e[(i-2)%n],e[(i-2)%n]+e[(i-4)%n]) for i in range(n)]
 exact=0
 for i in range(n):
  z=C[(i+2)%n]
  assert z==max(0,C[i]+e[i]) and C[i]<=R[i] and z<=D[i]
  sent=Q(C[i],2)*h[i-1]+Q(D[i]-z,2)*h[(i+1)%n]
  credit=(-b[i] if R[i] else 0)-sent
  assert credit>=credits[i]
  exact+=credit
 assert sum(b)==P-exact<=P-W
 return (sum(b),P,W,P-W,P-W-sum(b))

print("sum(b), selected sum, credit, bound, uncollected balance")
control(16,10,rank16)
print(report(rank16,16,10))
for r in (16,699,700):
 d=27*r-9
 a=[2*d,1,12,d-8,12,1]
 control(r,9,a)
 t=report(a,r)
 assert t[0]==-(3*r-1)*d and t[1]==r+7 and t[0]==t[3]
 print("six",r,t)
 a=[2*d,7,14,27*r-23,14,8,2*d]
 control(r,9,a)
 u=[a[i-1]+a[i]+a[(i+1)%7]-d for i in range(7)]
 assert u[2:5]==[7,14,8] and a[3]>14*r
 print("sharp",r,u[2:5],report(a,r))
# Construction from the fifth note, with both end contacts.
def word(r,x,L,blocks):
    d=27*r-9
    labels=blocks+[(w,q,p) for p,q,w in blocks[::-1]]
    seq=[2*d,L];xi=x;li=L
    for p,q,w in labels:
        z=L+q-p;R=x+w-q;y=d+q-x-z
        assert min(x,y,z,R,L)>0 and max(x,L)+x+L<d and x+L+9<14*r and R+z+max(R,z)<d and R+z+9<14*r
        assert R-z<x-L and q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w
        seq.extend([x,y,z])
        x,L=R,z
    assert (x,L)==(li,xi)
    seq.extend([x,2*d])
    n=len(seq)
    u=[seq[i-1]+seq[i]+seq[(i+1)%n]-d for i in range(n)]
    assert min(u)>0 and max(seq)<=2*d
    assert u[2:-2]==[e for lab in labels for e in lab]
    for i,A in enumerate(seq):
        k=(A+u[i]-1)//u[i]
        assert k<=2*r and A+sum(max(0,seq[j]-(2*r-k)*u[j]) for j in (i-1,(i+1)%n))<=k*u[i]
    control(r,9,seq)
    return report(seq,r)
r=500
runs=[(13,14,1,240),(10,15,1,11),(9,16,1,6),(8,17,1,3),(11,14,2,23),
      (8,16,2,1),(9,15,2,24),(8,16,2,10),(8,15,3,28),(7,16,3,4),
      (7,15,4,4),(6,16,3,5),(7,15,4,9),(5,17,3,4),(7,15,4,5),
      (6,16,4,1),(6,15,5,8),(5,16,4,8),(6,15,5,10),(4,17,4,2),(8,14,7,1)]
blocks=[(p,q,w) for p,q,w,n in runs for _ in range(n)]
print(word(r,6663,50,blocks))


def adverse(r):
 d=27*r-9
 k=(15*r+16)//13
 b=13*k-15*r+9
 B=6*r-b//2
 C=6*r-(b-b//2)
 assert 13<=b<=25 and 6*r-13<=C<=B<=6*r
 def flank(v):return [2*d,v-15,8,27*r-1-v,v]
 a=flank(B)+[1]
 for j in range(k):
  X=27*r-9-B-13*j
  a+=[X,27*r+4-X,1]
 a+=flank(C)[::-1]
 u=[a[i-1]+a[i]+a[(i+1)%len(a)]-d for i in range(len(a))]
 assert u[2:5]==[1,16,9] and u[-5:-2]==[9,16,1]
 assert u[5:-5]==[1,14,14]*k+[1]
 E=sum(a[5:-5])-len(a[5:-5])*9*r
 assert E==5*k+1-9*r and 26*E+7*(B+C-2)==-78+3*b<0
 small=[2*d,1,14,27*r-21,14,1,2*d]
 assert report(a,r)[3]<=0
 assert report(small,r)[3]<=0
 return control(r,9,a),E,26*E+7*(B+C-2),control(r,9,small)

for r in (16,17,31,700):
 print("exterior",r,adverse(r))
