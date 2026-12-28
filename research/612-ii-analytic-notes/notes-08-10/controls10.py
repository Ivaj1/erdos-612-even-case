"""Exact controls for the interior transfer and limitations. No search."""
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

assert control(16,10,rank16)[1]==-1
print("Historical period at t=10, r=16",len(rank16),sum(rank16)-16*10*len(rank16))
steps = [(13,14,1),(15,13,1),(13,14,1),(13,14,1),(11,15,1),(12,14,1),(10,15,2),
         (8,16,2),(7,16,3),(7,15,4),(6,15,5),(5,15,6),(4,15,7),(3,15,8),(2,16,8),
         (2,15,10),(1,14,12)]+[(1,14,13)]*5
def path(r,A,B):
 d=27*r-9
 E=0;bad=[];w0=0
 for i,(p,q,w) in enumerate(steps):
  L,x=B,A
  z=L+q-p;R=x+w-q
  y=d+q-x-z
  assert min(L,x,y,z,R)>0 and x+R>0
  assert x+L+9<14*r and x+L+max(x,L)<d
  assert R+z+9<14*r and R+z+max(R,z)<d
  assert q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w
  if i:assert p*L+w0*x<=2*r*w0*p
  k=(y+q-1)//q
  kh=(x+p-1)//p;kt=(z+w-1)//w
  overflow=[y+max(0,x-(2*r-k)*p)+max(0,z-(2*r-k)*w)-k*q,
           x+y-(2*r-kh)*q-kh*p,z+y-(2*r-kt)*q-kt*w]
  if max(overflow)>0:bad.append((i,p,q,w,overflow))
  E+=12*(r*(p+q+w-27)+9-q)
  A=R;B=z;w0=w
 assert (A,B,E)==(3,187,-1092)
 assert E+288+256==-548 and bad[0][0]==4
 print('pair path',A,B,E,bad)
path(16,186,3)

# A physical word. Positions are numbered from 0, starting at the small separator.
blocks=[[81,13,14,1],[16,12,14,1],[3,10,15,1],[2,9,16,1],[1,8,17,1],[2,8,18,1],[9,11,14,2],[1,8,16,2],[7,9,15,2],[4,8,16,2],[1,7,17,2],[10,8,15,3],[3,7,16,3],[11,7,15,4],[1,6,16,4],[4,6,15,5],[2,5,16,4],[4,6,15,5],[1,5,16,5]]
def witness():
 r=200;d=27*r-9;x=2690;L=12
 half=[L]
 for n,p,q,w in blocks:
  for _ in range(n):
   y=d+p-x-L
   L+=q-p
   half.extend((x,y,L))
   x-=q-w
 assert (x,L)==(616,602)
 half.extend((x,d+4-x-L))
 a=half+half[-2:0:-1]
 n=len(a)
 assert n==982 and a[:6]==[12,2690,2702,13,2677,2714]
 assert control(r,9,a)[1]==13
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 k=[(x+p-1)//p for x,p in zip(a,u)]
 assert all(k[i-1]+k[i]<=2*r for i in range(n))
 assert u[0]==1 and u[n//2]==18
 def mark(i):
  x=a[(i+1)%n];z=a[i]
  return x+z+9<14*r and x+z+max(x,z)<d
 assert [i for i in range(n) if mark(i)]==list(range(3,979,3))
 def step(j):
  p,q,w=u[j+1:j+4]
  return p+q+w-27,12*(r*(p+q+w-27)+9-q)
 neg=[j for j in range(3,978,3) if step(j)[0]<0]
 assert (neg[0],neg[-1])==(291,687)
 assert all(step(j)[0]<=0 for j in range(291,690,3))
 assert a[291:293]==[125,1429] and a[690:692]==[1429,125]
 def F(x):
  N=r-1
  return 4*max(0,x-8*N)-x-Q(475*N*N,15*N+4*x+8)
 def T(j):
  x=a[j+1];z=a[j]
  return 4*(x-z)+Q(3*r-1,4)*(F(x)-F(z))
 def half_edge(i,j):
  g=1-Q(a[i],r*u[i])
  return u[i]*g*g+Q(2*(a[i]+a[j])-d,r)*g
 def entering(j):
  return ((half_edge(j-2,j-1)+half_edge(j-1,j-2))/2+half_edge(j-1,j)+
          half_edge(j,j-1)+half_edge(j,j+1))*Q(6*r*r,r+1)
 def reserve(j):
  x=a[j+1];z=a[j]
  return max(0,11*r-12*z,r*min(2*(14*r-24-x-z),27*r-39-x-z-max(x,z)))
 def part(j,y):
  return sum(step(h)[1] for h in range(j,y,3))
 assert part(3,291)==part(690,978)==186240
 assert part(291,690)==-285972
 assert reserve(3)==2044
 assert entering(3)==Q(2001869,871)
 assert T(291)==-T(690)==Q(8911120359454,30420537)
 assert all(T(j+3)-T(j)<=step(j)[1] for j in range(3,978,3))
 assert 2*reserve(3)+part(3,978)==90596
 sides=2*(entering(3)+part(3,291)-T(291))
 gain=2*T(291)+part(291,690)
 assert sides+Q(69,100)*gain<0<sides+gain
 assert entering(3)+186240-4*(1429-125)-4*599*80==-Q(7279507,871)
 print('Exact mirror',n,sum(a)-9*r*n,'number of strict inner deficits',len(neg))
 print('Entrance, side, central profit, critical fraction',entering(3),sides/2,gain,-sides/gain)
witness()
