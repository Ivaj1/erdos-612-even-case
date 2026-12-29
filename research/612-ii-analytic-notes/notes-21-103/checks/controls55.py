"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))


def curve(r,x):
 slopes=(400,340,314,262,227,197,167,130,108,63,11,0)
 offsets=(0,1050,2870,7238,10913,15113,20513,28283,35213,50963,72803,78578)
 return min(140*m*x+h*r for m,h in zip(slopes,offsets))

def potential(r,A,B):
 if A<B:return -potential(r,B,A)
 i=min(max(20*A+100*B,26*A+73*B-27*r),20*A+60*B+40*r)
 hood=max(0,min(max(131947200*r-490875*i,116688000*r-374000*i),134719200*r-462000*i))
 hood=max(0,hood-2513280*r)
 h=21*r-32-2*(A+B)
 bank=max(0,21420000*h,23562000*h-3272500*r)
 shade=min(1122*max(0,curve(r,A)-curve(r,B)-1330*max(0,2*(A-B)-7*r)),hood)
 return min(157080000*(A-B)+(3*r-1)*shade,(r-4)*bank)
for r in (250,251,6000):
 assert contacts([7*r],7,r)
 print('Equality at',r,'with width',7*r)
r=1000
d=21*r-7
for p,q,w,x,z in [(1,11,1,100,100),(12,9,1,9250,750),(9,11,1,7100,800),(8,12,1,6560,400)]:
 L,R=z+p-q,x+w-q
 a=[L,x,d+q-x-z,z,R,d,d]
 assert contacts(a,7,r),a
 assert 2*max(x+L,z+R)<d
 assert [sum(a[i-1:i+2])-d for i in (1,2,3)]==[p,q,w]
 value=potential(r,R,z)-potential(r,x,L)
 required=471240000*(r*(p+q+w-21)+7-q)
 assert value<=required
 print('Contact word',a,'variation',value,'bound',required)

for r in [250,500,1000]:
 for p,q,w,x,z in [(7,12,1,4*r, r//4),(9,11,1,71*r//10,4*r//5),(8,12,1,6*r,r//3),(12,9,1,37*r//4,3*r//4)]:
    L=z+p-q; R=x+w-q;d=21*r-7
    a=[L,x,d+q-x-z,z,R,d,d]
    assert contacts(a,7,r),a
    assert 2*max(x+L,z+R)<d
    delta=potential(r,R,z)-potential(r,x,L)
    cost=471240000*(r*(p+q+w-21)+7-q)
    assert delta<=cost
    print(r,a,'step',p,q,w,'slack',cost-delta)
