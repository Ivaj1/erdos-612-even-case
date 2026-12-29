"""Independent checks on examples. No step of the proof uses these controls."""
def contacts(a,t,r):
 n=len(a);d=t*(3*r-1)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1:return False
 k=[(x-1)//p+1 for x,p in zip(a,u)]
 return max(k)<=2*r and all(x+sum(max(0,a[j%n]-(2*r-k[i])*u[j%n]) for j in (i-1,i+1))<=k[i]*p for i,(x,p) in enumerate(zip(a,u)))


from fractions import Fraction as Q
def curve(r,x):
    small = [Q(38,100),Q(278,1000),Q(241,1000),Q(3,17),Q(2,17),Q(1,16),Q(1,68)]
    large = [Q(1,3),Q(11,35),Q(29,105),Q(1,5),Q(1,7),Q(1,10),Q(1,16),Q(2,35)]
    knots=[Q(1,4),Q(1,2),Q(2,3),Q(4,3)]
    knots+=([2,Q(5,2),Q(10,3)] if r<=20 else [Q(8,5),2,Q(5,2),Q(8,3)])
    steps=small if r<=20 else large
    u=h=0
    for d,k in zip(steps,knots):
        next_u=min(x,k*(r-(Q(5,4) if k==Q(8,5) else 2)))
        h+=d*(next_u-u)
        u=next_u
    return h
def potential(r,A,B):
    if A<B:return -potential(r,B,A)
    H=Q(90*r-323,100)-Q(A+3*B,11) if r<=20 else Q(80*r-259,100)-Q(A+3*B,13)
    G=min(curve(r,A)-curve(r,B),max(0,H))
    return min(Q(A-B,3)+(r-Q(1,3))*G,Q(r-2,9)*max(0,9*r-10-A-B))
for r in (16,20,21,60,1000):
    assert contacts([6*r],6,r)
    print("Equality at",r,"with width",6*r)
for r,p,q,w,x,z in [(16,10,8,1,119,12),(16,5,11,1,55,7),(20,3,11,3,45,45),(64,6,10,1,240,40)]:
    d=18*r-6
    L,R=z+p-q,x+w-q
    a=[L,x,d+q-x-z,z,R,d,d]
    assert contacts(a,6,r),a
    assert 2*max(x+L,z+R)<d
    assert [sum(a[i-1:i+2])-d for i in (1,2,3)]==[p,q,w]
    value=potential(r,R,z)-potential(r,x,L)
    required=r*(p+q+w-18)+6-q
    assert value<=required
    assert (1837836000*value).denominator==1
    print("Contact word",a,"variation",value,"upper bound",required)
