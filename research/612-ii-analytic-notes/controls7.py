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
print("n, width excess, sum(b), strict sum, weak count, weak sum, omitted reserve")
w10=control(16,10,rank16)
assert w10==(79,-1,47,234,10,234,187)
print("10,16",w10)
for r in (16,699,700):
    d=27*r-9
    w=control(r,9,[2*d,1,12,d-8,12,1])
    assert w[1]==d and w[4:6]==(1,r+7)
    print("Six",r,w)

# Direct reconstruction from the fifth note, examples6.py, t=9 and r=500.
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
    return control(r,9,seq)
r=500
runs=[(13,14,1,240),(10,15,1,11),(9,16,1,6),(8,17,1,3),(11,14,2,23),
      (8,16,2,1),(9,15,2,24),(8,16,2,10),(8,15,3,28),(7,16,3,4),
      (7,15,4,4),(6,16,3,5),(7,15,4,9),(5,17,3,4),(7,15,4,5),
      (6,16,4,1),(6,15,5,8),(5,16,4,8),(6,15,5,10),(4,17,4,2),(8,14,7,1)]
blocks=[(p,q,w) for p,q,w,n in runs for _ in range(n)]
w500=word(r,6663,50,blocks)
assert w500==(2446,40526,-60748474,164052,776,-55728,60692746)
print("9,500",w500)

def extremal(r,t,branch):
    F=(3*t-1)//2
    G=(4*t)//3
    d=t*(3*r-1)
    if branch=="F":
        q=F
        p=q+1
        x=(r+1)*p
        z=d-r-1-(2*r-1)*q
        w=z
        target=1
        S=d-(r-2)*F+1
    else:
        q=G
        p=1
        w=3*t-q-1
        x=r+1
        z=r*w+2*q-t-1
        target=q-t
        S=d-(r-1)*G+1
    y=(r-1)*q
    L=z+p-q
    R=x+w-q
    a=[2*d,L,x,y,z,R,2*d]
    assert min(a)>0
    assert [L+x+y-d,x+y+z-d,y+z+R-d]==[p,q,w]
    assert S==x+L and x>r*p and y<r*q
    assert x-r*p+y-r*q+max(0,z-r*w)==target>0
    if branch=="F":
        assert x-r*p+y-r*q==1
    values=control(r,t,a)
    assert values[1]>0
    return S

for t,r in ((9,8),(9,14),(9,16),(9,699),(10,10),(10,12),(10,15),(10,16),(11,8),(11,9),(11,15)):
    sf,sg=[extremal(r,t,branch) for branch in ("F","G")]
    assert min(sf,sg)==1+{9:min(14*r+17,15*r+3),10:min(16*r+18,17*r+3),11:min(17*r+21,19*r+3)}[t]
    print("Sharpness",t,r,sf,sg)
