"""Independent exact controls for note LXXXVI. Python 3 standard library."""
from fractions import Fraction as Q
def components(r,A,B,new):
    N=r-1
    assert 1<=B<=A
    I=min(max(20*A+100*B,26*A+73*B-27*N),20*A+60*B+40*N,20*A+80*B+20*N)
    roof=max(0,min(13823040*N,141862875*N-490875*I),min(max((129551730 if new else 129394650)*N-490875*I,114219600*N-374000*I),131485200*N-462000*I))
    H=75*r-98+(77 if new else 0)-7*(A+B)
    wall=(r-3)*max(0,6120000*H,6732000*H-4284000*(r-(4 if new else 14)))
    wing=max(0,157080000*(A-B)+(3*r-1)*(8267368*(21*r-(97 if new else 102)-2*A-B)+(826736*max(0,21*r-6-2*A-22*B) if new==1 else 0)))
    def F(x):
        return min(h*x+g*N for h,g in [(56000,0),(47600,1050),(43960,2870),(36680,7238),(31780,10913),(27580,15113),(23380,20513),(18200,28283),(15120,35213),(8820,50963),(1540,72803),(0,78578)])
    shade=min(max(0,F(A)-F(B)-1330*max(0,2*(A-B)-7*N))*1122,roof)
    face=157080000*(A-B)+(3*r-1)*shade
    return tuple(Q(v,471240000) for v in (face,wall,wing))
def price(r,A,B,new):
    return min(components(r,A,B,new)) if A>=B else -price(r,B,A,new)
def detail(r,x,L,p,q,w):
    R,z=x-q+w,L+q-p
    y=21*r-7+q-x-z
    assert min(x,L,y,R,z)>0 and max(2*x+L,x+2*L,2*R+z,R+2*z)<=21*r-7
    assert 7*max(x+L,R+z)<=75*r+77
    assert q*x<=p*(2*r*q-y) and q*z<=w*(2*r*q-y)
    c=r*(p+q+w-21)+7-q
    change=[price(r,R,z,t)-price(r,x,L,t)for t in [False,True]]
    assert change[1]<=c
    print((r,x,L,p,q,w),(y,R,z),c,*change)
    return change

def word(r,x,L,p,q,w):
    d=21*r-7
    a=[L,x,d+p-x-L,L+q-p,x+w-q,d,d,d]
    n=len(a)
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    j=[(v+h-1)//h for v,h in zip(a,u)]
    assert min(u)>0 and max(j)<=2*r and min(a)>0 and max(a)<=2*d
    assert u[1:4]==[p,q,w]
    for i in range(n):
        assert a[i]+sum(max(0,a[k]-(2*r-j[i])*u[k]) for k in (i-1,(i+1)%n))<=j[i]*u[i]
    print('period',a,'excess',u,'counts',j)
    return detail(r,x,L,p,q,w)

assert word(80,675,72,9,11,1)==[Q(32093,960),-4]
assert word(65,384,1,8,12,1)==[Q(292634593,7363125),Q(-497,80)]
v=price(65,373,5,2)-price(65,384,1,2)
assert v==Q(6043643411,235620000)>0
print("no correction",v)
