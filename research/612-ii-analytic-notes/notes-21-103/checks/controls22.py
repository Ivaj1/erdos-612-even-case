"""Integer / rational controls for note XXI. No searching. Python 3 without -O."""
from fractions import Fraction as Q
R=1000000
d=27*R-9
H=740000
hiN=[32964,297780,23784,38421,25468,14693,82575,19980,11955,97899,28511,583,17614,1193,12703,23530,8385,25154,15243,12617,31684,5839,6963]
big=[(15, 12, 1), (14, 13, 1), (11, 15, 1), (14, 13, 1), (12, 14, 1), (14, 13, 1), (12, 14, 1), (11, 15, 1), (10, 15, 2), (11, 14, 2), (9, 15, 2), (8, 16, 2), (7, 16, 2), (8, 15, 3), (6, 17, 2), (8, 15, 3), (7, 15, 3), (6, 16, 3), (5, 17, 3), (6, 15, 4), (5, 16, 4), (4, 17, 4), (5, 15, 5)]
r=R
def price(x,z):
    flat=lambda x,z:1708*(27*r-9-2*x-z)
    sc=3050*(14*r-9-x-z)
    stage=min(3050*(r+56),3050*(2*r+15),sc,flat(x,z),flat(z,x))
    curve=min(sc,flat(x,z),50*(579*r-428-28*x-182*z))+305*max(0,27*r-9-2*x-26*z)
    return Q(max(0,stage-224175,curve-234850),42700)

r=R


def at_most(a,u,b,v):
    assert -(-a//u)-(-b//v)<=2*R

def series(pattern,counts):
    x,b=(d+1-H)//2,H
    c=1
    assert len(pattern)==len(counts)
    # Start, end and one-step-back values suffice by affinity.
    for i,((p,q,w),n) in enumerate(zip(pattern,counts)):
        assert min(p,q,w,n)>0
        at_most(x,p,b,c)
        for h in set([0,n-1]):
            X=x-h*(q-w); B=b+h*(q-p)
            y=d+p-X-B; z=B+q-p; A=X+w-q
            assert 0<B<=X<=2*d and 0<z<=A<=2*d and 0<y<=2*d
            assert X+B<=14*R-10 and A+z<=14*R-10
            assert 2*X+B<d or (i==0 and h==0 and 2*X+B==d+1)
            assert 2*A+z<d
            assert q*(X+p-1)+p*y<=2*R*p*q
            assert q*(z+w-1)+w*y<=2*R*w*q
        if n>1:
            for h in [1,n-1]:
                # Cross-contact inside one repeated series, sufficient inequality.
                X=x-h*(q-w); B=b+h*(q-p)
                assert w*(X+p-1)+p*B<=2*R*p*w
        x,b=x-n*(q-w),b+n*(q-p)
        c=w
    assert x==b
    at_most(x,c,x,c)  # reflected middle

def newfee(x,b):
 U=Q(d-2*x-b,25)
 V=Q(14*R-9-x-b,13)
 T=Q(41*R-27-3*x-2*b,39)
 W=Q(542*R-26*x-169*b,793)-1+Q(5*max(0,13*b-x-R-8),1037)
 return max(price(x,b),min(U,V,T,Q(d-x-2*b,25),W)-Q(21,4))
def change(m):
 p=big[:9]+[(12,14,2)]+big[9:]
 N=hiN[:9]+[33*m,hiN[9]-46*m,hiN[10]+12*m]+hiN[11:]
 return p,N
def ramp(N,v):
    h=min(3*N//4,max(0,N-65))
    return min(24*v,20*v+3*N,min(38*N,max(0,48*N-650)))+10*min(h,max(0,v-6*N+h))

def score(pattern,counts):
    # The two directions are joined by reflection as in note XX.
    series(pattern,counts)
    x,b=(d+1-H)//2,H
    quiet=0
    for i,((p,q,w),n) in enumerate(zip(pattern,counts)):
        m=p+q+w-27
        if m<0:break
        x-=(q-w)*n
        b+=(q-p)*n
        quiet+=m*n
    assert all(sum(t)<27 for t in pattern[i:])
    loss=sum((27-sum(t))*v for t,v in zip(pattern[i:],counts[i:]))
    E=Q(2*(quiet-loss)-8,3)
    assert E.denominator==1 and E>0
    target=2*(x-b)
    def rounded(pay):return target-3*((target-2*pay)//3)-2*loss
    old=rounded(price(x,b));new=rounded(newfee(x,b))
    acc=2*(ramp(R-1,x)-ramp(R-1,b))-240*loss
    print('period',6*sum(counts)+1,'E',int(E),'red face',x,b,'loss',2*loss)
    print('old, new rounded, exact new before rounding, 120 J + price change')
    print(old,new,2*(newfee(x,b)-loss),acc)
    return int(E),old,new,acc

def physical(rank,x,b,steps):
    D=27*rank-9
    a=[b];old=x,b
    for p,q,w in steps:
        Z=b+q-p
        R=x+w-q
        for A,B in ((x,b),(R,Z)):
            assert A+B+9<14*rank and A+B+max(A,B)<D
        a.extend([x,D+p-x-b,Z])
        x,b=R,Z
    a.extend([x,D,D])
    N=len(a)
    assert min(a)>0 and max(a)<=2*D
    u=[a[i-1]+a[i]+a[(i+1)%N]-D for i in range(N)]
    assert min(u)>0
    assert u[1:-3]==[k for st in steps for k in st]
    c=[-(-v//p) for v,p in zip(a,u)]
    assert max(c)<=2*rank
    for i in range(N):
        assert a[i]+sum(max(0,a[j]-(2*rank-c[i])*u[j]) for j in (i-1,(i+1)%N))<=c[i]*u[i]
    def face(x,b):return 8*x+52*b-max(0,4*x+20*b-57*rank)
    J=sum(map(sum,steps))-27*len(steps)
    out=face(*old)-face(x,b)-148*J
    print('test period',N,'J',J,'excess over shear',out)
    return out

if __name__=='__main__':
    assert __debug__
    t=score(big,hiN)
    x=(d+1-H)//2
    def jump(X,B,Y,C):
        q=18+max(0,X-Y,C-B)
        return q+B-C,q,q+Y-X
    add=[jump(x,H,10400000,H),(12,14,1),
         jump(9880000,820000,9800000,640000),(12,14,1),
         jump(9280000,720000,x-11,H-3)]
    u=score(add+big,[1,40000,1,40000,1,hiN[0]-1]+hiN[1:])
    v=score(*change(1000))
    assert t[1]<0<t[2] and u[1:]==t[1:] and v[2]<0
    assert physical(1000,8000,500,[(12,14,1),(14,13,1),(14,13,1)])==0
    assert physical(205,1100,97,[(11,14,1)])==96
