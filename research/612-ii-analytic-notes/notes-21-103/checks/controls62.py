from fractions import Fraction as F
rs=[(3,4,12,84),(4,4,16,136),(5,3,12,142)]
def prm(r,a,b,K):
    W=48*r*(r+1)-12*r*r+4*(r+1)*a
    M=4*(r+1)*(b-a)-48
    O=12*(18*r-6);T=12*(2*r+1)+4*(r+1)*a;U=12*r*r;A=3*U
    B=-36*U+144*r+48*r*(r+1)-4*(r+1)*(K-a*(18*r-5))
    return W,M,O,T,U,A,B

def price(r,A,B):
    if B>A:return -price(r,B,A)
    if r==3:return min(F(A-B,6),F(3,2),max(0,F(21-A-3*B,3)))
    if r==4:return min(F(2*(A-B),3),2,max(0,F(34-A-4*B,3)))
    return min(F(5*(A-B),8),F(A-B,3)+F(14,33)*max(0,22-A-3*B),max(0,F(142-3*A-12*B,12)))
for row,k in zip(rs,[23,31,38]):
    r=row[0]; W,M,O,T,U,A,B=prm(*row)
    assert 144*(W-2*U)>=(72*r-M)**2
    print('r',r,'W M O T U A S k',W,M,O,T,U,A,B,k)
    for q in range(5,15):
        hi,lo=18*r+q-8,9*r-1
        kink=min(hi,max(lo,9*r+15-q))
        def val(y):
            return U*q*max(18-q,y-9*r+3)+A*q*q+B*q+(O-T*q)*y+min(0,(2*r*M-k*k)*q+(12*k-M-72*r)*y)
        m=min(map(val,[lo,kink,hi]))
        assert m+2*U*q>=0
        if m<0: print('  needs contact check',q,m)
r,q,w=3,9,1
e=F(1,r)
for x,y,z,p in [(22,34,1,10),(21,34,2,10),(20,35,2,11),(19,36,2,12)]:
    L=z+p-q;R=x+w-q
    assert x+y+z==18*r-6+q and R+z<9*r-3<=x+L
    assert q*x<=p*(2*r*q-y) and q*z<=w*(2*r*q-y)
    X=x*e;g=1-X/p;h=y*e/q-1;b=1-z*e/w;v=y*e-9+3*e
    J=p*g*g/2+(X+v)*(g-h)+(F(3*q,2)+2*w)*h*h-2*(v-w*e)*h+2*w*(1+e+h)*(b-h)
    V=7-F(R,3)-z
    assert V>=price(r,R,z)
    L0=p+q-18-(q-6)*e+(18-2*q-(q+6)*e)*h+4*w*(1+e)-(3+3*h+4*e)*z*e
    margin=J/(2*e*(1+e))-V
    assert margin>=0 and L0<4*e*(1+e)*V
    print('exact entry',x,y,z,p,'slack',margin)
r,p,q,w,x,y,z=4,4,11,4,13,51,13
L=z+p-q;R=x+w-q
assert x+y+z==18*r-6+q and x+L<9*r-3 and R+z<9*r-3
assert q*x<=p*(2*r*q-y) and q*z<=w*(2*r*q-y)
c=r*(p+q+w-18)+6-q
assert c-price(r,R,z)+price(r,x,L)==-1
k=(x+p-1)//p
assert x+y>k*p+(2*r-k)*q
print('pair-only step',L,x,y,z,R,'failed transfer',-1,'contact excess',x+y-k*p-(2*r-k)*q)
