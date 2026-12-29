"""Direct integer controls. No graph search, floats or certificate files."""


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



from fractions import Fraction as F
st=[(14,5),(15,5),(15,7),(16,7),(16,8),(16,9)]
def calc(r):
 D=14;cost=0
 out=[]
 for q,p in st:
    h=2*q-p-1;d=p*((2*q-27)*r+11-p-q)//(q-p)
    n=(d-D)//h
    D+=n*h;cost+=n*(q-9)
    out.append((q,p,n,D,cost))
 # 2(D6+3g)=r-11 (mod 13)
 g=(8*r-D)//3
 g-=(g-11*(r-11-2*D))%13
 a=(-g)%7;b=(g-6*a)//7
 assert min(a,b)>=0
 D+=3*g;cost+=g
 k=(27*r-11-2*D)//13
 assert 13*k+2*(D+1)==27*r-9
 return out,(a,b,D,k,cost),9*r-1-5*k-2*cost-6

def price(r,D):
    h=lambda b:max(0,2*D-b)-max(0,-2*D-b)
    return 140*D+21*h(3*r)+13*h(8*r)

def check(r,a):
    d=27*r-9;n=len(a)
    assert max(a)<=2*d and accept(a,9,r)
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    for i in range(n):
        L,x,y,z,R=[a[(i+j)%n] for j in range(5)]
        p,q,w=[u[(i+j)%n] for j in (1,2,3)]
        assert R==x+w-q and z==L+q-p
        if y>=6*r+2:assert p+3*q+w>=40
        if y>=10*r:assert 2*(p+w)+9*q>=118
        if y>=13*r:assert p+6*q+w>=78
        if y>=16*r:assert p+9*q+w>=116
        if 13*y>120*r+8:assert price(r,x-L)-price(r,R-z)<=728*(q-9)
        if z<=19*r and x<=2*d:
            J=lambda L,x:max(d*(x-2*r),L*x)
            assert J(L,x)<=J(z,R)+d*(q+13*p-26)
    # Padded excursion, with both boundary pairs in canonical order L,x
    lo=1;hi=n-3
    small=lambda i:3*(a[i]+a[i+1])<=25*r-50 and 10*(a[i]+a[i+1])<=81*r+109
    assert small(lo) and small(hi)
    D=lambda i:a[i+1]-a[i]
    E=lambda i,j:sum(a[i+1:j+1])-9*r*(j-i)
    last=lo;bal=0;bad=[]
    for i in range(lo+1,hi+1):
        if not small(i):continue
        g=728*E(last,i)-price(r,D(last))+price(r,D(i))
        if g<0:
            t=i-last;k=t//3
            assert 5824*t>max(12310*r+42224,13038*r-43784)
            assert 5824*k>[6530*r-17264,4346*r-16536,5802*r-23088][t%3]
            bad.append((t,g))
        bal+=g;last=i
    assert bal==728*E(lo,hi)-price(r,D(lo))+price(r,D(hi))
    return (D(lo),D(hi),E(lo,hi)),bad

def test(r):
    d=27*r-9
    def axis(p,q,D):
        j=2*q-p-1
        a=[2*d,1,D+1,d+p-D-2,q-p+1,D+2-q,2*d]
        for v,l,h in [(a,D,D-j),(a[::-1],j-D,-D)]:
            edge,bad=check(r,v)
            assert not bad and edge==(l,h,q-9)
    axis(1,15,14)
    out,(n,m,D,k,cost),margin=calc(r)
    cur=14;fee=6;number=1
    for q,p,num in [row[:3] for row in out]+[(15,11,n),(16,10,m)]:
        for i in range(num):
            cur+=2*q-p-1
            axis(p,q,cur)
            fee+=2*(q-9);number+=2
    assert cur==D and fee==6+2*cost
    B=D+1
    a=[2*d,B,1]
    for j in range(k):
        x=d-B-13*j
        a.extend([x,27*r+4-x,1])
    a.extend([B,2*d])
    edge,bad=check(r,a)
    assert edge==(-D,D,5*k+1-9*r) and bad
    assert 0<margin==-edge[2]-fee
    print('r',r,'short directed arcs',number,'link length',3*k+1,'D',D,
          'upper',fee,'lower',-edge[2],'contradiction margin',margin,
          'negative gaps for new price (length, scaled cost)',bad)
if __name__=='__main__':
    for r in (120,193,500,2000):test(r)
