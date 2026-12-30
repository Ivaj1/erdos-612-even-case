"""Independent integer controls for Note CXVIII. No data files required."""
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




def signal(r,arr):
    n=len(arr);D=r-6;U=28*(2*r-1);L=(2*r-8)//3
    assert accept(arr,9,r) and max(arr)<=2*(27*r-9)
    W=sum(min(arr[(i+j)%n] for j in range(4))>D for i in range(n))
    E=sum(arr)-9*r*n
    assert L*n<=3*U*E+60*U*W and n<=360*E+7200*W
    return n,W,E

def cliff(r,k):
    assert k>=3 and r>=26*k
    d=27*r-9; h=r-6;s=11;A=h+k*s;z=d+1-A-h
    return [2*d,2*d,z,h]+[a for j in range(k) for a in [A-j*s,d+15-A-h-s,h+(j+1)*s]]+[h,z,2*d,2*d]

for k in (3,4,9,20,41,100,201):
    r=26*k
    arr=cliff(r,k)
    n,W,E=signal(r,arr)
    d=27*r-9;D=r-6;U=28*(2*r-1)
    i=3;j=4+3*k
    def a(i):return arr[i%n]
    def val(i):
        h=r+4-a(i);x=a(i+1)
        return U*x+2*(x*x-max(x-h,0)**2)
    assert a(i)==a(j)==D and min(arr[i+1:j])>D and a(j+2)>D
    cost=3*U*sum(a(l)-9*r for l in range(i+1,j+1))
    bill=cost+val(j)-val(i)
    assert bill==U*(-4*k-8)+40*(24*r+10-22*k)
    assert bill<U*(-4*k+10)<0 and E>0
    print('Cliff k r n W E bill-denominator bill-numerator',k,r,n,W,E,3*U,bill)

for r,k in ((16,1),(16,4),(30,2),(100,3)):
    # There are 7200*k triples. In the first k raise the small layer.
    a=[x for j in range(7200*k) for x in (r-6+(j<k),13*r+5,13*r+6)]
    n,W,E=signal(r,a)
    assert W==3*k-1 and n==21600*k and 7200*W<=n and E==36000*k+k
    print('Sparse r k n W E',r,k,n,W,E)
for r in (16,17,24,49,100):
    for n in (1,2,3,5):
        assert signal(r,[9*r]*n)==(n,n,0)
print('Contact, deficit, density and equality controls passed.')
