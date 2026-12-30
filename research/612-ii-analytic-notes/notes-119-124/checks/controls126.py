"""Independent word checks for CXIX. Exact integers, no external inputs."""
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





def money(r,x,a,u):
    T=2*r-1;h=r+4-x
    raw=121*T*a-8*(max(0,a-h)**2-a*a)+15*T*h-(32*T*(u-1) if h<=0 else 0)
    return min(T*(132*r+360*(9*r-x)), max(T*132*r,raw))
def check(r,A):
    n=len(A);d=27*r-9;T=2*r-1
    def a(i):return A[i%n]
    def u(i):return a(i-1)+a(i)+a(i+1)-d
    def P(i):return money(r,a(i),a(i+1),u(i))
    def bill(i,j):return 360*T*sum(a(l)-9*r for l in range(i+1,j+1))+P(j)-P(i)
    assert accept(A,9,r) and max(A)<=2*d
    w=sum(min(a(i+j) for j in range(4))>r-6 for i in range(n))
    for i in range(n):
        if 6*(max(a(i),a(i+3))-r-4)<=T:assert bill(i,i+3)>=0
    E=sum(A)-9*r*n
    assert bill(0,n)==360*T*E
    return w,E,bill
for k in (5,10,20,50,100,301):
    for q,R in [(15,26),(16,13)]:
        r=R*k; d=27*r-9;h=r-6;T=2*r-1;l=q-4;x=h+k*l;z=d+1-h-x
        A=[2*d,2*d,z,h]+[c for j in range(k) for c in (x-j*l,d+4-x-h,h+(j+1)*l)]+[h,z,2*d,2*d]
        W,E,bill=check(r,A)
        i,j=3,4+3*k
        out=bill(i,j);back=bill(j,i+len(A))
        assert out+back==360*T*E and E>0
        old=28*T*((q-19)*k-8)+40*(z-x)
        assert E==196*r-76+(-q-1)*k
        if q==15:assert old<0 and out>=0 and back>=0
        if q==16 and k>=20:
            assert out==(-72*k-950)*T+160*(288*k+10)<0
        print('r k q W E previous new return',r,k,q,W,E,old,out,back)
for r in (16,25,100,500):
    x=r+r//4;a=(27*r+4-x)//2
    A=[x,a,27*r+4-x-a]*11
    W,E,bill=check(r,A)
    assert W==33 and E==44 and x<=r+4+(2*r-1)//6
    print('all blank r period W E',r,len(A),W,E)
print('Contacts, broad turns, accounting and endpoints agree.')
