"""Independent rational checks of the formulas, auxiliary to the Lean proof."""
from fractions import Fraction as Q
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
rates=[[108,277],[120,250],[140,223],[160,193],[200,182],[250,149],[300,125],[335,77],[400,61],[450,46],[500,20]]
def speed(x):
    for a,b in rates:
        if 100*x<=a:return b
    return 0
def value(x):
    n=0;v=0
    for a,b in rates:
        v+=b*max(0,min(a,100*x)-n)
        n=a
    return Q(v,100000)
def checkloss():
    count=0;mini={}
    for q in range(14,23):
        for p in range(2,25-q):
            for w in range(2,min(p,26-q-p)+1):
                d=q-p-w;j=27-q-p-w
                x=Q(p*(2*q-27),d);z=Q(w*(2*q-27),d)
                if z<1:continue
                count+=1
                margin=(q-w)*speed(x)+(q-p)*speed(z)-1000*j
                assert margin>=0
                if q in mini:
                    mini[q][0]+=1
                    mini[q][1]=min(mini[q][1],margin)
                else:mini[q]=[1,margin]
    assert count==73
    print("q -> number, minimum slope slack",mini)
def price(r,x,b):
    if b>x:return -price(r,b,x)
    I=x+min(4*b,3*b+2*r,2*b+5*r)
    Z=max(0,Q(94*r-5*I,90))
    F=r*(value(Q(x,r))-value(Q(b,r)))
    U=Q(27*r,2)-16-x-b
    V=max(0,min(max(U/12,(U-Q(3*r,50))/11),(U+max(0,Q(5*r,2)-2*b))/12))
    return min(Q(x-b,3)+(r-Q(1,3))*min(F,Z),(r-6)*V)
def test(r,W):
    d=27*r-9
    N=len(W)
    assert accept(W,9,r) and max(W)<=2*d
    def a(i):return W[i%N]
    def u(i):return a(i-1)+a(i)+a(i+1)-d
    def lit(i):return 2*(a(i)+a(i+1))<d
    bad=[];full=0
    narrow=0;boundary=0;wide=0
    def reserve(x,b):
        return Q(r-1,10)*max(0,Q(27*r,2)-16-x-b+max(0,Q(b,r)-2))
    for i in range(N):
        if lit(i):
            A=a(i+1);B=a(i)
            assert abs(price(r,A,B))<=(r-1)*max(0,Q(27*r,2)-16-A-B)/10
        if lit(i) and not lit(i+3):boundary+=reserve(a(i),a(i+1))+price(r,a(i+1),a(i))
        if lit(i+3) and not lit(i):boundary+=reserve(a(i+4),a(i+3))-price(r,a(i+4),a(i+3))
        if lit(i) and lit(i+3):
            full+=1
            p,q,w=u(i+1),u(i+2),u(i+3)
            gap=price(r,a(i+4),a(i+3))-price(r,a(i+1),a(i))-r*(p+q+w-27)-9+q
            if min(a(i),a(i+1),a(i+3),a(i+4))<=r-6:narrow-=gap
            else:wide-=gap
            if gap>0:
                assert min(a(i),a(i+1),a(i+3),a(i+4))<=r-6
                bad.append((i,p,q,w,str(gap)))
    E=sum(W)-9*r*N
    assert wide>=0 and boundary>=0
    assert boundary+narrow+wide <= (3*r-1)*E
    print('r, length, E, doubles, failed, boundary, narrow, wide',r,N,E,full,bad[:3],boundary,narrow,wide)
    return E,bad
checkloss()
for r in (320,500,2000):
    d=27*r-9
    E,bad=test(r,[9*r]*7);assert E==0 and not bad
    n=r-5
    E,bad=test(r,[2*d,2*d,n-2,12*n,14*(r+5),n,12*n-13,2*d,2*d])
    assert E>0 and bad and bad[0][1:4]==(12,14,1) and bad[0][-1]==str(Q(11*r-6,12))
    E,bad=test(r,[2*d,2*d,2*r-13,4*r,21*r+10,2*r-3,4*r-12,2*d,2*d])
    assert E>0 and not bad
for k in [25,80]:
    for q,cf in [(15,26),(16,13)]:
        r=cf*k; d=27*r-9;h=r-6;l=q-4;x=h+k*l;z=d+1-h-x
        A=[2*d,2*d,z,h]+[b for j in range(k) for b in (x-j*l,d+4-x-h,h+(j+1)*l)]+[h,z,2*d,2*d]
        E,bad=test(r,A);assert E==196*r-76-(q+1)*k>0
