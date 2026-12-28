"""Independent arithmetic checks, with no search, external packages or network."""
import sys
sys.dont_write_bytecode=True
from fractions import Fraction as F
from controls10 import blocks,control

def widths(r,x,L,labels):
    d=27*r-9
    a=[L]
    for p,q,w in labels:
        y=d+p-x-L
        L+=q-p
        a.extend((x,y,L))
        x+=w-q
    return a,x

def check(a,r):
    n=len(a)
    d=27*r-9
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    assert min(u)>0 and min(a)>0
    assert all(a[i-1]*u[i]+a[i]*u[i-1]<=2*r*u[i-1]*u[i] for i in range(n))
    k=[-(-x//p) for x,p in zip(a,u)]
    assert max(k)<=2*r
    fails=[i for i in range(n) if a[i]+sum(max(0,a[h%len(a)]-(2*r-k[i])*u[h%len(a)])
                  for h in (i-1,i+1))>k[i]*u[i]]
    marks=[i for i in range(n) if a[i]+a[(i+1)%n]<14*r-9 and
           a[i]+a[(i+1)%n]+max(a[i],a[(i+1)%n])<d]
    assert sum(u)-9*n==3*(sum(a)-9*r*n)
    return u,k,fails,marks

def test_pair():
    r=16; d=423
    J=[(14,13,1)]*4+[(15,13,1),(13,14,1),(12,14,1),(10,15,2),(8,16,2),
       (7,16,3),(7,15,4),(6,15,5),(5,15,6),(4,15,7),(3,15,8),(2,16,8),
       (2,15,10),(1,14,12),(1,13,15)]+[(1,13,14)]*4+[(1,14,13)]
    a,x=widths(16,205,16,[(15,12,1)]+J+[(1,12,15)])
    assert x==16 and len(a)==79 and sum(a)-144*len(a)==1
    u,k,fails,marks=check(a,16)
    assert fails==[22,31,39,42,48,57]
    assert a[22:24]==[121,306] and u[22:24]==[12,14]
    assert marks==list(range(3,76,3))
    def half(i,j):
        g=1-F(a[i],r*u[i])
        return u[i]*g*g+F(2*(a[i]+a[j])-d,r)*g
    def pay(i):
        return (F(half(i,2*i)+half(2*i,i),2)+half(2*i,3*i)+half(3*i,2*i)+half(3*i,4*i))*F(6*r*r,r+1)
    assert (pay(1),pay(-1))==(F(1179,17),F(1192,17))
    total=sum(12*(r*(p+q+w-27)+9-q) for p,q,w in J)
    assert total==-324 and pay(1)+pay(-1)+total==-F(3137,17)
    assert sum(u[4:76])-72*9==6
    print("24-step path, pair-only word",len(a),"contact failures",fails,"assigned",pay(1)+pay(-1)+total)

def test_two():
    r=200; d=5391
    labels=[(p,q,w) for n,p,q,w in blocks for _ in range(n)]
    half,x=widths(r,2690,12,labels)
    assert (x,half[-1])==(616,602)
    half.extend((x,d+4-x-half[-1]))
    a=half+half[-2:0:-1]
    b=[3838,2696,1,2696,3838]+a[291:]+a[:692]
    assert len(b)==1388 and control(200,9,b)[1]==1563
    u,k,fails,marks=check(b,200)
    assert not fails and all(k[i-1]+k[i]<=400 for i in range(len(k)))
    assert marks==list(range(5,693,3))+list(range(699,1387,3))
    def excess(i,n):
        return sum(v-9 for v in (u+u)[i+1:i+1+n])
    ledger=[excess(5,687),excess(692,7),excess(699,687),excess(1386,7)]
    assert ledger==[-35,-6,-35,4765]
    assert [u[i%len(u)] for i in range(1387,1394)]==[1,1268,1144,2,1144,1268,1]
    assert [u[i] for i in range(693,700)]==[1,14,13,1,13,14,1]
    f=lambda x:-x-F(475*199**2,15*199+4*x+8)
    assert b[5:7]==[125,1429] and b[404:406]==[1429,125]
    assert b[987:989]==[125,1429] and b[1386:1388]==[1429,125]
    assert 2*(f(1429)-f(125))<16*245
    for i in (404,699):
        m=[excess(i+3*j,3) for j in range(96)]
        assert min(m)==0 and m.count(1)==80 and sum(m)==80
    G=2*200*min(28*200-48-2*1554,27*200-39-1554-1429)
    assert G>4*(599*391+2608)
    assert (-244+80)*2-8+392==56
    print("Two genuine components",len(b),"excess ledger",ledger,"mass surplus",sum(ledger)//3)
    print("Joint lower bound from endpoints and flanks",56)
test_pair()
test_two()
