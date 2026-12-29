"""Independent rational checks for the inequalities of LVII."""
from fractions import Fraction as Q

for t,C in ((7,10),(8,12),(9,Q(27,2))):
    d=[]
    for q in range(6,(3*t+1)//2):
        m0=1-Q(max(0,q-t),16)
        a=3*t-2*q-Q(q+t-4,16)
        h0=(Q(3*t,2)-Q(t-3,32))/q-1
        lower=m0+a*(h0 if a>=0 else 1)
        need=Q(2,5)*(3*t+1-q-C)
        assert lower>=need and lower>=0
        d.append((lower-need,q))
    print("T",t,"least spare in 2J at low q",min(d))

# For q>=15, the scale in the argument of F can exceed r-1.
# The column with such a bound uses r >= 150.
def slope(s):
    ends=(Q(1,8),Q(1,2),Q(3,5),Q(3,4),1,Q(9,7),Q(3,2),Q(9,4),Q(5,2),3,Q(15,4),100)
    return next(Q(b,1000) for a,b in zip(ends,(400,340,314,262,227,197,167,130,108,63,11,0)) if s<=a)

pairs=0
for q in range(11,19):
    for p in range(1,20-q):
        for w in range(1,21-p-q):
            k=21-p-q-w
            e=2*q-21
            cap=Q(e+Q(max(0,e+7-q),149),e+k)
            assert (q-w)*slope(p*cap)+(q-p)*slope(w*cap)>=k
            pairs+=1
print("Red slope sums for",pairs,"ordered triples agree")

def F(r,A):
    n=r-1
    return min(Q(a*A+b*n,140000) for a,b in (
        (56000,0),(47600,1050),(43960,2870),(36680,7238),
        (31780,10913),(27580,15113),(23380,20513),(18200,28283),
        (15120,35213),(8820,50963),(1540,72803),(0,78578)))
def P(r,A,B):
    if B>A: return -P(r,B,A)
    n=r-1
    D=A-B
    I=min(max(A+5*B,Q(26*A+73*B-27*n,20)),A+3*B+2*n,A+4*B+n)
    G=max(0,min(max((Q(1318,100)*n-I)/16,(Q(1527,100)*n-I)/21),(Q(1423,100)*n-I)/17))
    Z=min(max(0,F(r,A)-F(r,B)-Q(19,1000)*max(0,D-Q(7*n,2))),G)
    H=Q(21*r-23,2)-A-B
    bank=max(0,H/11,H/10-Q(3*r-40,440))
    return min(Q(D,3)+(r-Q(1,3))*Z,(r-3)*bank)

# Samples include the position where a fourth upper bound on I matters.
for r in (150,151,200,500,1000,5000):
    count=0
    for p,q,w in ((12,9,1),(11,9,2),(9,11,1),(8,12,1),(7,12,1),(6,13,1),(3,11,2)):
        u=(2*q-21)*r+7-q
        for L in (1,r//3,r//2,3*r//4,r,3*r//2,2*r,3*r):
            z=L+q-p
            if q>p:
                x=p*(z+u)//(q-p)
            else:
                x=min((21*r-8)//2-L,(21*r-8)//2-z+q-w)
            y=21*r-7+q-z-x
            R=x+w-q
            if min(L,x,y,z,R)<=0 or 2*max(x+L,R+z)>=21*r-7:continue
            if q*x+p*y>2*r*p*q or q*z+w*y>2*r*w*q:continue
            count+=1
            assert P(r,R,z)-P(r,x,L)<=r*(p+q+w-21)+7-q
            assert P(r,L,x)==-P(r,x,L)
    assert count>0
    print('Rank',r,'rational sample transfers',count)
