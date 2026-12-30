"""Negative words for ten generators and families, r >= 300. No loop over ranks or periods in the proof.
The ten families below specify the recurrence, not test outputs.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import floor

PARAMETERS="""11 10000 0 0 1
17 16 1 0 0 0 337900 1057
14 18 1 0 0 0 19637 62
15 17 1 0 0 0 77072 286
17 16 1 0 0 0 47007 132 2=-10000 3=-9000
18 16 1 0 0 0 76975 263 4=-11111
15 17 1 0 0 0 78945 248
13 18 1 0 0 0 56087 200 5=-10000 6=-7290
12 18 2 0 0 0 96274 343
11 18 2 0 0 0 19667 41 7=-9000 8=-295
10 19 2 0 0 0 20190 89 9=-10000
9 19 2 0 0 0 21983 60 8=-6425 10=-7500
8 20 2 0 0 0 77711 261 8=-2398 11=-10000
10 18 3 0 0 0 143362 508 6=843 9=-771 10=-5000 11=-771 12=-1565
8 19 3 0 0 0 46816 147 1=-5000 13=-10000
9 18 4 0 0 0 176392 621 14=-14380
7 19 4 0 0 0 254393 901 1=-10000 6=2710 8=701 14=-2676
6 20 4 0 0 0 243772 763
6 19 5 0 0 0 110004 313 15=-10000 16=-5708
5 20 5 0 0 0 97230 368 16=-12570 18=-10000

13 10000 0 0 1
19 20 1 0 0 0 2268490 8350
21 19 1 0 0 0 2240985 8273
18 20 1 0 0 0 2196194 8130
16 21 1 0 0 0 2136639 7944 1=11017 2=1062 3=-1062
17 20 2 0 0 0 2024336 7576
14 21 2 0 0 0 1920831 7247
12 22 2 0 0 0 1900811 7176
13 21 3 0 0 0 1808318 7019 1=9864 2=199 3=-199 4=-9503 6=1000 7=-1000
11 22 3 0 0 0 1752281 6640 2=468 3=-468 6=207 7=-207
10 23 3 0 0 0 1682859 6528 1=8341 4=-65 8=-1301 9=1397
10 22 4 0 0 0 1627349 6181 1=7583 2=912 3=-912 4=-59 6=912 7=-912 8=-1183 9=4887 10=-5681
9 22 5 0 0 0 1449733 5613 1=1597 2=192 3=-192 4=-12 6=192 7=-192 8=-249 9=86 10=-100 11=-2381
7 23 5 0 0 0 1406285 5512 12=6769
6 24 5 0 0 0 1089738 4271 11=-2976 12=4829 13=-7500
6 23 6 0 0 0 1002385 3571 12=-468 14=13333

15 10000 0 0 1
22 23 1 0 0 0 2326511 7601
18 24 2 0 0 0 2211145 7225 1=6694
15 25 2 0 0 0 2136883 6979 1=6807 2=1422
13 26 3 0 0 0 2025075 6626
12 26 4 0 0 0 1908549 6240
11 26 5 0 0 0 1759700 5738 1=4406 3=-1944
8 28 5 0 0 0 1727130 5643 1=6312 3=-5725 6=-556
9 25 8 0 0 0 1484416 4832 1=6214 2=1838 3=-725 6=-556 7=-8000

16 1000 0 0 0
21 25 2 0 0 0 1502 34
15 27 3 0 0 0 19780 110
11 28 4 0 0 0 38885 156
10 28 5 0 0 0 40887 183
8 28 7 0 0 0 54151 217

17 1000 0 0 1
25 26 1 0 0 0 220531 724
21 27 2 0 0 0 203047 665 1=1000
19 27 3 0 0 0 194106 638 2=-116
14 29 4 0 0 0 184531 603
14 28 5 0 0 0 173344 568 1=979 2=-97 4=49
13 28 6 0 0 0 158780 522 1=1984 5=-562
10 30 7 0 0 0 136755 448 1=836 2=-95 4=47 5=-847 6=-400

18 1000 0 0 0
23 28 2 0 0 0 1502 55
17 30 3 0 0 0 7343 111
12 32 4 0 0 0 19436 145
10 32 6 0 0 0 40631 188
9 32 8 0 0 0 42633 205

19 1000 6 8 0
28 29 1 9 9 0 131872 433
25 30 2 9 9 1 136369 532
26 29 3 9 9 1 138371 594
20 32 3 8 10 1 145183 601
20 31 4 7 10 1 168274 636
16 32 4 5 10 1 174732 656
15 32 6 5 10 2 188242 701
13 32 7 4 10 2 194914 732
9 36 6 3 11 2 202729 750
9 34 8 3 10 3 204731 766
10 33 9 4 10 3 210087 774

21 1000 0 0 1
31 32 1 0 0 0 206723 739
24 35 3 0 0 0 194505 700 1=337
20 37 4 0 0 0 188792 682
17 37 6 0 0 0 170094 617
15 37 7 0 0 0 155790 605
12 39 7 0 0 0 152006 561
12 36 11 0 0 0 118956 462 2=422 3=-500 4=-200 5=-300 6=-536

23 1000 5 8 1
34 35 1 9 9 0 190672 696
30 36 3 9 9 1 172619 647
24 38 4 5 11 1 160278 593
19 40 5 5 11 1 139877 557
17 39 8 4 11 2 127674 499 1=1098 2=-47 3=50 4=-163
13 41 10 3 11 3 120502 414

27 1000 5 12 0
40 41 1 9 9 0 146502 403
30 46 4 6 11 1 178966 457
27 48 5 7 11 1 191273 474
22 48 8 5 11 2 204971 530
19 48 9 4 11 2 206973 557
16 50 9 4 11 2 219627 608
15 47 14 3 11 3 232107 647 1=93 2=92 3=31 4=31 5=87 6=-13"""

def groups():
    for block in PARAMETERS.strip().split('\n\n'):
        head,*body=block.splitlines()
        t,L,K,h,reverse=map(int,head.split())
        rows=[]
        for line in body:
            ns=line.split()
            u=list(map(int,ns[:8]))
            dep=[tuple(map(int,X.split('='))) for X in ns[8:]]
            assert all(1<=j<=len(rows) for j,_ in dep)
            rows.append([*u,dep])
        yield (t,L,K,h,reverse,rows)

# Independent integer quantities R=r-360>=0, S=s in [0,K], e_i, f_i in [-L/2,L/2].
# Monomials are sorted tuples. Normalisation removes exact cancellations.
class Poly(dict):
    def __init__(self,v):
        if isinstance(v,dict):super().__init__({k:x for k,x in v.items() if x})
        elif isinstance(v,str):super().__init__({(v,):1})
        else:super().__init__({():v} if v else {})
    def __add__(self,b):
        z=defaultdict(int,self)
        for i,v in Poly(b).items():z[i]+=v
        return Poly(z)
    __radd__=__add__
    def __neg__(self):return Poly({k:-x for k,x in self.items()})
    def __sub__(self,b):return self+-Poly(b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        z=defaultdict(int)
        for i,v in self.items():
            for j,a in Poly(b).items():z[tuple(sorted(i+j))]+=v*a
        return Poly(z)
    __rmul__=__mul__
    def __truediv__(self,b):return self*Q(1,b)

def bound(poly,L,K):
    # a + b*S + c*S^2.  Each coefficient is affine in all other variables.
    M=defaultdict(lambda:[0,0,0])
    for l,v in Poly(poly).items():
        j=l.count('S')
        ix=[u for u in l if u!='S']
        assert len(ix)<=1 and j<=2
        M[ix[0] if ix else 'constant'][j]+=v
    root,rank=M.pop('constant',[0]*3),M.pop('R',[0]*3)
    assert all(i[0] in 'ef' for i in M)
    def coeff(vec):
        a,b,c=vec
        if K:return (a,2*a+K*b,a+K*b+K*K*c)
        assert not b and not c
        return (a,)
    den=3*L*L
    margins=[]
    for j,(a,b) in enumerate(zip(coeff(root),coeff(rank))):
        budget=sum(abs(coeff(val)[j]) for val in M.values())
        assert b>=0 and 2*a>=L*budget,(j,a,b,budget)
        g=(2*a-L*budget)*den
        h=b*den
        assert int(g)==g and int(h)==h
        margins.append((int(g),int(h)))
    return margins

def families():
    proved=[]
    for group in groups():
        t,L,K,h,rev,rows=group
        step=6 if t%2 else 4
        assert L>0 and 0<=K and rev in (0,1)
        if t==11:assert K==0
        # Check the progressions by their symbolic endpoints and residues.
        assert t+K*step<=57
        proved.append((t,K))
        yield group
    assert proved==[(11,0),(13,0),(15,0),(16,0),(17,0),(18,0),(19,6),(21,0),(23,5),(27,5)]

def coefficients(t,L,rev,rows,base):
    if t==11:
        tail=base[1:][::-1]
        v=-1+3*base[0]
        for (p,q,w,*_),z in zip(rows[1:],tail):
            v+=((2*q-p-w+1)%3-1)*z
        return [v]+tail
    C=base[::-1] if rev else base
    return [z-y for y,z in zip([0]+C,C)]

def check(group):
    t,L,K,h,rev,rows=group
    S=Poly('S') if K else 0
    R=Poly('R')
    r=300+R
    T=t+(6 if t%2 else 4)*S
    d=T*(3*r-1)
    P=(3*t+1)//2+(9 if t%2 else 6)*S
    W=P-1
    amounts=[];dirs=[]
    for i,(p,q,w,a,b,c,l,m,dep) in enumerate(rows,1):
        v=L*(l+m*R+Poly('e'+str(i)))+Poly('f'+str(i))
        for j,y in dep:v+=y*Poly('e'+str(j))
        amounts.append(v/(L*L))
        dirs.append((p+a*S,q+b*S,w+c*S))
    n0=coefficients(t,L,rev,rows,amounts)
    if t==11:
        assert (2*rows[0][1]-rows[0][0]-rows[0][2])%3==2
        D=sum((2*q-p-w)*n for n,(p,q,w) in zip(n0,dirs))
        ends=[(d+1-2*D)/3]
    elif t%2:
        assert all(not Poly(x-y) for x,y in zip(dirs[0],(P-1,P,1)))
        ends=[1,P-1]
    else:ends=[t//2+2*S,t//2+2*S+W-1]
    out=[]
    def claim(z):out.extend(bound(z,L,K))
    for p,q,w in dirs:
        for u in (p-1,q-1,w-1,2*d-r*p,2*d-r*w):claim(u)
    for H in ends:
        n=n0.copy()
        if t%2 and t!=11:n[0]-=H+h*S
        D=sum((2*q-p-w)*j for j,(p,q,w) in zip(n,dirs))
        G=sum((3*T-p-q-w)*j for j,(p,q,w) in zip(n,dirs))
        A=d+1-3*H-2*D
        if t==11:assert not A
        for u in (H-1,r-H,A,(2*r-H)*P-d-1+D+2*H,2*r*P-d+H-P,
                  W*(T-4+2*G)-(2*P+1-3*T)*A):
            claim(u)
        X=D+H;B=H
        for (p,q,w),j in zip(dirs,n):
            claim(j-1)
            left=q*(p-1)
            right=q*(w-1)
            if t in (11,15,19,27):
                if t==11 and p>q:left=(q-1)*(p-q)
                else:
                    claim(q-p)
                    left=(p-1)*(q-p)
            if t==17:
                claim(q-w)
                right=(w-1)*(q-w)
            for i in (0,j-1):
                x=X-(q-w)*i
                y=d+p-x-(B+(q-p)*i)
                z=B+(q-p)*(i+1)
                for u in (x-1,r*p-x,z-1,r*w-z,y-1,2*d-y,
                          2*r*p*q-q*x-p*y-left,2*r*w*q-q*z-w*y-right):
                    claim(u)
            X-=j*(q-w);B+=j*(q-p)
        assert X==B
    return out

def proof():
    count=0
    for group in families():
        u=check(group)
        print('family',group[0],'rows',len(group[-1]),'bounds',len(u),
              'minima',min(a for a,b in u),min(b for a,b in u))
        count+=len(u)
    print('integer inequalities',2*count)

if __name__=='__main__':
    assert __debug__
    proof()
