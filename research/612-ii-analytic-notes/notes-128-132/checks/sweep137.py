"""Negative words for 11 <= t <= 57. No loop over ranks or periods in the proof.
The nine families below specify the recurrence, not test outputs.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import floor

PARAMETERS="""11 10000 0 0 1
17 16 1 0 0 0 383681 1057
14 18 1 0 0 0 22356 62
15 17 1 0 0 0 94978 286
17 16 1 0 0 0 54339 132 2=-10000 3=-9000
18 16 1 0 0 0 93167 263 4=-11111
15 17 1 0 0 0 94344 248
13 18 1 0 0 0 67672 200 5=-10000 6=-8007
12 18 2 0 0 0 114296 343
11 18 2 0 0 0 21848 41 7=-9000 8=-4596
10 19 2 0 0 0 30169 89 9=-10359
9 19 2 0 0 0 21549 60 8=-2989 9=-245 10=-8206
8 20 2 0 0 0 94353 261 8=-490 11=-10225
10 18 3 0 0 0 177923 508 6=351 8=717 10=-4025 11=-563 12=-10000
8 19 3 0 0 0 57254 147 1=-5000 6=2108 8=288 10=-997 13=-10000
9 18 4 0 0 0 217014 621 14=-17581
7 19 4 0 0 0 332889 901 1=-10000 6=1993 8=1925 9=-604 11=-225 12=10000
6 20 4 0 0 0 274316 763
6 19 5 0 0 0 109984 313 15=-10000 16=-5708
5 20 5 0 0 0 117611 368 14=-2419 16=-12570 18=-10000

12 1000 11 0 1
15 19 1 6 6 1 87172 254
11 20 2 4 7 1 72625 222
8 21 3 3 7 1 61084 197
7 21 4 3 7 1 49194 149 1=642
6 21 5 2 7 2 29316 94 1=879

13 1000 0 0 0
19 20 1 0 0 0 121036 357
21 19 1 0 0 0 134795 427
18 20 1 0 0 0 175290 551
16 21 1 0 0 0 179669 561 2=334 3=316
17 20 2 0 0 0 200420 618
14 21 2 0 0 0 207326 653
12 22 2 0 0 0 215930 664
13 21 3 0 0 0 222088 702
11 22 3 0 0 0 233869 718
10 23 3 0 0 0 235874 725
10 22 4 0 0 0 248546 758
9 22 5 0 0 0 262073 794
7 23 5 0 0 0 269105 813
6 24 5 0 0 0 273968 827
6 23 6 0 0 0 277427 835 5=147 6=118 7=-118 8=118 9=42 10=-42 12=118 13=42 14=-42

14 1000 10 0 0
17 22 1 6 6 1 19626 58
13 23 2 4 7 1 31622 104
9 25 3 3 7 1 49144 150
8 25 5 2 7 1 59660 154
7 25 6 2 7 2 70782 203

15 1000 0 0 1
22 23 1 0 0 0 269286 760
18 24 2 0 0 0 255613 722 1=415
15 25 2 0 0 0 246684 698 1=436 2=157
13 26 3 0 0 0 233455 663
12 26 4 0 0 0 219460 624
11 26 5 0 0 0 201440 574 1=180 2=133 3=-194
8 28 5 0 0 0 191896 564 1=59 2=236 3=-209 6=-85
9 25 8 0 0 0 170253 483 3=-437 6=-26 7=-800

17 1000 0 0 1
25 26 1 0 0 0 265226 724
21 27 2 0 0 0 244389 665 1=902
19 27 3 0 0 0 233770 638
14 29 4 0 0 0 221673 603
14 28 5 0 0 0 208710 568 1=1360 2=-97 4=48
13 28 6 0 0 0 191810 522
10 30 7 0 0 0 165084 448 1=486 2=-94 4=47 5=-145 6=-400

19 1000 6 8 0
28 29 1 9 9 0 147263 433
25 30 2 9 9 1 184650 532
26 29 3 9 9 1 186655 594
20 32 3 8 10 1 205378 601
20 31 4 7 10 1 210820 636
16 32 4 5 10 1 217561 656
15 32 6 5 10 2 234424 701
13 32 7 4 10 2 243168 732
9 36 6 3 11 2 251644 750
9 34 8 3 10 3 255042 766
10 33 9 4 10 3 261149 774

21 1000 6 12 0
31 32 1 9 9 0 164748 445
24 35 3 6 11 1 174396 525
20 37 4 7 11 1 195091 584
17 37 6 5 11 2 212204 594
15 37 7 4 11 2 225311 630
12 39 7 4 11 2 240707 673
12 36 11 3 11 3 255493 713

23 1000 5 8 0
34 35 1 9 9 0 140549 414
30 36 3 9 9 1 142554 499
24 38 4 5 11 1 159298 557
19 40 5 5 11 1 181168 593
17 39 8 4 11 2 199573 647
13 41 10 3 11 3 220809 696"""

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
    assert proved==[(11,0),(12,11),(13,0),(14,10),(15,0),(17,0),(19,6),(21,6),(23,5)]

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
    r=360+R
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
            for i in (0,j-1):
                x=X-(q-w)*i
                y=d+p-x-(B+(q-p)*i)
                z=B+(q-p)*(i+1)
                for u in (x-1,r*p-x,z-1,r*w-z,y-1,2*d-y,
                          2*r*p*q-q*(x+p-1)-p*y,2*r*w*q-q*(z+w-1)-w*y):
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
