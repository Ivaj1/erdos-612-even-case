"""Independent integer review of the profiles constructed by sweep144.
No numerical optimizer. Each check reads the actual proposed profile."""
from collections import Counter
from sweep144 import solve,unit,bands

def triples(a,b):
    # Enumerate cuts first. Recheck the raw window at the first possible rank.
    for x in range(2,209):
        for ell in range(1,min(x,209-x)):
            D=x-ell
            for loss in range(9):
                for q in range(11,20-loss):
                    for p in range(1,21-loss-q):
                        w=21-loss-q-p
                        z=ell+q-p
                        R=x+w-q
                        if R<=0:continue
                        E=R-z
                        if E<0 and not loss:continue
                        yc=q-7-x-z
                        r=max(a,1+(2*(x+ell)+7)//21,1+(2*(R+z)+7)//21,
                            -( (-q*x-p*yc)//((2*q-21)*p) ),
                            -( (-q*z-w*yc)//((2*q-21)*w) ))
                        if r>b:continue
                        def applies(l):
                            y=21*l+yc
                            return 2*max(x+ell,R+z)<21*l-7 and q*x+p*y<=2*l*p*q and q*z+w*y<=2*l*q*w
                        assert applies(r) and (r==a or not applies(r-1))
                        s=D-E
                        h=20*unit*loss*min(D,s)
                        yield (D,x+5*ell,max(E,0),R+5*z,(h+s-1)//s,r-a)

def check(a,b,c):
    A,banks=solve(a,b,c,False)
    # data arrays converted to arbitrary precision integers
    arcs=list(zip(*(t.tolist() for t in A)))
    assert Counter(triples(a,b))==Counter(arcs)
    (P,M),(Q,N)=[(p.tolist(),m.tolist()) for p,m in banks]
    f=[min(D,5*(a-1))+(3*max(0,D-5*(a-1))+4)//5 for D in range(209)]
    cap=max(map(max,P))
    assert min(map(min,M))>=0 and min(map(min,P))>=0
    assert min(map(min,N))>=-c*(b-a)*unit and min(map(min,Q))>=-c*(b-a)*unit
    assert min(map(min,N))>=-2000000 and max(map(max,M))<=2000000
    assert max(M[0])==0 and max(N[0])<=-c*(b-a)*unit
    for D,H,E,J,g,h in arcs:
        assert M[D][H]>=P[D][H]>=g+M[E][J]
        assert N[D][H]>=Q[D][H]>=g+min(N[E][J],M[E][J]-c*h*unit)
        if g:assert Q[D][H]>=g-c*h*unit
        B=(H-D)//6
        A=D+B
        r=a+h
        assert A+B<=9*r-17 and 2*(A+B)<=21*r-86
        raw=(r-3)*(22*(21*r-23-2*(A+B))+11*max(0,min(16,11*r+24-A-11*B)))-(r-13)*(3*r-40)
        assert 3*raw*unit-440*D*unit>=22*(3*r-1)*(g+max(0,N[E][J]+c*h*unit))
    starts={(D,H) for D,H,*_ in arcs}
    # Reverse the comparison. For each new forced start and positive cost,
    # use a prefix MIN on all candidate preceding heights.
    import itertools
    counters=[]
    for bank,post in [(P,M),(Q,N)]:
        mins=[list(itertools.accumulate(row,min)) for row in post]
        total=0
        for E,J in starts:
            for k in range(1,1+cap//(20*unit)):
                request=bank[E][J]-20*unit*k
                if request<=minval(bank is Q,a,b,c):continue
                low=max(1,E+6-2*k,E-14*k//11)
                for D in range(low+(E-k-low)%3,209,3):
                    H=J+20*k-max(8*(E-D),f[D]-f[E])
                    if H<0:continue
                    assert mins[D][min(1040,H)]>=request, (bank is Q,D,H,E,J,k,mins[D][min(1040,H)],request, f[D],f[E])
                    total+=1
        counters.append(total)
    print('checked',a,b,'arcs',len(arcs),'starts',len(starts),'reverse comparisons',*counters)
def minval(tilted,a,b,c):return -c*(b-a)*unit if tilted else 0
if __name__=='__main__':
    assert __debug__
    for band in bands:check(*band)
