"""Independent rational check on the original two pair inequalities.
No supplied profile or vertex files. All assertions must remain enabled.
"""
from fractions import Fraction as F
import sweep142
assert __debug__
N=100000
U=F(101,20)
def eliminate(rows):
    # Last coefficient before the RHS is the variable to eliminate.
    pos=[a for a in rows if a[-2]>0]
    neg=[a for a in rows if a[-2]<0]
    ans=[a[:-2]+a[-1:] for a in rows if a[-2]==0]
    for a in pos:
        for b in neg:
            ans.append(tuple(a[-2]*b[i]-b[-2]*a[i] for i in range(len(a)) if i!=len(a)-2))
    return ans

def triple(p,q,w):
    # Coordinate a=(1-time)/(r-1), b=time/(r-1). Eliminate b, then a.
    # At the next cut substitute (d+s*b, Y-v*b) into the old pair tests.
    v=q-p;u=q-w;s=u+v
    i=p*(14+p-2*q);j=w*(14+p-2*q)+q*v
    right=j-w*s-(q-2*w)*v;left=i+v*s-(q-2*p)*v
    return eliminate(eliminate([
        (0,0,first-1,first-1,1),(0,0,1-last,1-last,-1),
        (0,0,-1,0,0),(0,0,0,-1,0),
        (0,-1,1,1+v,0),(-1,-1,1+u,1,0),
        (v,q-2*p,i,left,p*(2*q-21)),(-w,q-2*w,j,right,w*(2*q-21))]))

def candidates():
    for q in range(11,20):
        for p in range(1,21-q):
            for w in range(1,22-q-p):
                m=p+q+w-21
                v=q-p;u=q-w
                assert m<=0 and v>0 and u>0
                yield p,q,w,m,u+v,u-5*v,triple(p,q,w)


def project(D,old):
    out=[]
    # old pieces are exact on their closed domains
    for l,h,a,b in old:
        lower=F(l,N);upper=F(h,N)
        for coef,val in eliminate(D+[(a*N-N*N,-6*N*N,-b)]):
            if coef>0:upper=min(upper,F(val,coef))
            elif coef<0:lower=max(lower,F(val,coef))
            elif val<0:
                lower,upper=F(1),F(0)
                break
        if lower<=upper:out.append((lower,upper))
    return out

def check(old,t,C,ins,new):
    global steps,pieces,components,maxlim,oldK
    assert t==20 and old==oldK
    steps+=1
    components+=len(new)
    maxlim=max(maxlim,len(new))
    expected=[]
    left=iM=iA=0
    last=(None,None)
    for i,j,g,f,M,A in ins:
        assert i==left and i<j and (M,A)==(iM,iA)
        assert 0<=g<=8*N and -N<=f<=8*N
        if last!=(g,f):pieces+=1
        last=g,f
        u=f-g;v=C+A-M-u*i
        if expected and expected[-1][2:]==(u,v):
            expected[-1]=(expected[-1][0],j,u,v)
        else:expected.append((i,j,u,v))
        iA+=f*(j-i);iM+=g*(j-i);left=j
    assert left==505000 and C+iA==fee*10**7
    assert expected==new
    for p,q,w,m,s,b,D in T:
        if m==0 and b<=-s:continue
        for lo,hi in project(D,old):
            lo=max(0,lo)
            hi=min(U,hi)
            if lo>=hi:continue
            for i,j,g,f,_,_ in ins:
                if j<=lo*N or i>=hi*N: continue
                assert s*g>=-20*m*N and s*f>=(b-20*m)*N
    oldK=new

for first,last,fee in [(26,30,13080),(31,39,13250)]:
    T=list(candidates())
    steps=pieces=components=maxlim=0
    oldK=[(0,505000,0,0)]
    K=sweep142.proof((first,last,fee),check)
    assert K==oldK
    for p,q,w,m,s,b,D in T:
        if m<0:assert not project(D,K), (p,q,w)
    print('iterations',steps,'total joined slope pairs',pieces,'total pieces',components,'max profile pieces',maxlim)
    print('all',len(T),'directions,',sum(a[3]<0 for a in T),'loss directions excluded')
