"""Check the uniform calculation via exact separating intervals, without mesh rounding.
Input from the generator consists only of the proposed functions. No stored data.
"""
from fractions import Fraction as Q
from itertools import combinations

# Project in the two nonnegative barycentric coordinates a,b, a+b=1/r.
def eliminate(rows):
    zero=[s[:2]+s[3:] for s in rows if s[2]==0]
    for s in rows:
        if s[2]<=0:continue
        for t in rows:
            if t[2]<0:
                zero.append(tuple(s[2]*t[i]-t[2]*s[i] for i in range(len(s)) if i!=2))
    return sorted(set(zero))

def faces(p,q,w):
    u=q-w;v=q-p
    P=[(0,0,-1,0,0),(0,0,0,-1,0),(0,0,-360,-360,-1),(0,0,300,300,1),
       (0,-1,1,1,0),(1,2,9,9,14),
       (v,q-2*p,p*(p-9),p*(q-9)+u*v,p*(2*q-27)),
       (-w,q-2*w,w*(q-9)+u*v,w*(w-9),w*(2*q-27))]
    return eliminate(eliminate(P))
def directions(t):
    for total in range(16,31):
        for p in range(1,total):
            for w in range(1,total-p):
                q=total-p-w
                if q<11 or q==11 and total<29 or q<=13 and total<28:continue
                u,v=q-w,q-p
                m=total-27
                s=u+v
                assert 1<=s<=54
                lo=[];hi=[]
                a,b=Q(0),Q(17,2)
                for D,C,B in faces(p,q,w):
                    A=-D
                    if C<0:lo.append((-A,-B,-C))
                    elif C>0:hi.append((A,B,C))
                    elif A<0:b=min(b,Q(-B,A))
                    elif A>0:a=max(a,Q(-B,A))
                    elif B<0:b=-1
                for A,B,C in lo:
                    for D,E,F in hi:
                        V=A*F-D*C;H=E*C-B*F
                        if V>0:b=min(b,Q(H,V))
                        elif V<0:a=max(a,Q(H,V))
                        elif H<0:b=-1
                if a<b:
                    yield a,b,hi,s,-t*m,2*u-13*v-t*m

def feasible(d1,d2,up,k,l):
    # intersect a profile piece with all upper faces
    p,q=d1.numerator,d1.denominator
    r,s=d2.numerator,d2.denominator
    a,b=k.numerator-2*k.denominator,k.denominator
    c,e=l.numerator,l.denominator
    for A,B,C in up:
        u=(C*a-15*A*b)*e
        v=(15*B*e-C*c)*b
        if u>0 and v*s<u*r:r,s=v,u
        elif u<0 and v*q<u*p:p,q=-v,-u
        elif u==0 and v<0:return False
    return p*s<r*q

def roots(left,right,F):
    yield left;yield right
    for (a,b),(c,d) in combinations(F,2):
        if a!=c:
            z=(d-b)/(a-c)
            if left<z<right:yield z

def checkBase(x,y,k,l,f,B,t):
    # Need intercept C+A at most the maximum of entry lines
    g=Q(35659,1000)-Q(165,300)
    j=g if t==37 else Q(1007,25)-Q(239,300)
    v=Q(t,37)
    a,b=Q(-216,100),Q(3996,100)-Q(213,300)
    # use direct primal minimization over the entry height
    zero=Q(0)
    z=1-Q(2,5)*v
    t1=[(zero,j),(v*a+z*k,v*b+z*l),(v*a-z*5*a/3,v*b+z*5*(g-b)/3)]
    t2=[(zero,j),(-Q(3 if t==37 else 4),j+(3 if t==37 else 4)*(Q(17,2)-Q(18,300)))]
    for ls in (t1,t2):
        for d in roots(x,y,ls):
            if ls is t1:
                P=max(k*d+l,(g-(a*d+b))*5/3)
                E=max(j,P+v*max(g-P,a*d+b-2*P/5))
            else:E=j+(3 if t==37 else 4)*max(0,Q(17,2)-d-Q(18,300))
            assert E>=f*d+B

def pieces(P):
    last=0;value=None
    for a,b,k,l in P:
        x=Q(a,100000);y=Q(b,100000);u=Q(k,100000);v=Q(l,10**10)
        assert -6<=u<=0 and last==x and x<y and (value is None or u*x+v==value)
        yield x,y,u,v
        last=y;value=u*y+v
    assert last==Q(17,2)

class Independent:
 def __init__(self):
    self.i=0
    self.past=[(0,850000,0,0)]
    self.T={i:list(directions(i)) for i in (37,51)}
    self.pieces=0
    self.total=0
    self.switches=[]
    self.t=None
 def test(self,K,t,C,ins,B):
    assert K==self.past and t in self.T
    self.i+=1
    if t!=self.t:self.switches.append((self.i,t));self.t=t
    self.past=B
    P=list(pieces(K));D=list(pieces(B))
    # Independently combine equal slopes
    cells=[]
    for left,right,g,f,*_ in ins:
        if cells and cells[-1][1]==left and cells[-1][2:]==(g,f):
            cells[-1]=(cells[-1][0],right,g,f)
        else:cells.append((left,right,g,f))
    assert cells[0][0]==0 and cells[-1][1]==850000
    self.pieces+=len(cells)
    A=M=x0=0
    for a,b,g,f in cells:
        assert 0<=g*37<=16*t*10**5 and -4*10**5<=f and f*37<=(407+16*(t-37))*10**5
        x,y=Q(a,10**5),Q(b,10**5)
        assert x0==x and y>x
        x0=y
        A0=A-Q(f,10**5)*x
        for start,end,k,l in P:
            lo,hi=max(x,start),min(y,end)
            if hi<=lo:continue
            # charge at the initial point
            checkBase(lo,hi,k,l,Q(f,10**5),Q(C,10**10)+A0,t)
            # directions with positive correction, using monotonicity
            if f<0 and hi>Q(127,20)-Q(57,300):
                assert 11*(k*hi+l)>=37*hi-54+Q(103*54+540,300)
        for start,end,k,l in D:
            for d in (max(x,start),min(y,end)):
                if x<=d<=y and start<=d<=end:
                    assert k*d+l==Q(C,10**10)+A-M+Q(f-g,10**5)*(d-x)
        A+=Q(f,10**5)*(y-x)
        M+=Q(g,10**5)*(y-x)
    # one exact upper face envelope per direction and old piece
    for u,v,top,s,G,F in self.T[t]:
        if G<=0 and F<=-4*s:continue
        for x,y,k,l in P:
            i,j=max(u,x),min(v,y)
            if i>=j:continue
            if not feasible(i,j,top,k,l):continue
            for a,b,g,f in cells:
                if s*g>=G*100000 and s*f>=F*100000:continue
                start,end=max(i,Q(a,100000)),min(j,Q(b,100000))
                if start<end:assert not feasible(start,end,top,k,l)
        self.total+=1
    self.low=min(k*d+l+5*d for x,y,k,l in D for d in (x,y))
 def end(self):
    assert self.low>Q(125,2)
    print("independent",self.i,self.switches,self.pieces,self.total,"minimum",self.low)
if __name__=='__main__':
    import sweep140
    assert __debug__
    check=Independent()
    sweep140.proof(emit=check.test)
    check.end()
