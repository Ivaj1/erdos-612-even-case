"""Check the uniform calculation via exact separating intervals, without mesh rounding.
Input from the generator consists only of the proposed functions. No stored data.
"""
from fractions import Fraction as Q
from itertools import combinations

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
    P=[(0,0,-1,0,0),(0,0,0,-1,0),(0,0,-115,-115,-1),(0,0,92,92,1),
       (0,-1,1,1,0),(1,2,5,5,12),
       (v,q-2*p,p*(p-8),p*(q-8)+u*v,p*(2*q-24)),
       (-w,q-2*w,w*(q-8)+u*v,w*(w-8),w*(2*q-24))]
    return eliminate(eliminate(P))
def directions(t):
    for total in range(15,27):
        for p in range(1,total):
            for w in range(1,total-p):
                q=total-p-w
                if q<10 or q==10 and total<26 or q<=12 and total<25:continue
                u,v=q-w,q-p
                m=total-24
                s=u+v
                assert 1<=s<=54
                lo=[];hi=[]
                a,b=Q(0),Q(28,5)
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
                    yield a,b,hi,s,-t*m,u-4*v-t*m

def feasible(d1,d2,up,k,l):
    # intersect a profile piece with all upper faces
    p,q=d1.numerator,d1.denominator
    r,s=d2.numerator,d2.denominator
    a,b=k.numerator-k.denominator,k.denominator
    c,e=l.numerator,l.denominator
    for A,B,C in up:
        u=(C*a-5*A*b)*e
        v=(5*B*e-C*c)*b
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
    ls=[(-Q(4,11),Q(153,10)),(-Q(4,11)+Q(39,100)*(k-1),Q(153,10)+Q(39,100)*l)]
    for d in roots(x,y,ls):
        assert Q(153,10)-Q(4,11)*d+Q(39,100)*max(0,k*d+l-d)>=f*d+B

def pieces(P):
    last=0;value=None
    for a,b,k,l in P:
        x=Q(a,100000);y=Q(b,100000);u=Q(k,100000);v=Q(l,10**10)
        assert -6<=u<=0 and last==x and x<y and (value is None or u*x+v==value)
        yield x,y,u,v
        last=y;value=u*y+v
    assert last==Q(28,5)

class Independent:
 def __init__(self):
    self.i=0
    self.past=[(0,560000,0,0)]
    self.T={i:list(directions(i)) for i in (15,)}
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
    assert cells[0][0]==0 and cells[-1][1]==560000
    self.pieces+=len(cells)
    A=M=x0=0
    for a,b,g,f in cells:
        assert 0<=g<=6*10**5 and -130000<=f<=6*10**5
        x,y=Q(a,10**5),Q(b,10**5)
        assert x0==x and y>x
        x0=y
        A0=A-Q(f,10**5)*x
        for start,end,k,l in P:
            lo,hi=max(x,start),min(y,end)
            if hi<=lo:continue
            # charge at the initial point
            checkBase(lo,hi,k,l,Q(f,10**5),Q(C,10**10)+A0,t)
        for start,end,k,l in D:
            for d in (max(x,start),min(y,end)):
                if x<=d<=y and start<=d<=end:
                    assert k*d+l==Q(C,10**10)+A-M+Q(f-g,10**5)*(d-x)
        A+=Q(f,10**5)*(y-x)
        M+=Q(g,10**5)*(y-x)
    assert Q(C,10**10)+A<=Q(1311,100)
    # one exact upper face envelope per direction and old piece
    for u,v,top,s,G,F in self.T[t]:
        for x,y,k,l in P:
            i,j=max(u,x),min(v,y)
            if i>=j:continue
            if not feasible(i,j,top,k,l):continue
            for a,b,g,f in cells:
                if s*g>=G*100000 and s*f>=F*100000:continue
                start,end=max(i,Q(a,100000)),min(j,Q(b,100000))
                if start<end:assert not feasible(start,end,top,k,l)
        self.total+=1
    self.low=min(k*d+l+Q(3,2)*d for x,y,k,l in D for d in (x,y))
 def end(self):
    assert self.low>18
    print("independent",self.i,self.switches,self.pieces,self.total,"minimum",self.low)
if __name__=='__main__':
    import sweep143
    assert __debug__
    check=Independent()
    sweep143.proof(emit=check.test)
    check.end()
