"""Exact one-dimensional construction for t=8. Python 3, standard library."""
from fractions import Fraction as F

def moves():
 for q in range(13,22):
    for p in range(1,23-q):
        for w in range(1,24-q-p):
            K=24-p-q-w
            yield p,q,w,K
moves=list(moves())
D=F(18,5)
def piece(row,b):
    for u,h,k in row:
        if b<=u:return h,k
    raise ValueError(b)
def at(row,b):
    h,k=piece(row,b);return h-b*k
def proj(p,q,w):
    return F(p*(2*q-24),q-p),F(p,q-p),F(w*(2*q-24),q-p-w)
def base(c,b):
    return max(-c,c*(4 if b<=1 else F(11,4) if b<=2 else 2 if b<=3 else F(3,2)))
def turn(cs,H,c,pr=False):
    mesh={F(0),F(1),F(2),F(3),D}|{u for row in H for u,_,_ in row}
    data=[]
    for p,q,w,k in moves:
        t=F(k+c*(q-w),q-p)
        v,a,end=proj(p,q,w)
        if a<1:end=min(end,v/(1-a))
        if t<=base(c,D):continue
        data.append((t,v,a,end,p,q,w))
        if end<D:mesh.add(end)
    out=[]
    y0=D*c;grid=sorted(mesh,reverse=True)
    for r,l in zip(grid,grid[1:]):
        d=base(c,r)
        hh=[piece(row,r) for row in H]
        obstacles=[];cuts={r,l}
        for t,v,a,end,p,q,w in data:
            if t<=d or end<r:continue
            lines=[(h+(c-e)*v,k-(c-e)*a) for e,(h,k) in zip(cs,hh)]
            obstacles.append((t,lines,(p,q,w)))
            # Identify breakpoints on the lower envelope
            j=r
            while j>l:
                f,m=min(lines,key=lambda z:(z[0]-z[1]*j,z[1]))
                j=max([l]+[(f-g)/(m-n) for g,n in lines if n<m and l<(f-g)/(m-n)<j])
                cuts.add(j)
        cuts=sorted(cuts,reverse=True)
        for j0,j1 in zip(cuts,cuts[1:]):
            j=j0
            L=[(t,*min(lines,key=lambda z:(z[0]-z[1]*j,z[1])),key)for t,lines,key in obstacles]
            while j>j1:
                speed=d;cause=None
                for t,f,m,key in L:
                    g=f-j*m
                    if g<y0:continue
                    rate=t if g>y0 else min(t,m)
                    if rate>speed:speed=rate;cause=key
                h=y0+j*speed
                nxt=max([j1]+[(h-f)/(speed-m) for t,f,m,key in L if speed!=m and j1<(h-f)/(speed-m)<j])
                if pr and speed>min(F(1,2)-5*c,F(2,5)-F(9,5)*c,F(4,9)-F(8,9)*c):
                    print('FAST',float(c),float(j),float(speed),cause)
                if not out or out[-1][2]!=speed:out.append((j,h,speed))
                y0=h-nxt*speed
                j=nxt
    return out[::-1]
def build(cs,pr=False):
    cs=[F(c,200) for c in cs]
    cs=[F(-3,8)]+cs
    H=[[(D,F(0),F(3,8))]]
    for i,c in enumerate(cs[1:],1):
        row=turn(cs[:i],H,c,pr)
        H.append(row)
        if pr:print(str(c),len(row),float(at(row,0)),float(max(u[2] for u in row)),flush=True)
    return cs,H
def roof(x,b,delta=F(0)):
    b1=min(b,F(1));x1=x+F(11,4)*(b-b1)
    u=x1+4*b1
    b2=min(b1,max(F(0),(3*u-20)/22))
    v=u-F(7,5)*b2
    b3=min(b2,max(F(0),(5*v-36)/22))
    s=v-F(8,5)*b3
    return max((12-s-delta)/12,(12-s-delta)/11-b3/24)
def top(b):return max((h-k*b)/1000 for h,k in [[700,260],[610,158],[430,92],[270,45]])
def capx(b):return min(F(32,5),F(36,5)-b,(16+4*b)/3)

def assure_heights(cs,H):
    # Independent test. At a missed slope d, it would be necessary to have
    # h_j < h_i+(c_j-c_i)*X for every i<j. Intersect these open half-lines.
    n=0
    for j,(c,row) in enumerate(zip(cs,H)):
        assert row[-1][0]==D and at(row,D)==c*D
        prev=F(0)
        for i,(r,h,d) in enumerate(row):
            assert all(isinstance(v,F) for v in (r,h,d))
            assert prev<r and h-d*prev==at(row,prev)
            assert base(c,(prev+min(r,1+prev//1))/2)<=d<=1
            assert d>=0 and 2*d>=c and c+d>=0
            for q,m in [(11,1),(10,2),(9,4),(8,9),(7,26)]:
                assert (q-1)*c+(23+m-2*q)*d<=m
            prev=r
        print(c,len(row),at(row,F(0)),max(d for r,h,d in row))
        mesh=sorted({F(0),D}|{b for W in H[:j+1] for b,f,g in W})
        for lo,hi in zip(mesh,mesh[1:]):
            h,d=piece(row,hi)
            old=[piece(W,hi) for W in H[:j]]
            for p,q,w,k in moves:
                if (q-p)*d>=(q-w)*c+k:continue
                # variables are b in (lo,hi), A>=b.
                # (q-p)A <= p(E+b), b(q-p-w)<=w E.
                v=F(p*(2*q-24),q-p)
                a=F(p,q-p)
                upper=min(hi,F(w*(2*q-24),q-p-w))
                if a<1:upper=min(upper,v/(1-a))
                lower=lo
                if upper<=lower:continue
                for e,(f,g) in zip(cs,old):
                    # h-d*b < f-g*b+(c-e)*(v+a*b)
                    u=f-h+(c-e)*v
                    z=g-d-(c-e)*a
                    if z>0:upper=min(upper,u/z)
                    elif z<0:lower=max(lower,u/z)
                    elif u<=0:lower=upper;break
                    if upper<=lower:break
                assert upper<=lower,(p,q,w,c,d,lower,upper)
                n+=1
    print("profile and obstacle test passed",n)
def assure_neutral():
    for q in range(13,23):
        for p in range(1,24-q):
            w=24-p-q
            if w<=0:continue
            t=F(q-w,q-p)
            assert t<=base(F(1),F(w))
            if p>w:
                if (p,q,w)==(10,13,1):assert t==4
                elif (p,q,w)==(9,14,1):assert t==F(13,5)
                else:
                    assert t<=F(11,4)
                    assert (all(F(p*(2*q-24+b),q-p)<=F(20+10*b,3) for b in [0,1]) or
                      t<=F(13,5) and all(F(p*(2*q-24+b),q-p)<=F(36+9*b,5) for b in [0,1]))
    for p,q,w,K in moves:
        E=2*q-24;J=q-p-w
        X=F(p*E,J);Y=F(w*E,J)
        assert X<=F(32,5) and X+Y<=F(36,5)
        assert 3*X<=16+4*Y and 3*p*E<=16*(q-p)
    print("neutral positions and loss bounds passed")

# Continuous linear splines. A segment is specified by its values at its endpoints.
class Curve:
    def __init__(self,points):
        self.pt=points
        assert min(points)==0 and max(points)==D
        assert all(isinstance(a,F) and isinstance(b,F) for a,b in points.items())
    def __call__(self,b):
        if b in self.pt:return self.pt[b]
        l=max(t for t in self.pt if t<b)
        r=min(t for t in self.pt if t>b)
        return ((r-b)*self.pt[l]+(b-l)*self.pt[r])/(r-l)
    def lift(y):
        if isinstance(y,Curve):return y
        return Curve({F(0):F(y),D:F(y)})
    def op(self,y,fun,split=False):
        y=Curve.lift(y)
        points=self.pt.keys()|y.pt.keys()
        if split:
            b=sorted(points)
            for l,r in zip(b,b[1:]):
                a=self(l)-y(l);c=self(r)-y(r)
                if a*c<0:points.add(l+(r-l)*a/(a-c))
        return Curve({b:fun(self(b),y(b)) for b in points})
    def __neg__(self):return self*(-1)
    def __add__(self,y):return self.op(y,lambda x,y:x+y)
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):
        assert isinstance(y,(int,F))
        return self.op(y,lambda x,y:x*y)
    __rmul__=__mul__
    def __truediv__(self,y):return self*F(1,y)
    def lower(self,y):return self.op(y,min,True)
    def upper(self,y):return self.op(y,max,True)
def assure_top(cs,H):
    b=Curve({F(0):F(0),D:D})
    x=(F(36,5)-b).lower(F(32,5)).lower((16+4*b)/3)
    limit=((700-260*b).upper(610-158*b).upper(430-92*b).upper(270-45*b))/1000
    h=Curve({j:at(H[-1],j) for j in [F(0)]+[u for u,f,d in H[-1]]})
    assert min((limit-h).pt.values())>=0
    b1=b.lower(1)
    I=x+F(11,4)*(b-b1)+4*b1
    b2=b1.lower(((3*I-20)/22).upper(0))
    J=I-F(7,5)*b2
    b3=b2.lower(((5*J-36)/22).upper(0))
    S=J-F(8,5)*b3
    U=((12-S)/12).upper((12-S)/11-b3/24)
    z=U+cs[-1]*x-limit
    for t in z.pt:
        assert U(t)==roof(capx(t),t) and limit(t)==top(t)
    val,p=min((a,t) for t,a in z.pt.items())
    print('outer comparison',len(z.pt),'minimum',val,'at',p)
    assert val>=F(41,5000)


def price8(cs,H,r,A,B):
    if A<B:return -price8(cs,H,r,B,A)
    n=F(2*r+3,2)
    x,b=(A-1)/n,(B-1)/n
    u=roof(x,b)-F(1,125)
    z=min(u,F(0) if b>D else max(F(0),min(at(W,b)-c*x for c,W in zip(cs,H))))
    v=max(0,12*r-24-A-B)
    p=max(min(F(A-B,3),F(r*v,16)),F(A-B,3)+(r-F(1,3))*n*z)
    assert 0<=p<=F(r*v,11)
    return p
def trial(r,x,L,p,q,w):
    d=24*r-8
    y=d+p-x-L;z=L+q-p;R=x+w-q
    a=[L,x,y,z,R,d,d]
    assert min(a)>0 and max(a)<=2*d and max(x+L,R+z)<d//2
    u=[a[i-1]+a[i]+a[(i+1)%7]-d for i in range(7)]
    assert min(u)>0 and u[1:4]==[p,q,w]
    for i,t in enumerate(a):
        k=(t+u[i]-1)//u[i]
        assert 1<=k<=2*r
        assert t+sum(max(0,a[j]-(2*r-k)*u[j]) for j in (i-1,(i+1)%7))<=k*u[i]
    room=r*(p+q+w-24)+8-q-price8(cs,H,r,R,z)+price8(cs,H,r,x,L)
    assert room>=0
    assert price8(cs,H,r,L,x)==-price8(cs,H,r,x,L)
    print("example",r,p,q,w,"widths",a,"slack",room)
testcases=[(17,1,8,14,1),(16,1,7,15,1),(15,1,9,13,1),(23,2,10,13,1),(21,2,9,14,1),
           (27,2,13,11,1),(26,4,12,11,2),(32,2,15,10,1),(30,4,14,10,2),(12,2,11,12,2)]

if __name__=="__main__":
    assure_neutral()
    cs,H=build([-40,-26,-16,-10,-5,-1,3,6])
    assure_heights(cs,H)
    assure_top(cs,H)
    for x,b,p,q,w in testcases:trial(1000,x*1000//3,b*1000//3,p,q,w)
    print("all exact controls passed")
