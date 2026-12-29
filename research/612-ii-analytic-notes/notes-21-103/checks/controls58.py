"""Proof arithmetic by expansion, using integers. No solver and no loop over ranks or multipliers."""
from collections import defaultdict
families={"12":{"start":12,"step":4,"bound":9,"base":[[15,19,1],[11,20,2],[8,21,3],[7,21,4],[6,21,5]],"inc":[[6,6,1],[4,7,1],[3,7,1],[3,7,1],[2,7,2]],"rates":[860,1408,1890,2046,2460],"constant":8},"13":{"start":13,"step":0,"bound":1,"base":[[19,20,1],[21,19,1],[18,20,1],[16,21,1],[17,20,2],[14,21,2],[12,22,2],[13,21,3],[11,22,3],[10,23,3],[10,22,4],[9,22,5],[7,23,5],[6,24,5],[6,23,6]],"inc":[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],"rates":[3424,3911,5069,5182,5750,5937,6184,6336,6677,6727,7085,7447,7655,7776,7877],"constant":0},"14":{"start":14,"step":4,"bound":8,"base":[[17,22,1],[13,23,2],[9,25,3],[8,25,5],[7,25,6]],"inc":[[6,6,1],[4,7,1],[3,7,1],[2,7,1],[2,7,2]],"rates":[571,1003,1460,1778,2002],"constant":8},"15":{"start":15,"step":0,"bound":1,"base":[[22,23,1],[18,24,2],[15,25,2],[13,26,3],[12,26,4],[11,26,5],[8,28,5],[9,25,8]],"inc":[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],"rates":[4910,5706,5824,6330,6717,7075,7321,7701],"constant":0},"17":{"start":17,"step":0,"bound":1,"base":[[25,26,1],[21,27,2],[19,27,3],[14,29,4],[14,28,5],[13,28,6],[10,30,7]],"inc":[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],"rates":[4564,5320,5786,6128,6488,6770,7346],"constant":0},"19":{"start":19,"step":6,"bound":7,"base":[[28,29,1],[25,30,2],[26,29,3],[20,32,3],[20,31,4],[16,32,4],[15,32,6],[13,32,7],[9,36,6],[9,34,8],[10,33,9]],"inc":[[9,9,0],[9,9,1],[9,9,1],[8,10,1],[7,10,1],[5,10,1],[5,10,2],[4,10,2],[3,11,2],[3,10,3],[4,10,3]],"rates":[4333,5319,5707,5779,6268,6445,6914,7227,7398,7573,7646],"constant":8},"21":{"start":21,"step":6,"bound":7,"base":[[31,32,1],[24,35,3],[20,37,4],[17,37,6],[15,37,7],[12,39,7],[12,36,11]],"inc":[[9,9,0],[6,11,1],[7,11,1],[5,11,2],[4,11,2],[4,11,2],[3,11,3]],"rates":[4352,4616,5195,5671,6035,6462,6871],"constant":8},"23":{"start":23,"step":6,"bound":7,"base":[[34,35,1],[30,36,3],[24,38,4],[19,40,5],[17,39,8],[13,41,10]],"inc":[[9,9,0],[9,9,1],[5,11,1],[5,11,1],[4,11,2],[3,11,3]],"rates":[4207,5008,5619,5984,6536,7023],"constant":8}}

# Keys are (degree in the series parameter, degree in H, power of r,
# tuple of indices of the cumulative counts).
unit=(0,0,0,())
class Poly(dict):
    @staticmethod
    def obj(x):
        if isinstance(x,int):return Poly({unit:x})
        return x
    def __add__(self,y):
        z=defaultdict(int,self)
        for i,a in Poly.obj(y).items():z[i]+=a
        return Poly((i,a) for i,a in z.items() if a)
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        z=defaultdict(int)
        for (a,b,c,d),m in self.items():
            for (e,f,g,h),n in Poly.obj(y).items():
                z[a+e,b+f,c+g,tuple(sorted(d+h))]+=m*n
        return Poly((i,a) for i,a in z.items() if a)
    __rmul__=__mul__

s=Poly({(1,0,0,()):1})
H=Poly({(0,1,0,()):1})
R=Poly({(0,0,1,()):1})
def audit(cfg):
    t0=cfg["start"];dt=cfg["step"];K=cfg["bound"]
    t=t0+dt*s
    P=(3*t0+1)//2+(3*dt//2)*s
    W=P-1
    Hmin=1 if t0%2 else t0//2+(dt//2)*s
    Hmax=Hmin+W-1
    d=t*(3*R-1)
    rates=cfg["rates"]
    C=[Poly()]+[Poly({(0,0,0,(i,)):1}) for i in range(len(rates))]
    reps=[y-x for x,y in zip(C,C[1:])]
    if t0%2:reps[0]-=H+cfg['constant']*s
    rows=[[x+s*y for x,y in zip(a,b)] for a,b in zip(cfg["base"],cfg["inc"])]
    assert len(reps)==len(rows) and all(min(t)>=1 for t in cfg["base"])
    assert all(min(t)>=0 for t in cfg["inc"])
    D=sum(u*(2*q-p-w) for u,(p,q,w) in zip(reps,rows))
    G=sum(u*(3*t-p-q-w) for u,(p,q,w) in zip(reps,rows))
    X=H+D;B=H
    res=[]
    def check(Q,name):
        # Q is affine in H and in (R,C), and quadratic after taking
        # either extremum of H. Coefficients are extracted exactly.
        Q=Poly.obj(Q)
        for end in (Hmin,Hmax):
            v=Poly()
            for (j,h,r,c),val in Q.items():
                assert h<=1 and r+len(c)<=1
                v+=Poly({(j,0,r,c):val})*(end if h else 1)
            assert all(j<=2 and h==0 for j,h,r,c in v)
            for a,b,c in ((1,0,0),(2,K,0),(1,K,K*K)):
                A=[0]*len(rates);Z=U=0
                for (j,h,r,idx),val in v.items():
                    m=(a,b,c)[j]*val
                    if idx:A[idx[0]]+=m
                    elif r:U+=m
                    else:Z+=m
                slope=10000*U+sum(i*j for i,j in zip(A,rates))
                left=500*slope+10000*Z-5000*sum(abs(i) for i in A)
                assert slope>=0 and left>=0,(t0,name,a,b,c,slope,left)
                res.append((slope,left,name))
    for i,(u,(p,q,w)) in enumerate(zip(reps,rows)):
        check(u-1,(i,"count"))
        for L in (0,u-1):
            x=X-L*(q-w)
            b=B+L*(q-p)
            y=d+p-x-b
            z=b+q-p
            for key,val in dict(x=x-1,y=y-1,z=z-1,X=2*d-x,Y=2*d-y,Z=2*d-z,
                p=R*p-x,w=R*w-z,left=2*R*p*q-q*(x+p-1)-p*y,
                right=2*R*w*q-q*(z+w-1)-w*y).items():check(val,(i,key))
        X-=u*(q-w);B+=u*(q-p)
    assert X==B
    A=d+1-3*H-2*D
    check(A,"count of links")
    check((2*R-H)*P-(d+1-D-2*H),"separator")
    check(2*R*P-d+H-P,"pair")
    check(W*(t-4+2*G)-(2*P+1-3*t)*A,"loss")
    check(R-H,"cap")
    check(H-1,"low")
    print(t0,dt,K,len(rows),"coefficients",len(res),"minima",min(a for a,b,c in res),min(b for a,b,c in res))
if __name__=="__main__":
    for f in families.values():audit(f)
    print("all polynomial inequalities passed")

def make(t,r,full=True):
    cfg,=[f for f in families.values() if (t==f["start"] if not f["step"] else ((t-f["start"])%f["step"]==0 and t>=f["start"] and (t-f["start"])//f["step"]<=f["bound"]))]
    s=(t-cfg["start"])//(cfg["step"] or 1)
    P=(3*t+1)//2
    m=P-1
    c=[0]+[(r*k+5000)//10000 for k in cfg["rates"]]
    directions=[[x+s*y for x,y in zip(a,b)] for a,b in zip(cfg["base"],cfg["inc"])]
    n=[b-a for a,b in zip(c,c[1:])]
    d=t*(3*r-1)
    if t%2:n[0]-=cfg['constant']*s
    D0=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    if t%2:
        H=1+(d-2*D0)%m
        n[0]-=H
        assert 1<=H<=m
    else:
        a=t//2
        H=a+(a*(d+1-3*a-2*D0))%m
        assert a<=H<=a+m-1
    assert min(n)>=1 and H<=r
    D=sum(a*(2*q-p-w) for a,(p,q,w) in zip(n,directions))
    assert D==D0-t%2*P*H
    G=sum(a*(3*t-p-q-w) for a,(p,q,w) in zip(n,directions))
    k=(d+1-3*H-2*D)//m
    assert 2*D+3*H+m*k==d+1 and k>=0
    assert d+1-H-(D+H)<=(2*r-H)*P and d-H+P<=2*r*P
    net=1-t+k*(2*P+1-3*t)-2*G
    assert net<0 and net%3==0
    X=D+H
    B=H
    left=[]
    for a,(p,q,w) in zip(n,directions):
        for j in (0,a-1):
            x=X-(q-w)*j
            L=B+(q-p)*j
            y=d+p-x-L;z=L+q-p
            assert 1<=x<=min(2*d,r*p) and 1<=z<=min(2*d,r*w)
            assert 1<=y<=2*d
            assert q*(x+p-1)+p*y<=2*r*p*q and q*(z+w-1)+w*y<=2*r*w*q
        if full:
            for j in range(a):
                x=X-(q-w)*j;L=B+(q-p)*j
                left.extend((x,d+p-x-L,L+q-p))
        X-=a*(q-w);B+=a*(q-p)
    assert X==B
    length=6*sum(n)+3*k+1
    print("t",t,"rank",r,"H",H,"D",D,"G",G,"k",k,"length",length,"balance",net//3,"full" if full else "endpoints")
    if not full:return
    b=D+H
    A=left+left[::-1]+[H]
    for _ in range(k):
        A.extend((d+1-H-b,b+m,H));b+=m
    assert b+D+H==d+1-H
    assert len(A)==length and sum(A)-r*t*length==net//3
    assert 1<=min(A)<=max(A)<=2*d
    u=[A[i-1]+A[i]+A[(i+1)%length]-d for i in range(length)]
    assert min(u)>0 and sum(u)-t*length==net
    for i,x in enumerate(A):
        j=(x-1)//u[i]+1
        assert j<=2*r and x+sum(max(0,A[l]-(2*r-j)*u[l]) for l in (i-1,(i+1)%length))<=j*u[i]

if __name__=="__main__":
    for f in families.values():
        for s,r in ((0,500),(f["bound"],500),(3,5111),(5,10**15+13)):
            make(f["start"]+f["step"]*s,r,r<10000)
    print("direct controls passed")
