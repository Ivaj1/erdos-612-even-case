from fractions import Fraction as Q
def price(r,A,B):
 axis=min(20*A,10*A+105*r,240*r-2*A,264*r-4*A)
 score=axis+5*min(26*B,16*B+10*r,11*B+20*r,8*B+29*r)
 return Q(max(0,406*r-score),370) if A>B else Q(0)
def rho(r,A,B):return Q(max(0,min(2*(14*r-A-B-24),27*r-39-2*A-B,27*r-39-A-2*B)),12)
def word(r,x,L,blocks):
    d=27*r-9
    labels=blocks+[(w,q,p) for p,q,w in blocks[::-1]]
    seq=[2*d,L];xi=x;li=L
    for p,q,w in labels:
        z=L+q-p;R=x+w-q;y=d+q-x-z
        assert min(x,y,z,R,L)>0 and max(x,L)+x+L<d and x+L+9<14*r and R+z+max(R,z)<d and R+z+9<14*r
        assert R-z<x-L and q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w
        seq.extend([x,y,z])
        x,L=R,z
    assert (x,L)==(li,xi)
    seq.extend([x,2*d])
    n=len(seq)
    u=[seq[i-1]+seq[i]+seq[(i+1)%n]-d for i in range(n)]
    assert min(u)>0 and max(seq)<=2*d
    assert u[2:-2]==[e for lab in labels for e in lab]
    for i,A in enumerate(seq):
        k=(A+u[i]-1)//u[i]
        assert k<=2*r and A+sum(max(0,seq[j]-(2*r-k)*u[j]) for j in (i-1,(i+1)%n))<=k*u[i]
    return n,sum(seq)-9*r*n
def test(r,x,L,n):
 X=x-13*n;B=L+n
 gap=rho(r,x,L)+Q((3*r-1),3*r)*(n-price(r,X,B))-Q(x-L,3*r)
 return gap,X,B

def check():
    r=4000
    def margin(x,y):
        return rho(r,x,y)-Q((3*r-1),3*r)*price(r,x,y)-Q(x-y,3*r)
    left=margin(42800,3200);right=margin(16524,8488)
    assert left==Q(459213,740) and right==Q(222383167,55500)
    print("Margins for the 8524-layer word",left,right)
    r=500
    runs=[(13,14,1,240),(10,15,1,11),(9,16,1,6),(8,17,1,3),(11,14,2,23),
          (8,16,2,1),(9,15,2,24),(8,16,2,10),(8,15,3,28),(7,16,3,4),
          (7,15,4,4),(6,16,3,5),(7,15,4,9),(5,17,3,4),(7,15,4,5),
          (6,16,4,1),(6,15,5,8),(5,16,4,8),(6,15,5,10),(4,17,4,2),(8,14,7,1)]
    blocks=[(p,q,w) for p,q,w,n in runs for _ in range(n)]
    n,extra=word(r,6663,50,blocks)
    assert (n,extra)==(2446,40526)
    gap,X,B=test(r,6663,50,240)
    assert gap==Q(-174248,13875) and (X,B)==(3543,290)
    assert sum(max(0,27-sum(t)) for t in blocks)*2==324
    print("Layers, excess, margin at each end",n,extra,gap)
    assert 14*Q(11,16)-10-Q(6*7+4*8,16)==-5
    print("Contrast at r=16, t=10, path cost -5")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    check()
