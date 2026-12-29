"""Arithmetic of the formula and direct checks for the three-colour parameter r=3."""
if not __debug__:raise RuntimeError('Assertions must be enabled.')
def c(a,b):return -(-a//b)
def formula(t):
    assert t>=32 or t in (22,27,29,30)
    d=8*t
    P,l=divmod(d,5)
    n=2 if t<=30 else 3 if t<=36 else 4
    first=l==4 and t<43
    H=[1,max(1,l),max(1,l),min(3,max(1,l))]
    h=[1,c(H[1],2),c(H[2],3),c(H[3],2)]
    Ps=[P,P,P+(l==4)]
    if first:H,h,Ps=[2,1,1,2],[2,1,1,1],[P+1,P+1,P]
    B=2*t+n;u=c(B,2)
    A=d+sum(h)-H[3]-sum(Ps)-B
    p=max(c(A,2),c(d+3*H[0]-4*A,5))
    v=max(c(d-H[3]-B+u,4),c(2*B+u-H[3],3))
    X=A;arc=[H[0]]
    for i in range(3):
        W=d+h[i]-H[i]-X
        X+=Ps[i]-h[i]
        arc.extend([W,X,H[i+1]])
        j=5-i
        q=Ps[i]+H[i+1]-H[i]
        assert W<=j*Ps[i] and X<=(7-j)*q
        assert W+X<=min(j*Ps[i]+(6-j)*q,(j-1)*Ps[i]+(7-j)*q)
    assert X+B+H[3]==d+h[3]
    side=[B,d+u-H[3]-B,H[3]+v-u]
    a=[A,d+p-A-H[0],A]+arc+side+side[::-1]+arc[::-1]
    assert sum(a)-87*t==t-A-2*B+p+2*v-H[0]+2*sum(h)<0
    return a

def verify(t,a):
    N=len(a)
    u=[a[i-1]+a[i]+a[(i+1)%N]-8*t for i in range(N)]
    assert min(a)>=1 and max(a)<=16*t and min(u)>0
    m=[c(x,b)for x,b in zip(a,u)]
    assert max(m)<=6
    for i in range(N):
        tax=sum(max(0,a[j]-(6-m[i])*u[j]) for j in (i-1,(i+1)%N))
        assert a[i]+tax<=m[i]*u[i]
    S=sum(a)-N*3*t
    assert 3*S==sum(u)-t*N<0
    return t,N,S,max(m),sum(m[i]+m[i-1]>6 for i in range(N))

if __name__=="__main__":
    print('t period width_balance max_count overloaded_pairs')
    for t in (22,27,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,58,66,1001,10**18+3):
        print(*verify(t,formula(t)))
    print('individual words')
    print(*verify(24,[32,176,28,2,164,64,2,127,101,2,90,138,2,53,164,16,20,166,48,2,143,85,2,106,122,2,69,160,1]))
    print(*verify(26,[112,2,95,153,1,55,180,18,19,181,53,1,155,93,2,114,132,4,74,167,9,37,181,35,10,168,72,4,134]))
    print(*verify(28,[2,163,104,1,120,147,2,76,184,10,35,197,41,7,180,82,3,141,125,2,98,168,3,55,195,22,20,192,60]))
    print(*verify(31,[44,220,38,12,204,83,3,164,130,3,116,179,2,68,212,21,26,214,62,3,185,109,3,137,157,3,90,200,8]))
    print(*verify(31,[2,212,84,1,164,132,2,115,181,1,67,214,21,24,216,62,1,186,110,2,137,159,1,89,208,1,40,227,38,2,210,86,1,162,134,2,113,183,1,65,215,22,22,215,65,1,183,113,2,134,162,1,86,210,2,38,227,40,1,208,89,1,159,137,2,110,186,1,62,216,24,21,214,67,1,181,115,2,132,164,1,84,212,2,36,232,36]))
