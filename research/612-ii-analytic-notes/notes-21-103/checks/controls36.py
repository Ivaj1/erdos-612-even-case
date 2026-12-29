"""Exact examples for XXXI. An artificial translation is never treated as physical."""
rows=[[1,1,14,13,1,3302,131609,6782,91985,3480,0],[2,1,11,15,1,260,91985,3480,88345,4520,-3302],[3,1,14,13,1,235,88345,4520,85525,4285,-3302],[4,1,12,14,1,1003,85525,4285,72486,6291,-3537],[5,1,10,15,1,170,72486,6291,70106,7141,-3537],[6,1,17,11,1,1190,70106,7141,58206,1,-3367],[7,1,10,15,1,618,58206,1,49554,3091,-5747],[8,1,9,15,1,46,49554,3091,48910,3367,-5129],[9,1,11,14,1,287,48910,3367,45179,4228,-5037],[10,1,9,15,1,162,45179,4228,42911,5200,-4750],[11,1,7,16,1,98,42911,5200,41441,6082,-4426],[12,1,6,17,1,32,41441,6082,40929,6434,-4132],[13,1,8,15,2,412,40929,6434,35573,9318,-4036],[14,2,6,16,2,241,35573,9318,32199,11728,-3212],[15,2,5,17,2,134,32199,11728,30189,13336,-2489],[16,2,7,15,3,76,30189,13336,29277,13944,-2087],[17,3,6,15,3,71,29277,13944,28425,14583,-1935],[18,3,5,16,3,249,28425,14583,25188,17322,-1722],[19,3,4,17,3,77,25188,17322,24110,18323,-975],[20,3,5,15,4,95,24110,18323,23065,19273,-744],[21,4,4,16,4,158,23065,19273,21169,21169,-459]]
def validate(r,word):
    d=27*r-9
    for a in (word,word[::-1]):
        n=len(a)
        u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
        assert min(u)>0 and min(a)>0 and max(a)<=2*d
        c=[(x-1)//p+1 for x,p in zip(a,u)]
        assert max(c)<=2*r
        for i,k in enumerate(c):
            assert a[i]+sum(max(0,a[j]-(2*r-k)*u[j]) for j in (i-1,(i+1)%n))<=k*u[i]
def full(r,A,B):
    return min(A,B)>0 and A+B+9<14*r and A+B+max(A,B)<27*r-9
def runs(r,k):
    c=(27*(r-10000*k)-13)//25
    assert 1<=k and 10000*k<=r<=10010*k and -1<=c<=11*k
    d=27*r-9
    x,L=131609*k+12*c,6782*k+c
    R0=d-2*x-L
    assert 4<=R0<=28
    out=[L]
    lengths=[];gain=0
    for j,v,p,q,w,n,X,B,C,D,_ in rows:
        assert (x,L)==(X*k+12*c*(j==1),B*k+c*(j==1))
        N=n*k+c*(j==1)
        if j==6:
            validate(r,out+[x,d,d]);lengths.append(len(out)+3)
            assert 7*(x+L-6)<90*r+36
            x-=10*N;L-=6*N
            out=[L]
        else:
            gain+=N*(27-p-q-w)
            for i in range(N):
                y=d+p-x-L
                R=x+w-q;z=L+q-p
                assert full(r,x,L) and full(r,R,z) and min(x,L,y,z,R)>0
                assert v*(x+p-1)+p*(L+v-1)<=2*r*v*p
                assert q*(x+p-1)+p*(y+q-1)<=2*r*p*q
                assert q*(z+w-1)+w*(y+q-1)<=2*r*w*q
                out.extend((x,y,z));x,L=R,z
        assert (x,L)==(C*k,D*k)
    validate(r,out+[x,d,d]);lengths.append(len(out)+3)
    assert x==L and gain==2395*k-c>2380*k
    print("rank",r,"k",k,"c",c,"lengths",lengths,"required",gain,"cap",2380*k)

def examples():
    for k in (3,7,12):
        for r,p,q,t in ((7*k+1,17,11,5*k+1),(5*k-1,16,12,3*k),(3*k-4,15,13,k),(k,14,14,1)):
            if r<16:continue
            x=p*t;z=t;L=z+p-q;R=x+1-q;d=27*r-9;y=d+q-x-z
            assert full(r,x,L) and full(r,R,z)
            validate(r,[L,x,y,z,R,d,d])
            if q<14:assert (29-2*q)*(x+z)==(29-q)*((27-2*q)*r+q-9)
    for r in (16,10000):
        d=27*r-9
        validate(r,[1,14,d-1,1,1,d,d])
    for L,x,y,z,R in ((6254,100000,163753,6250,99989),(14405,115200,140402,14400,115191),
                         (6307,113400,150302,6300,113390)):
        validate(10000,[L,x,y,z,R,269991,269991])
    print("all contact and threshold controls passed")
if __name__=="__main__":
    for r,k in ((10000,1),(10010,1),(20007,2)):
        runs(r,k)
    examples()
