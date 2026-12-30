"""Integer checks with the words and paths of CI. No search or graph certificates."""
def c(a,b):return -(-a//b)
def accept(a,t,R):
 d=(3*R-1)*t;n=len(a)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<1 or min(a)<1:return False
 m=[c(x,p) for x,p in zip(a,u)]
 if max(m)>2*R:return False
 for i in range(n):
    if a[i]+sum(max(0,a[j]-(2*R-m[i])*u[j]) for j in (i-1,(i+1)%n))>m[i]*u[i]:return False
 return True



def word(r,seq,H=5,t=10):
    d=t*(3*r-1);v=3*t//2-1;j=d+1-3*H
    out=[]
    for i,(_,a,b,m) in enumerate(seq):
        L=H;X=a+H
        for p,q,w in m:
            z=L+q-p;Y=d+q-X-z
            out.extend((X,Y,z))
            X,L=X+w-q,z
        assert X==H and L==H+b
        out.append(H)
        k,e=divmod(j-b-seq[(i+1)%len(seq)][1],v);assert not e and k>=0
        for _ in range(k):
            out.extend([d+1-H-L,L+v,H]);L+=v
    return out

witnesses={
    10:[[36,58,58,[[9,18,2],[8,17,4],[6,17,6],[4,17,8],[2,18,9]]],[6,64,64,[[11,17,2],[9,17,4],[7,17,5],[5,17,7],[4,17,9],[2,17,11]]]],
    11:[[18,57,57,[[10,17,2],[8,17,4],[5,18,5],[4,17,8],[2,17,10]]],[24,81,81,[[11,17,2],[9,18,3],[7,18,4],[6,17,6],[4,18,7],[3,18,9],[2,17,11]]]],
    12:[[12,97,97,[[13,16,1],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[1,16,13]]],[-12,57,57,[[12,16,2],[8,17,3],[4,20,4],[3,17,8],[2,16,12]]]],
    13:[[15,98,101,[[13,16,1],[10,18,2],[9,17,3],[7,18,4],[5,18,6],[4,18,7],[3,18,9],[2,16,12],[1,16,13]]],[24,97,97,[[13,16,1],[11,17,2],[9,17,3],[7,18,4],[6,17,6],[4,18,7],[3,17,9],[2,17,11],[1,16,13]]],[3,101,100,[[13,16,1],[12,16,2],[9,18,3],[7,18,4],[5,19,5],[4,18,7],[3,19,8],[2,16,12],[1,16,13]]]],
    14:[[24,98,98,[[13,16,1],[10,17,2],[9,17,3],[8,17,4],[5,19,5],[4,17,8],[3,17,9],[2,17,10],[1,16,13]]],[18,88,88,[[13,16,2],[10,17,2],[8,17,3],[6,18,4],[4,18,6],[3,17,8],[2,17,10],[2,16,13]]]],
    15:[[18,98,108,[[11,17,2],[11,16,2],[7,19,3],[6,18,4],[4,19,5],[3,18,7],[3,17,10],[2,16,12],[1,16,13]]],[24,122,118,[[13,16,1],[13,16,2],[10,17,2],[8,18,3],[7,18,4],[6,17,6],[5,17,7],[3,19,7],[2,18,9],[2,16,12],[1,16,13]]]],
    16:[[42,116,116,[[11,17,1],[9,18,2],[9,17,3],[8,17,4],[6,18,5],[5,18,6],[4,17,8],[3,17,9],[2,18,9],[1,17,11]]]],
}



N=range(160,174)
paths=[
    [164,170,-2,[-6,89,73,[[13,16,2],[12,16,2],[11,16,3],[8,17,4],[6,17,6],[5,17,7],[3,17,9],[2,17,11]]]],
    [170,164,2,[6,109,107,[[13,17,1],[11,17,2],[10,17,3],[9,17,4],[7,17,5],[5,18,6],[4,18,8],[3,17,10],[2,17,11],[1,17,13]]]],
    [162,168,-2,[-6,73,89,[[11,17,2],[9,17,3],[7,17,5],[6,17,6],[4,17,8],[3,16,11],[2,16,12],[2,16,13]]]],
    [168,162,2,[6,107,109,[[13,17,1],[11,17,2],[10,17,3],[8,18,4],[6,18,5],[5,17,7],[4,17,9],[3,17,10],[2,17,11],[1,17,13]]]],
    [173,167,2,[6,98,104,[[13,16,1],[10,18,2],[8,18,3],[7,18,5],[5,19,6],[4,17,8],[3,18,9],[2,17,11],[1,16,14]]]],
    [167,165,1,[-12,64,64,[[9,18,2],[8,17,4],[4,21,4],[4,17,8],[2,18,9]]]],
    [165,173,-3,[6,104,98,[[14,16,1],[11,17,2],[9,18,3],[8,17,4],[6,19,5],[5,18,7],[3,18,8],[2,18,10],[1,16,13]]]],
    [160,163,-1,[-3,85,66,[[13,16,2],[12,16,2],[9,17,3],[7,17,5],[6,17,6],[4,18,7],[2,18,9]]]],
    [163,166,-1,[-3,74,91,[[11,17,2],[8,18,3],[7,17,5],[6,17,6],[4,17,8],[3,16,11],[2,16,12],[2,16,13]]]],
    [166,169,-1,[-3,91,74,[[13,16,2],[12,16,2],[11,16,3],[8,17,4],[6,17,6],[5,17,7],[3,18,8],[2,17,11]]]],
    [169,172,-1,[-3,66,85,[[9,18,2],[7,18,4],[6,17,6],[5,17,7],[3,17,9],[2,16,12],[2,16,13]]]],
    [172,160,4,[12,97,97,[[13,16,1],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[1,16,13]]]],
    [164,173,-3,[-9,103,98,[[14,16,1],[11,17,2],[9,18,3],[8,17,4],[5,20,5],[5,18,7],[4,17,9],[2,18,10],[1,16,13]]]],
    [173,168,2,[-9,98,103,[[13,16,1],[10,18,2],[9,17,4],[7,18,5],[5,20,5],[4,17,8],[3,18,9],[2,17,11],[1,16,14]]]],
    [168,171,-1,[-3,65,72,[[9,18,2],[7,18,4],[6,17,6],[5,17,7],[3,17,9],[2,17,11]]]],
    [161,164,-1,[-3,72,65,[[11,17,2],[9,17,3],[7,17,5],[6,17,6],[4,18,7],[2,18,9]]]],
    [171,160,4,[-3,96,97,[[13,16,2],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[1,16,13]]]],
    [172,161,4,[-3,97,96,[[13,16,1],[10,18,2],[9,17,3],[8,17,5],[6,18,6],[5,17,8],[3,17,9],[2,18,10],[2,16,13]]]],
]
def join(x,y,item):
    score,D,E,m=item
    assert (x-5-D)%14==0 and (341-y-E)%14==0
    b=x;l=[]
    while b>D+5:
        l.extend([b,360-b,5])
        b-=14
    assert b==D+5
    L=5
    for p,q,w in m:
       z=L+q-p;Y=350+q-b-z
       l.extend([b,Y,z]);b,L=b+w-q,z
    assert b==5 and L==E+5
    while L<346-y:
       l.extend([5,346-L,L+14]);L+=14
    assert L==346-y
    return l
def road(x,y,b,a):
    assert a[0]==x and a[-1]==346-y and x in N and y in N
    assert b==sum(a)-120*len(a)-115
    u=[1]+[l+t+r-350 for l,t,r in zip([5]+a,a,a[1:]+[5])]+[1]
    aa=[5]+a+[5]
    assert min(u)>=1 and min(aa)>=1 and max(aa)<=700
    J=[c(w,l)for w,l in zip(aa,u)]
    assert max(J)<=24 and max(J[1],J[-2])<=19
    for i in range(1,len(a)+1):
       assert aa[i]+sum(max(0,aa[j]-(24-J[i])*u[j]) for j in (i-1,i+1))<=J[i]*u[i]

def test_prices(r,t,arr,D,phases):
    n=len(arr); d=t*(3*r-1);T=2*r-1;Q=3*t//2;M=d-T*Q
    C=T*(Q+1)
    K=1 if t%2 else 14
    W=2*K-(1-t%2);U=2*C*K;V=3*U-2*C*W
    def a(i):return arr[i%n]
    def u(i):return a(i-1)+a(i)+a(i+1)-d
    def step(i,j):return 3*U*sum(a(z)-t*r for z in range(i+1,j+1))
    def val(i):
       h=M-a(i);x=a(i+1)
       return V*x+W*(x*x-max(x-h,0)**2)
    def use(i):
       return min(val(i),step(i,i+2)+V*(D+1)) if a(i+2)<=D else val(i)
    def bill(i,j,c):return step(i,j)//(3*U)+(use(j)+c)//(3*U)-(val(i)+c)//(3*U)
    marks=[i for i in range(n) if a(i)<=D]
    assert marks and accept(arr,t,r) and max(arr)<=2*d
    jumps=list(zip(marks,marks[1:]+[marks[0]+n]))
    for i,j in jumps:
        if j-i==3:
            assert step(i,j)+val(j)-val(i)>=V*(u(j)-1)
        if j-i==1:
            assert step(i,j)+val(j)>=val(i)
    spaces=[(i,j) for i,j in jumps if j-i>=4]
    if spaces:
        for (_,j),(k,_) in zip(spaces,spaces[1:]+[(spaces[0][0]+n,0)]):
            assert step(j,k)+val(k)>=use(j)
    for phase in phases:
        c0=2*C*3*(phase-5*173) if t==10 else phase
        pieces=[bill(i,j,c0) for i,j in spaces]
        total=sum(arr)-r*t*n
        assert sum(pieces)<=total
        if r==12 and t==10:
            assert [j-i for i,j in spaces]==[16,28]
            assert pieces==[0,0] and total==0
            assert [(a(i+1),a(j+1),step(i,j)//(3*U)) for i,j in spaces]==[(62,284,-79),(102,244,-51)]
        elif t==10:
            assert total==-1 and sum(pieces)==-1
        print('r,t,period,cap,phase,distances,bills,total',r,t,n,D,phase,[j-i for i,j in spaces],pieces,total)
    return [(i,j,step(i,j)+use(j)-val(i),3*U) for i,j in spaces]

for r in witnesses:
    test_prices(r,10,word(r,witnesses[r]),5,[3,10])
for phase in (3,10):
    def price(x):return (5*(x-173)+phase)//14
    slacks=[]
    for x,y,b0,arc in paths:
        a=join(x,y,arc)
        road(x,y,b0,a)
        slacks.append(b0+price(y)-price(x))
    assert min(slacks)==0 and sum(slacks)==1 and slacks[:12]==[0]*12
    print('CI paths,phase,slacks',phase,slacks)

def notch(r,h,p=4,q=15):
    d=27*r-9
    a=h+q-p
    b=d+q-2*a
    z=d+1-a-h
    return [2*d,2*d,z,h,a,b,a,h,z,2*d,2*d]

for r in (30,100):
    for h in (r-1,r-6):
        arr=notch(r,h)
        spaces=test_prices(r,9,arr,h,[0])
        print('Nine. Word, exact numerators and denominators',arr,spaces)
        assert (spaces[0][2]<0)==(h==r-1)
print('Contact, price, gap and phase checks passed.')
