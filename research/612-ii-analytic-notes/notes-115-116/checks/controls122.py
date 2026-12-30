"""Independent arithmetic checks and source generator for CXV.
Use --paths to regenerate the body of AshPaths.lean. No solver is used.
The witnesses at ten are from CI and the alternating examples from CXIV.
"""
import sys
# Independent exact control of the cyclic optimum using a two-state
# dynamic program, rather than the local assignment used by the theorem.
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



def sides(a,r,t):
    d=t*(3*r-1);n=len(a)
    u=[a[j-1]+a[j]+a[(j+1)%n]-d for j in range(n)]
    k=[c(x,y) for x,y in zip(a,u)]
    def cost(K,x,p):
        return max(0,x-(2*r-K)*p)
    def fits(i,j):
        p=a[i]+2*a[j]-d
        if p<=0:return False
        K=c(a[i],p)
        return K<=2*r and a[i]+2*cost(K,a[j],u[j])<=K*p and cost(k[j],a[i],p)<=cost(k[j],a[i],u[i])
    return [(fits(i,i-1),fits(i,(i+1)%n)) for i in range(n)],u,k
def moment(a,r,t,s):
    n=len(a);A=sum(a)
    H=[(a[0]*n-A)]
    for i in range(n-1):
        H.append(H[-1]+(a[i]+a[i+1])*n-2*A)
    left=min([v for v,(l,w) in zip(H,s) if l],default=float('inf'))
    right=max([v for v,(l,w) in zip(H,s) if w],default=-float('inf'))
    return H,left,right

corridors=[(11,62,27,7,27),(12,74,30,13,30),(16,16,38,54,0)]
def lean_code():
    for r,i,l,j,m in corridors:
        a=word(r,witnesses[r]);n=len(a)
        s,u,k=sides(a,r,10)
        d=30*r-10
        def pt(j):
            i=j%n
            return "⟨%d,%d,%d⟩"%(a[i],u[i],k[i])
        for name,w,v,di in [('L',i,l,1),('R',j,m,-1)]:
            path=name+str(r)
            acc=[0]
            for z in range(v):
                acc.append(acc[-1]+u[(w+di*(3*z+1))%n]+u[(w+di*(3*z+2))%n]-20)
            p=acc.index(min(acc)) if r==12 else 0
            parts=[(0,v,'I','K')] if not p else [(0,p,'I','J'),(p,v,'J','K')]
            for h,mark in [(0,'I'),(v,'K')]+([(p,'J')] if p else []):
                x=w+di*3*h
                print(f'def {path}{mark} : Node:=({pt(x)},{pt(x+di)})')
            q=a[w]+2*a[(w+di)%n]-d
            mirror="⟨%d,%d,%d⟩"%(a[w],q,c(a[w],q))
            print(f'theorem start{path} : safe {r} 10 {path}I := by')
            print(f'  refine ⟨⟨?_,{pt(w+2*di)},?_⟩,{mirror},rfl,?_,?_⟩')
            print(f'  all_goals simp only [{path}I,Check,Good,Large.tax] <;> decide')
            for left,right,first,last in parts:
                u0=path+first;u1=path+last
                print(f'def steps{u0} : Code:=[')
                print(',\n'.join('  ('+','.join(pt(w+di*(3*h+z)) for z in [2,3,4])+')' for h in range(left,right))+']')
                b=2*(acc[right]-acc[left])
                print(f'theorem via{u0} : Trail {r} 10 {u0} {u1} ({b}) := by')
                ini='(start'+path+')' if first=='I' else '(ends via'+path+'I).2'
                print(f'  apply route (s:=steps{u0}) (A:={u0}.1) (X:={u0}.2) (B:={u1}.1) (Y:={u1}.2) ⟨by decide,by decide⟩ (by decide) {ini}')
                print(f'  · refine ⟨?_,{pt(w+di*(3*right+2))},?_⟩')
                print(f'    all_goals simp only [{u1},Check,Good,Large.tax] <;> decide')
                print(f'  · decide +kernel')
            print(f'theorem line{path} : Trail {r} 10 {path}I {path}K ({2*acc[-1]}) :=')
            print('  '+(f'merge via{path}I via{path}J' if p else f'via{path}I'))
        print(f'theorem total{r} : supply {r} 10 L{r}K R{r}K 20 := by')
        print(f'  refine ⟨(ends lineL{r}).2,(ends lineR{r}).2,⟨(ends lineL{r}).2.1.1,(ends lineR{r}).2.1.1,?_,?_⟩,rfl⟩')
        print(f'  all_goals simp only [L{r}K,R{r}K,Check,Good,Large.tax] <;> decide')
def alternating(a,r,t):
    n=len(a);s,u,k=sides(a,r,t)
    a0=[]
    for i in range(n):
        j=(i+3)%n
        flag=('G' if s[i][1] else 'B')+('G' if s[j][0] else 'B')
        a0.append((flag,u[(i+1)%n]+u[(i+2)%n]-2*t))
    assert all(c>=0 for f,c in a0 if f=='GG')
    assert sum(c for f,c in a0)==6*(sum(a)-r*t*n)
    from collections import Counter
    return Counter(f for f,c in a0),[(i,c) for i,(f,c) in enumerate(a0) if f=='BB' and c<0],a0
def paired(a,r,t):
    n=len(a)
    s,u,k=sides(a,r,t)
    c,ids,z=alternating(a,r,t)
    def trail(i,delta):
        # Walk outwards from a safe endpoint of a supply against mixed moves.
        b=0;length=0
        while not s[i][int(delta>0)]:
            j=(i+delta*3)%n
            f,k=z[j if delta<0 else i]
            if f=='BB':
                return b,length,('B',k,i)
            assert f==('GB' if delta<0 else 'BG')
            b+=k;length+=1
            assert length<=n
            i=j
        return b,length,('D',0,i)
    out=[]
    for i,(f,k) in enumerate(z):
        if f=='GG':
            left=trail(i,-1);right=trail((i+3)%n,1)
            out.append((i,k,left,right,k+left[0]+right[0]))
    return out
def alternate(r,m):
    assert m>=1 and r>=407*m+23
    Y=23*r-37*m-23
    a=[Y-1,2*r+1]
    for j in range(m):
        X=2*r+37*(m-j)+16
        Z=2*r+37*j+16
        a.extend((X,Y,Z,X-15,Y-1,Z+22))
    a.extend((2*r+16,23*r+24,2*r-31,2*r+37*m+48))
    return a

def ok(r,t,Y,X,Z):
 y,q=Y;x,p=X;z,s=Z
 if y<1 or q<1 or y>2*(3*r-1)*t or x+y+z!=(3*r-1)*t+q:return False
 k=c(y,q)
 return k<=2*r and y+max(0,x-(2*r-k)*p)+max(0,z-(2*r-k)*s)<=k*q

def trace(a,r,t):
    assert accept(a,t,r)
    n=len(a)
    assert 0<min(a)<=max(a)<=2*t*(3*r-1)
    s,u,k=sides(a,r,t)
    assert all(l or h for l,h in s)
    cnt,issues,steps=alternating(a,r,t)
    for i,b in issues:
        j=(i+3)%n
        assert u[i]+u[j]>=2*t
        d=(3*r-1)*t
        l=max(0,a[i]+2*a[i-1]-d-t)
        h=max(0,a[j]+2*a[(j+1)%n]-d-t)
        assert min(2*t-2,l)+min(2*t-2,h)>=-b
    for i in range(n):
        arr=[a[(i+k)%n] for k in range(4)]
        assert sum(arr)+sum(arr[1:3])-6*t*r==steps[i][1]
        if s[i][1] and s[(i+3)%n][0]:
            assert accept(arr+arr[1:3][::-1],t,r)
    return len(issues)

def branch(r,t,X,Q,Y,Z,B):
    # Written out in the notation of AshExamples. No local search.
    for T,L,R in [(X,Q,X),(Q,X,Y),(Y,Q,Z),(Z,Y,B),(B,Z,Z)]:
        assert ok(r,t,T,L,R)
    x,p=X;a,q=Q;y,v=Y;z,w=Z
    assert x==r*p and a>r*p and p<t
    assert not ok(r,t,(a,p),X,X)
    l=a+2*y-(3*r-1)*t
    assert ok(r,t,(a,l),Y,Y)
    assert max(0,a-(2*r-c(y,v))*l)<=max(0,a-(2*r-c(y,v))*q)
    assert min(2*t-2,l-t)==7>v+w-2*t==6
    print('rejected allocation',r,t,'share 7, supply 6')

def check():
    for r in witnesses:
        a=word(r,witnesses[r]);u=trace(a,r,10)
        z=paired(a,r,10)
        assert 10*r*len(a)-sum(a)==(0 if r==12 else 1)
        print('r',r,'t 10 period',len(a),'deficit',10*r*len(a)-sum(a),'demands',u,'pools',[x[-1] for x in z])
    for r,i,l,j,m in corridors:
        a=word(r,witnesses[r]);n=len(a)
        s,u,k=sides(a,r,10)
        assert (i+3*(l+m+1)-j)%n==0
        result=[]
        for w,v,di in [(i,l,1),(j,m,-1)]:
            acc=[0]
            for b in range(v):
                x=(w+3*b*di)%n
                y=(x+3*di)%n
                assert s[x][int(di>0)] and not s[y][int(di<0)]
                assert a[y]+2*a[(y-di)%n]<=30*r-10
                acc.append(acc[-1]+u[(x+di)%n]+u[(x+2*di)%n]-20)
            assert s[(w+3*v*di)%n][int(di>0)]
            result.append((v,min(acc),acc[-1]))
        assert result=={11:[(27,-86,-10),(27,-79,-3)],12:[(30,-85,-1),(30,-96,-9)],16:[(38,-112,-8),(0,0,0)]}[r]
        left=(i+3*l)%n
        assert u[(left+1)%n]+u[(left+2)%n]-20==10
        cap=10+sum(x[-1] for x in result)
        assert cap=={11:-3,12:0,16:2}[r]
        print('mixed trails',r,result,'shared',cap)
    for m in [1,5,20,100]:
        r=407*m+23;a=alternate(r,m)
        assert trace(a,r,9)>=0 and sum(a)-9*r*len(a)==24*m+34
        print('CXIV',r,'t 9 period',len(a),'surplus',24*m+34)
    for r,t in [(16,9),(12,10)]:
        trace([r*t]*3,r,t)
    branch(16,9,(128,8),(175,12),(132,8),(124,16),(183,8))
    branch(12,10,(108,9),(143,13),(112,9),(104,17),(151,9))
    print('All exact checks passed.')

if __name__=='__main__':
    if '--paths' in sys.argv:lean_code()
    else:check()
