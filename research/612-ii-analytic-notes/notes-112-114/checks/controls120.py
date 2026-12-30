"""Independent check on actual cyclic widths of note CXIII. Python 3."""
def ceil(a,b):
    return -(-a//b)

def heights(r,s):
    if r==5:
        if s==3: return [2,3,3,3]
        if 4<=s<=6: return [1,3,2,1]
        if s==7: return [2,1,3,2]
        return [2]*4
    if r==6: return [2,1,1,2,1]
    if r==7: return [2,1,3,1,2,1] if 3<=s<=7 else [2]*6
    if r==8: return [2,2,4,2,2,2,1]
    if r==9: return [2,2,2,1,3,3,4,4]
    raise ValueError(r)

def formula(r,t):
    d=(3*r-1)*t
    M=2*r-1
    H=heights(r,d%M)
    h=H[0]
    m=r-2
    P=[ceil(d-x-(2+i)*(y-x)-min(0,y-x),M) for i,(x,y) in enumerate(zip(H,H[1:]))]
    assert len(P)==m
    T=d+1+2*m-H[-1]-2*sum(P)
    A=T//2
    B=T-A
    u=ceil(A,3)
    w=ceil(B,3)
    U=T-t-2*r+2
    v=max(ceil(d+u-h-A,2*r-3),3*(B+u-h)+h-w-2*U)
    f=U-v
    def arm(x):
        l=[]
        for i,p in enumerate(P):
            l.extend([H[i],d+1-H[i]-x,x+p-1])
            x+=p-1
        return l
    return ([h+v-u,d+u-h-A,A]+arm(A)+[H[-1]]+arm(B)[::-1]+
            [B,d+w-h-B,h+f-w]),T*M-3*d

def check(r,t,a):
    d=(3*r-1)*t
    n=len(a)
    assert n==6*r-5 and r*t*n-sum(a)==1
    assert 1<=min(a)<=max(a)<=2*d
    u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    assert min(u)>=1 and sum(u)-t*n==-3
    k=[ceil(x,y) for x,y in zip(a,u)]
    assert max(k)<=2*r
    contacts=0
    for i in range(n):
        tax=sum(max(0,a[j]-(2*r-k[i])*u[j]) for j in (i-1,(i+1)%n))
        assert a[i]+tax<=k[i]*u[i]
        contacts+=int(tax>0)
    return contacts

if __name__=="__main__":
    for r,b in enumerate((22,30,36,46,54),5):
        residues=set()
        corrections=set()
        paid=set()
        for t in list(range(b,b+4*(2*r-1)))+[10**12+7,10**32]:
            a,C=formula(r,t)
            paid.add(check(r,t,a))
            corrections.add(C)
            residues.add(t*(3*r-1)%(2*r-1))
            if t==b: print("r =",r,"t =",t,"n =",len(a),"widths =",a)
        assert len(residues)==2*r-1
        print("residues",len(residues),"C bounds",min(corrections),max(corrections),
              "positions paying tax",sorted(paid))
    print("All exact cyclic checks passed.")
