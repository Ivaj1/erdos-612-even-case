"""Exact independent examples for the semigroup in the marked channel."""
def expand(v):
    e=v%2
    b=2*(v-75*e)%7
    a=(v-75*e-18*b)//14
    assert 14*a+18*b+75*e==v
    if a<0:return None
    return a,b,e

def word(r,k=None):
    touch=k is None
    n=0 if touch else k+1
    shift=0 if touch else 150+336*n
    abc=expand(r-188-shift)
    if abc is None:return None
    a,b,e=abc
    D=(r+4+e)//2
    C=r-8+12*D
    d=27*r-9
    A=[D+1-7*n]
    kinds=[]
    def add(x,p,q,w):
        B=A[-1]
        y=d+p-x-B
        z=B+q-p
        if kinds:assert A[-3]+kinds[-1][2]-kinds[-1][1]==x
        A.extend([x,y,z]);kinds.append((p,q,w))
    for j in range(n,0,-1):add(C+12+15*j,9,16,1)
    add(C+12,14,13,1)
    if touch:add(C,9,16,1)
    A.extend([C-15 if touch else C,d])
    N=len(A)
    u=[A[i-1]+A[i]+A[(i+1)%N]-d for i in range(N)]
    assert min(u)>0 and 1<=min(A) and max(A)<=2*d
    ceil=[(x+p-1)//p for x,p in zip(A,u)]
    assert max(ceil)<=2*r
    for i,x in enumerate(A):
        assert x+sum(max(0,A[j%N]-(2*r-ceil[i])*u[j%N]) for j in (i-1,i+1))<=ceil[i]*u[i]
    for i in range(len(kinds)+1):
        x,B=A[3*i+1],A[3*i]
        assert x+B+9<14*r and x+B+max(x,B)<d
    for i,g in enumerate(kinds):
        assert tuple(u[3*i+1:3*i+4])==g
    assert sum(sum(g)-27 for g in kinds)==(0 if touch else -k)
    total=sum(A)-9*r*N
    assert total>0
    return N,total,A

assert expand(169) is None and expand(170)==(7,4,0)
for k in [None,0,1,2,10,81]:
    start=188 if k is None else 674+336*k
    assert word(start-1,k) is None and word(start+169,k) is None
    for v in [0,14,18,75,107,150,170,171,9001]:
        N,s,A=word(start+v,k)
        if not v:
            print('touch' if k is None else 'loss '+str(k),'rank',start,'period',N,'whole word surplus',s)
            if len(A)<=12:print(A)
print('All example words have all contacts and positive whole-cycle balances.')
