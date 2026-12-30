"""Independent arithmetic audit, then direct examples rebuilt from layers."""
from fractions import Fraction as Q
import sweep141 as gen

def read():
    for chunk in gen.PARAMETERS.split('\n\n'):
        key,*rows=chunk.split('\n')
        t,l,s,k,o=map(int,key.split())
        a=[];b=[];offset=[];dr=[];tr=[]
        for i,row in enumerate(rows):
            vals=row.split()
            a.append(tuple(map(int,vals[0:3])));b.append(tuple(map(int,vals[3:6])))
            offset.append(int(vals[6]));dr.append(int(vals[7]))
            rel={}
            for col in vals[8:]:
                j,x=map(int,col.split('='))
                assert 1<=j<=i and j-1 not in rel
                rel[j-1]=x
            tr.append(rel)
        yield t,l,s,k,o,a,b,offset,dr,tr

def vectors(data,s,R=0,col=-1,actual=False):
    t,l,S,k,o,a,b,off,slope,tr=data
    steps=[tuple(x+s*y for x,y in zip(u,v)) for u,v in zip(a,b)]
    T=t+s*(4 if t%2==0 else 6)
    d=(3*(300+R)-1)*T
    z=[];err=[]
    for i,(x,y,m) in enumerate(zip(off,slope,tr)):
        if actual:
            p=sum(err[j]*v for j,v in m.items())
            b0=x+R*y+(p+l//2)//l
            v=(b0+l//2)//l
            err.append(l*v-b0)
        else:
            # Independent coefficient sampling. Counts have common denominator L^2.
            b0=l*(x+R*y)+m.get(col,0)
            v=b0+(l if i==col else 0)+(1 if i+len(a)==col else 0)
        z.append(v)
    J=1 if actual else l*l
    if t==11:
        n=[3*z[0]-J]+z[1:][::-1]
        for j in range(1,len(a)):
            p,q,w=steps[j];rem=(2*q-p-w)%3
            n[0]+=(rem if rem<=1 else -1)*n[j]
    else:
        C=z[::-1] if o else z
        n=[C[0]]+[C[j]-C[j-1] for j in range(1,len(C))]
        if t%2:n[0]-=J*k*s
    return steps,T,d,n,J

def dist(steps,n):return sum((2*q-p-w)*k for (p,q,w),k in zip(steps,n))

def evaluate(data,s,which,R,col):
    steps,t,d,n,B=vectors(data,s,R,col)
    r=300+R
    P=(3*t+1)//2
    # Scale the whole row by 3*L^2. For 11 the separator has denominator three.
    if t==11:H=B*(d+1)-2*dist(steps,n)
    else:
        H=B*((1 if t%2 else t//2)+which*(P-2))*3
        if t%2:n[0]-=H//3
    n=[3*z for z in n];B*=3
    D=dist(steps,n)
    X=H+D;L=H
    profit=0
    for (p,q,w),amt in zip(steps,n):
        assert p>=1 and q>=1 and w>=1 and r*max(p,w)<=2*d
        yield amt-B
        X1=X-amt*(q-w)
        L1=L+amt*(q-p)
        for x,z in [(X,L+B*(q-p)),(X1+B*(q-w),L1)]:
            y=B*(d+q)-x-z
            mode=data[0]
            left=(min(p,q)-1)*abs(q-p) if mode in [11,15,19,27] else q*(p-1)
            right=(min(w,q)-1)*abs(q-w) if mode==17 else q*(w-1)
            yield from (x-B,B*p*r-x,z-B,B*w*r-z,y-B,2*d*B-y,
                        p*(2*r*B*q-y)-q*x-left*B,
                        w*(2*r*B*q-y)-q*z-right*B)
        X,L=X1,L1
        profit+=(3*t-p-q-w)*amt
    assert X==L
    gap=B*(d+1)-3*H-2*D
    yield from (H-B,r*B-H,gap,P*(2*r*B-H)-B*(d+1)+D+2*H,
                (2*r*P-d-P)*B+H,(P-1)*(B*(t-4)+2*profit)-(2*P+1-3*t)*gap)

def audit(data):
    t,l,S,k,o,a,b,off,slope,tr=data
    count=0;mn=10**18
    for side in range(1 if t==11 else 2):
        # Evaluate at 0, 1, K and reconstitute the middle coefficient separately.
        vals=[]
        for s in ([0,1,S] if S else [0]):
            cols=[list(evaluate(data,s,side,R,j)) for R,j in [(0,-1),(1,-1)]+[(0,i) for i in range(2*len(a))]]
            vals.append(list(zip(*cols)))
        for lines in zip(*vals):
            if S:
                a0,a1,aK=lines
                # For q(s)=a+bs+cs^2, S(S-1)*q(1)-q(K)+q(0)
                # is not the required expression. Use K^2*q(1)-(K-1)^2*q(0)-q(K).
                mid=[S*S*v-(S-1)*(S-1)*u-x for u,v,x in zip(a0,a1,aK)]
                terms=(a0,mid,aK)
            else:terms=lines
            for row in terms:
                x,y,*bnd=row
                lo=2*x-l*sum(abs(z-x) for z in bnd)
                assert lo>=0 and y>=x
                if lo>0:mn=min(mn,lo)
                count+=1
    return count,mn

def direct(data,s,r):
    seq,t,d,n,B=vectors(data,s,r-300,actual=True)
    P=(3*t+1)//2
    D=dist(seq,n)
    if t==11:
        H=(d+1-2*D)//3
    elif t%2==1:
        H=1+(d-2*D)%(P-1)
        n[0]-=H
        D=dist(seq,n)
    else:
        H=t//2+(t//2*(d+1-2*D-3*(t//2)))%(P-1)
    k=(d+1-2*D-3*H)//(P-1)
    assert 1<=H<=r and 2*D+3*H+k*(P-1)==d+1 and min(n)>=1 and k>=0
    a=[];u=[]
    x,B=D+H,H
    for row,v in zip(seq,n):
        p,q,w=row
        for _ in range(v):
            z=B+q-p
            a.extend([x,d+p-x-B,z]);u.extend(row)
            B=z;x+=w-q
    assert x==B
    a+=a[::-1];u+=u[::-1];a.append(H);u.append(1)
    b=D+H
    for _ in range(k):
        a.extend([d+1-H-b,b+P-1,H]);u.extend([P,P,1]);b+=P-1
    N=len(a)
    assert N==6*sum(n)+1+3*k
    assert 1<=min(a) and max(a)<=2*d
    U=[a[i-1]+a[i]+a[(i+1)%N]-d for i in range(N)]
    assert U==u and min(u)>0
    ceils=[(x+y-1)//y for x,y in zip(a,U)]
    assert max(ceils)<=2*r
    for i,x in enumerate(a):
        m=ceils[i]
        assert x+sum(max(0,a[j]-(2*r-m)*U[j]) for j in (i-1,(i+1)%N))<=m*U[i]
    assert sum(a)<N*r*t
    return t,r,N,N*r*t-sum(a),H,k

if __name__=='__main__':
    assert __debug__
    gen.proof()
    for data in read():
        print('second',data[0],*audit(data))
        for r,s in [(300,0),(390,data[2]),(1000,data[2]//2)]:
            print('example t r period deficit H k',*direct(data,s,r))
