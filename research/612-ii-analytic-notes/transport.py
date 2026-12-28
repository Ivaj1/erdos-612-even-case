"""Erdős 612(ii), t=9. Exact support integration, independent of r.
No floating point, saved table, graph search or calls to external solvers.
All widths in this file are divided by the rank.
"""
from fractions import Fraction as Q
def bends(B):
    return min(Q(13,2)*B,4*B+Q(5,2),Q(11,4)*B+5,2*B+Q(29,4))
def vertices():
    # (eligibility ceiling, density, affine upper bounds on displacement)
    for q in range(14,25):
        h=2*q-27
        for e in range(1,26-q):
            s=27-q-e
            t=Q(h,h+e)
            for w in range(1,s):
                p=s-w
                lim=p*t+bends(w*t)
                ratio=Q(e,3*(q-9)+e)
                if 2*p>=q:
                    yield lim,ratio,((t*(p-w),Q(0)),)
                    continue
                a=q-p
                # x <= p*(Z+h)/a. Eliminate Z against each
                # affine upper bound for the function bends.
                lines=[(Q(p*h,a),Q(0))]
                for k,b in ((Q(13,2),0),(4,Q(5,2)),(Q(11,4),5),(2,Q(29,4))):
                    f=Q(a-p,p+a*k)
                    lines.append((Q(p*h,a)*(1+f)+b*f,f))
                yield lim,ratio,tuple(lines)
controls=tuple(vertices())
def area(u):
    # Rectangles [0,v] x [0,ratio]. Take the area of the union.
    items=[]
    for lim,k,lines in controls:
        if u<=lim:
            v=min(a-b*u for a,b in lines)
            if v>0:items.append((v,k))
    width=Q(0)
    height=Q(0)
    for v,k in sorted(items,reverse=True):
        if k>height:
            width+=v*(k-height)
            height=k
    return width
def entry(s):
    b=max(Q(0),min((s-6)/7,(4*s-33)/15,(3*s-25)/8))
    return s+Q(11,2)*b,(Q(27,2)-s+b/2)/6
nodes=[entry(s) for s in (Q(0),Q(25,3),Q(111,13),Q(141,13),Q(13))]
def spare(u):
    choices=[c+max(Q(0),j-u)/13 for j,c in nodes]
    for (j,c),(k,d) in zip(nodes,nodes[1:]):
        if j<=u<=k:choices.append(c+(d-c)*(u-j)/(k-j))
    return min(choices)
def enclose(delta):
    stack=[(Q(0),Q(37,2))]
    count=0
    while stack:
        u,v=stack.pop()
        if area(u)+delta<=spare(v):
            count+=1
        elif v-u<Q(1,10**7):raise ArithmeticError((u,v,spare(u)-area(u)))
        else:
            m=(u+v)/2
            stack.extend(((u,m),(m,v)))
    return count

def seam_example():
    r=4000
    d=27*r-9
    labels=[(12,14,1)]+[(14,13,1)]*(r//4)+[(13,14,1)]*(9*r//200)+[(9,16,1)]
    x,L=107*r//10,4*r//5
    seq=[2*d,L]
    loss=0
    total=0
    def J4(A,B):
        return 4*A+min(26*B,16*B+10*r,11*B+20*r,8*B+29*r)
    def lit(A,B):
        return A+B+9<14*r and max(A,B)+A+B<d
    for p,q,w in labels:
        z=L+q-p
        R=x+w-q
        y=d+q-x-z
        m=p+q+w-27
        assert lit(x,L) and lit(R,z)
        assert q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w,(p,q,w,x,y,z)
        a=max(0,J4(x,L)-J4(R,z))
        b=max(0,J4(z,R)-J4(L,x))
        loss+=max(0,a+b+22*max(0,R-z-x+L)-52*max(0,m))
        total+=r*m+9-q
        seq+=[x,y,z]
        x,L=R,z
    seq+=[x,2*d]
    n=len(seq)
    u=[seq[i-1]+seq[i]+seq[(i+1)%n]-d for i in range(n)]
    assert min(seq)>0 and max(seq)<=2*d and min(u)>0
    assert u[2:-2]==[k for tri in labels for k in tri]
    for i,A in enumerate(seq):
        k=(A+u[i]-1)//u[i]
        assert k<=2*r
        assert A+sum(max(0,seq[j]-(2*r-k)*u[j]) for j in (i-1,(i+1)%n))<=k*u[i],(i,A,k,u[i])
    assert sum(seq)>9*r*n and total>0
    assert loss>104*(Q(6*r,125)-Q(431,39))
    print("Admissible example: r, layers, scaled loss, r times path cost, period surplus")
    print(r,n,loss,total,sum(seq)-9*r*n)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run Python without -O")
    pieces=enclose(Q(6,125))
    if len(controls)!=286 or pieces!=38 or Q(6*231,125)<=Q(431,39):
        raise ArithmeticError("unexpected support result")
    print(len(controls),"labels,",pieces,"rational intervals, gap at least 6/125")
    print("Hinges:",nodes)
    print("Margin at r=231:",Q(6*231,125)-Q(431,39))
    print("At r=1600 the counted loss must exceed",104*(Q(6*1600,125)-Q(431,39)))
    seam_example()
