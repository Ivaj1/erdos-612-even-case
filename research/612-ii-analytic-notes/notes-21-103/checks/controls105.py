"""Exact affine majorants for the three planes. No input and no range certificates."""
from fractions import Fraction as Q

if not __debug__: raise RuntimeError('Assertions must be enabled.')
D=Q(17,2)
PLANES=((Q(49),Q(5)),(Q(43),Q(14,5)),(Q(25),Q(0)))
BREAKS=[Q(-5,4),*map(Q,(1,3,6,8,12,17,24,35))]

def forms(p,q,w,tail=False):
    """Eliminate Y. A row is A*d + B*Y <= C + E*a."""
    m=p+q+w-27
    eps=Q(1,500) if m<=0 else Q(1,10)
    rows=[(0,-1,0,0),(1,0,D,0),(-1,0,0,0),
          (q-p,q-2*p,p*(2*q-27)+eps,0),(-w,q-2*w,w*(2*q-27)+eps,0)]
    if not tail: rows.extend((-2-k,-15,-c,1) for c,k in PLANES)
    walls=[(A,C,E) for A,B,C,E in rows if B==0]
    for A,B,C,E in rows:
        if B<=0: continue
        for a,b,c,e in rows:
            if b<0: walls.append((a*B-A*b,c*B-C*b,e*B-E*b))
    low=[];high=[]
    for A,C,E in walls:
        if A==0:
            assert E>=0
            if C<0:
                if E==0: return None
                raise AssertionError('horizontal activation')
        else:
            (low if A<0 else high).append((Q(C,A),Q(E,A)))
    assert all(v<=0 for _,v in low) and all(v>=0 for _,v in high)
    return low,high

def height(q,w,m,t):
    s=3*q-27-m
    p=27+m-q-w
    assert 0<s<=54
    return max(0,Q(-t*m,s)),Q(-t*m+2*(q-w)-13*(q-p),s)

def data(t,tail=False):
    upper=Q(3) if t==51 else Q(35)
    result=[]
    for q in range(11,29):
        for m in range(max(q-25,2 if q==11 else 1 if q<=13 else -11),4):
            for w in range(1,27+m-q):
                p=27+m-q-w
                M,f=height(q,w,m,t)
                if M==0 and f<=-3: continue
                z=forms(p,q,w,tail)
                if not z: continue
                lo,hi=z
                if max(u+upper*v for u,v in lo)>min(u+upper*v for u,v in hi): continue
                assert M<=16 and f<=11 and (m<0 or f<=0)
                result.append((M,f,lo,hi))
    if not tail:
        lo=[(Q(0),Q(0))]+[((11*c+54-Q(11,20))/(37+11*k),-11/(37+11*k)) for c,k in PLANES]
        result.append((Q(0),Q(0),lo,[(D,Q(0))]))
        for z,f in [(3751,-2),(5251,-1)]:
            result.append((Q(0),Q(f),[(Q(z,1000),Q(0))],[(D,Q(0))]))
    return result

def interval(a,b,lo,hi):
    if max(u+b*v for u,v in lo)>min(u+b*v for u,v in hi):return None
    def edge(y):
        u,v=y
        return u+a*v,u+b*v
    l0,l1=max(map(edge,lo),key=lambda z:(sum(z),z))
    h0,h1=min(map(edge,hi),key=lambda z:(sum(z),z))
    return l0,h0,l1,h1

def widths(rows):
    # Connected groups at the midpoint. Empty midpoint intervals are allowed.
    groups=[]
    for l,h,L,H in sorted(rows,key=lambda t:(t[0]+t[2],-t[1]-t[3],t)):
        if groups and l+L<=groups[-1][1]+groups[-1][3]:
            a,b,c,d=groups.pop()
            groups.append((min(l,a),max(h,b),min(L,c),max(H,d)))
        else:groups.append((l,h,L,H))
    return tuple(sum(max(0,z[i+1]-z[i]) for z in groups) for i in [0,2])

def price(a,b,c,k,items,tail=False):
    z=Q(0) if tail else -min(3,k)
    values=[(z,None)]
    for M,f,lo,hi in items:
        h=max(M-k,f)
        if h<=z: continue
        cut=interval(a,b,lo,hi)
        if cut:values.append((h,cut))
    levels=sorted(set(h for h,row in values),reverse=True)
    total=[c-a+z*D,c-b+z*D]
    rows=[]
    for u,v in zip(levels,levels[1:]):
        rows.extend(row for h,row in values if h==u)
        m,n=widths(rows)
        total[0]+=(u-v)*m
        total[1]+=(u-v)*n
    return total

def display(q):
    return str(Q((q*10**5//1),10**5))

def check():
    for t in (51,37):
        items=data(t)
        print('price',t,'active candidates',len(items))
        for a,b in zip(BREAKS,BREAKS[1:]):
            if (t==51)!=(b<=3):continue
            u=max(max(price(a,b,c,k,items)) for c,k in PLANES)
            cap=Q(401,10) if t==51 else Q(178,5)
            assert u+Q(1,100)<cap
            print(a,b,'strict bound below target by',display(cap-u-Q(1,100)))
    items=data(37,True)
    u=max(max(price(Q(35),Q(35),c,k,items,True)) for c,k in PLANES)
    assert u<Q(33)
    print('tail strictly below 33')

# Independent fixed point verification. Positions use units of 1/10000,
# prices units of 1/1000, and the parameter uses quarters.
def hull(p,q,w,a,b,tail):
    eps=20 if p+q+w<=27 else 1000
    x=p*(2*q-27)*10000+eps
    y=w*(2*q-27)*10000+eps
    sides=[(0,-1,0,0),(q-p,q-2*p,x,x),(-w,q-2*w,y,y)]
    if not tail:
        for i,j,z,h in [(-7,-15,-490000,2500),(-24,-75,-2150000,12500),(-2,-15,-250000,2500)]:
            sides.append((i,j,z+h*a,z+h*b))
    caps=[(i,x,y)for i,j,x,y in sides if not j]
    for i,j,x,y in sides[1:3]:
        if j<=0:continue
        for k,l,c,d in sides:
            if l<0: caps.append((k*j-i*l,c*j-x*l,d*j-y*l))
    ll=[(0,0)];hh=[(85000,85000)]
    for i,x,y in caps:
        if i==0:
            if y<0:return None
            assert x>=0
        elif i>0:hh.append((-(-x//i),-(-y//i)))
        else:ll.append((x//i,y//i))
    if max(z[1] for z in ll)>min(z[1] for z in hh):return None
    return max(ll,key=lambda v:(sum(v),v)),min(hh,key=lambda v:(sum(v),v))

def sky(a,b,t,tail=False):
    items=[]
    for p in range(1,19):
        for w in range(1,20-p):
            for q in range(11,31-p-w):
                m=p+q+w-27
                if q==11 and m<2 or q<=13 and m<1:continue
                s=2*q-p-w
                loss=max(0,-(1000*t*m//s))
                lead=-(1000*(t*m-2*(q-w)+13*(q-p))//s)
                if loss==0 and lead<=-3000:continue
                h=hull(p,q,w,a,b,tail)
                if not h:continue
                assert loss<=16000 and lead<=11000
                items.append((loss,lead,*h))
    if not tail:
        x=max([(0,0)]+[((s-t*a)//u,(s-t*b)//u)for s,t,u in
                         [(5924500,27500,92),(26322500,137500,339),(3284500,27500,37)]],key=lambda v:(sum(v),v))
        if x[1]<=85000:items.append((0,0,x,(85000,85000)))
        items.append((0,-1000,(52510,52510),(85000,85000)))
        items.append((0,-2000,(37510,37510),(85000,85000)))
    return items

def cost(items,c,k,a,b,t,tail=False):
    base=0 if tail else -min(k,3000)
    levels={base}
    bars=[]
    for loss,lead,x,y in items:
        rate=max(loss-k,lead)
        if rate<=base:continue
        levels.add(rate);bars.append((x,y,rate))
    bars.sort(key=lambda t:(sum(t[0]),-sum(t[1]),t[:2]))
    total=[(4*c-u)*2500000+base*85000 for u in (a,b)]
    prev=base
    for level in sorted(levels-{base}):
        segments=[]
        for x,y,z in bars:
            if z<level:continue
            if segments and sum(x)<=sum(segments[-1][1]):
                l,r=segments.pop()
                x=tuple(map(min,l,x));y=tuple(map(max,r,y))
            segments.append((x,y))
        for x,y in segments:
            for i in [0,1]:
                total[i]+=max(0,y[i]-x[i])*(level-prev)
        prev=level
    return max(total)
def integer_test():
    cuts=[-5,4,12,24,32,48,68,96,140]
    for a,b in list(zip(cuts,cuts[1:]))+[(140,140)]:
        t=51 if b<=12 else 37
        items=sky(a,b,t,a==b)
        cap=401000000 if t==51 else 356000000
        h=max(cost(items,c,k,a,b,t,a==b)for c,k in [(49,5000),(43,2800),(25,0)])
        print(a,b,len(items),h,cap-h)
        assert cap-h>=800000
if __name__=='__main__':
    check()
    print('left*4, right*4, retained, integer cost, margin')
    integer_test()
