# Analytical note C. Integer cross-check. The Lean proof uses no external values.
def raster(b):
    return 4000 if b<=-28 else 3500 if b<=-4 else 3000

def hull(p,q,w,a,b,tail):
    eps=100 if p+q+w<=27 else 1000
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
                if loss==0 and lead<=-raster(b):continue
                h=hull(p,q,w,a,b,tail)
                if not h:continue
                assert loss<=16000 and lead<=11000
                items.append((loss,lead,*h))
    if not tail:
        x=max([(0,0)]+[((s-t*a)//u,(s-t*b)//u)for s,t,u in
                         [(5905000,27500,92),(26225000,137500,339),(3265000,27500,37)]],key=lambda v:(sum(v),v))
        if x[1]<=85000:items.append((0,0,x,(85000,85000)))
        items.append((0,-1000 if b>4 else -4000,(52510,52510),(85000,85000)))
    else:
        items.append((0,0,(0,0),(85000,85000)))
        items.append((0,-1000 if b>4 else -4000,(52510,52510),(85000,85000)))
    return items

def cost(items,c,k,a,b,t,tail=False):
    base=0 if tail else -min(k,raster(b))
    levels={base}
    bars=[]
    for loss,lead,x,y in items:
        rate=max(loss-k,lead)
        if rate<=base:continue
        levels.add(rate);bars.append((x,y,rate))
    bars.sort(key=lambda t:(sum(t[0]),-sum(t[1]),t[:2]))
    total=[(4*c-u)*250000000+base*8500000 for u in (a,b)]
    count=0
    prev=base
    for level in sorted(levels-{base}):
        segments=[]
        for x,y,z in bars:
            if z<level:continue
            if segments and sum(x)<=sum(segments[-1][1]):
                l,r=segments.pop()
                x=tuple(map(min,l,x));y=tuple(map(max,r,y))
            segments.append((x,y))
        count+=len(segments)
        for x,y in segments:
            for i in [0,1]:
                total[i]+=(100*max(0,y[i]-x[i])+1)*(level-prev)
        prev=level
    return count,max(total)

def integer_test():
    cuts=[-56,-28,-21,-10,-6,4,12,24,32,48,68,96,140]
    worst=10**11
    for a,b in list(zip(cuts,cuts[1:]))+[(140,140)]:
        t=51 if b<=12 else 37
        items=sky(a,b,t,a==b)
        cap=40040000000 if t==51 else 35480000000
        prof=[]
        for c,k in [(49,5000),(43,2800),(25,0)]:
            n,h=cost(items,c,k,a,b,t,a==b)
            prof.append((n,cap-h))
            worst=min(worst,cap-h)
        print(a,b,t,len(items),prof)
    print("minimum slack (10^-9) =",worst)
    assert worst>10000000
integer_test()
