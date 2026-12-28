from fractions import Fraction as Q
# All coordinates in units of r, all inequalities for r >= r0.
r0 = 71
gamma = Q(32,5)
P = Q(37,2)
slopes = [(Q(13,2),0),(Q(4),Q(5,2)),(Q(11,4),5),(Q(2),Q(29,4))]
def F(z):
    return min(a*z+c for a,c in slopes)
def tents():
    for q in range(14,25):
        h=2*q-27
        for e in range(1,26-q):
            t=Q(h,h+e)
            for w in range(1,27-q-e):
                p=27-q-e-w
                b=q-p
                a=q-w
                left=p*(h+Q(max(0,9-p),r0))
                right=w*(h+Q(max(0,9-w),r0))
                z=min(p,w)*t
                if q>2*p:z=min(z,left/(q-2*p))
                tau=Q(13,2) if z<=1 else 4 if z<=2 else Q(11,4) if z<=3 else 2
                assert b*tau-a>=gamma*e
                low=[(Q(0),Q(0))]
                high=[(p*t,Q(0))]
                if q>2*p:high.append((left/b,Q(0)))
                if q<=2*p:high.append(((left+(2*p-q)*p*t)/p,Q(0)))
                for v,c in slopes:
                    g=1+v
                    low.append((-c-g*z,Q(1)))
                    high.append(((c+g*p*t)/v,-1/v))
                    if q>2*w:
                        den=q-2*w+g*w
                        low.append(((-c*(q-2*w)-g*right)/den,Q(q-2*w)/den))
                    if q>2*p:
                        den=g*b-(q-2*p)
                        high.append(((c*(q-2*p)+g*left)/den,-Q(q-2*p)/den))
                yield (p*t+F(z),Q(e,a+b),low,high,(p,q,w))
data=list(tents())
def bound(u,div=2,speed=gamma):
    mass=Q(0)
    for j in range(7*div-1,-1,-1):
        l=Q(j,div);h=l+Q(1,div);v=u+speed*mass
        events=[]
        for lim,k,low,high,lab in data:
            if lim<v:continue
            y=h
            for a,b in high:
                y=min(y,a+b*v)
                if y<=l:break
            if y<=l:continue
            x=l
            for a,b in low:
                x=max(x,a+b*v)
                if x>=y:break
            if x<y:
                events.append((x,1,k));events.append((y,-1,k))
        m={Q(0):1};prev=l;area=Q(0)
        for x,s,k in sorted(events):
            area+=(x-prev)*max(m);prev=x
            m[k]=m.get(k,0)+s
            if not m[k]:del m[k]
        mass+=area
    return mass

def cover(goal=Q(203,10),div=5):
    areas={}
    pending=[(Q(0),goal)]
    certified=[]
    while pending:
        l,h=pending.pop()
        if l not in areas:areas[l]=bound(l,div)
        if h+P*areas[l]<=goal:
            certified.append((l,h))
        elif h-l<Q(1,2**16):
            raise ValueError(float(l),float(l+P*areas[l]))
        else:
            mid=(l+h)/2
            pending.extend([(mid,h),(l,mid)])
    return len(certified)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    assert len(data)==286
    assert max(min(a for a,b in hi) for _,_,_,hi,_ in data)==Q(27,4)
    assert max(lim for lim,_,_,_,_ in data)==Q(79,4)
    assert P*bound(Q(0),5,Q(0))<=Q(203,10)
    intervals=cover()
    print(len(data),"local controls,",intervals,"exact intervals")
