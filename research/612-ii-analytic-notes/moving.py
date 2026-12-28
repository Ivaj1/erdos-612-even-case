"""Support comparison for the two further transport results.
Uses only the label family and functions defined in transport.py.
All endpoints, densities and integrals are fractions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from transport import area as static, controls, nodes as original

gamma=Q(32,5)
cuts=[Q(j,3) for j in reversed(range(22))]
negative=[(Q(0),Q(9,4)),(Q(15,2),Q(1)),(Q(155,12),Q(67,72))]

def check_drift():
    checked=0
    for q in range(14,25):
        h=2*q-27
        for e in range(1,26-q):
            s=27-q-e
            for w in range(1,s):
                p=s-w
                a,b=q-w,q-p
                bound=Q(w*h,h+e)
                if 2*p<q:
                    bound=min(bound,Q(p*h,q-2*p)+
                              Q(max(0,b*(b-11)-p*(q-9)),500*(q-2*p)))
                slope=Q(13,2) if bound<=1 else Q(4) if bound<=2 else Q(11,4) if bound<=3 else Q(2)
                assert min(slope*b-a,slope*min(b,11))>=gamma*e
                checked+=1
    return checked

@lru_cache(None)
def advance(u,l,h):
    items=[]
    for lim,k,lines in controls:
        if u<=lim:
            v=min(a-b*u for a,b in lines)
            if v>l:items.append((min(h,v),k))
    width=Q(0)
    height=Q(0)
    for v,k in sorted(items,reverse=True):
        if k>height:
            width+=(v-l)*(k-height)
            height=k
    return width
@lru_cache(None)
def moving(u):
    mass=Q(0)
    for l,h in zip(cuts[1:],cuts):
        mass+=advance(u+gamma*mass,l,h)
    return mass

def spare(u,nodes,rate):
    choices=[c+max(Q(0),j-u)*rate for j,c in nodes]
    for (j,c),(k,d) in zip(nodes,nodes[1:]):
        if j<=u<=k:choices.append(c+(d-c)*(u-j)/(k-j))
    return min(choices)

def enclose(area,nodes,rate,delta):
    # Use the LEFT endpoint as a fixed lower bound on the whole subinterval.
    # No monotonicity of the moving upper sum is assumed.
    stack=[(Q(0),nodes[-1][0])]
    count=0
    while stack:
        u,v=stack.pop()
        if area(u)+delta<=spare(v,nodes,rate):
            count+=1
        elif v-u<Q(1,10**7):raise ArithmeticError((u,v))
        else:
            m=(u+v)/2
            stack.extend(((u,m),(m,v)))
    return count

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run Python without -O")
    assert max(min(a for a,b in lines) for _,_,lines in controls)==Q(27,4)
    assert check_drift()==len(controls)==286
    assert static(Q(0))+Q(1,40)<=spare(Q(0),original,Q(2,37))
    assert Q(13*71,100)>Q(475,52)
    assert Q(500,40)>Q(11,3)+4+Q(121,26)
    print("All interior mixtures from r=71, intervals:",
          enclose(static,negative,Q(2,61),Q(13,100)))
    print("Moving threshold from r=500, slope checks:",len(controls),"intervals:",
          enclose(moving,original,Q(2,37),Q(1,40)))
    print("Displacement strips:",len(cuts)-1)
