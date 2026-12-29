"""Two independent contact projections. Exact controls for Note LXXXVII."""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions.")
# p,q,w,sector for horizontal and vertical speeds, d,u (millionths)
# and duration (ten-millionths). No dependencies or data files.
data = [
    [[8,17,1,3],[10,15,1,2],6004976,12005020,248975],
    [[7,18,1,3],[10,15,1,2],5382528,12278903,47335],
    [[9,15,2,4],[10,15,1,2],5249980,12330981,400313],
    [[9,15,2,4],[9,15,2,4],4489374,12771336,283255],
    [[8,16,2,4],[9,15,2,4],3951179,13082927,167119],
    [[7,16,2,4],[9,15,2,4],3583505,13266769,87932],
    [[8,15,3,4],[9,15,2,4],3482373,13363505,143780],
    [[8,15,3,5],[8,15,3,5],3209149,13521674,427274],
    [[7,15,4,5],[8,15,3,5],2397317,13831458,72200],
    [[6,16,3,5],[8,15,3,5],2260126,13883813,388612],
    [[7,15,4,5],[8,15,3,5],1813212,14165567,59572],
    [[5,17,3,5],[8,15,3,5],1700014,14208767,320893],
    [[7,15,4,5],[8,15,3,5],1282843,14441425,21499],
    [[6,15,4,5],[6,15,4,5],1241983,14457022,131774],
    [[6,15,5,6],[6,15,4,6],1110199,14547791,73931],
    [[5,16,4,6],[6,15,4,6],969718,14573677,554440],
    [[6,15,5,6],[6,15,4,6],332102,14767741,17373],
    [[4,17,4,6],[6,15,4,6],299082,14773832,135250],
    [[5,15,5,6],[7,14,5,6],123246,14821180,123226],
]
rhos = [Q(x,4) for x in (34,26,20,17,16,11,8,6)]
cuts = [Q(x,12) for x in (0,6,8,9,12,18,28,48,100)]
base = [Q(x,16) for x in (0,16,32,41,45,75,103,135)]
top = Q(2569,400)
floor = Q(2401,200)
scale = 10**9
def contact(C,d,u,horizontal):
    p,q,w,i=C
    assert 14<=q<=24 and p>0 and w>0 and p+q+w<27
    l,h=cuts[i:i+2]
    rho=rhos[i];c=base[i];E=2*q-27
    # x = s + t*y in either projection
    s,t = (d,1) if horizontal else (u-c,-rho)
    if horizontal:l=max(l,(u-c-d)/(1+rho))
    else:
        h=min(h,(u-c-d)/(1+rho))
        l=max(l,(u-c-top)/(1+rho))
    for a,b in (((q-p)*t-p,p*E-(q-p)*s), (q-w-w*t,w*(E+s))):
        if a>0:h=min(h,Q(b,a))
        elif a<0:l=max(l,Q(b,a))
        else:assert b>0
    assert l<h,(C,d,u,horizontal,l,h)
    y=Q(8*int((h+l)*scale/16),scale)
    x=s+t*y
    assert 0<y<x and cuts[i]<y<cuts[i+1]
    assert x-y<=top and x+rho*y+c>=floor
    assert x-y>=d and x+rho*y+c>=u
    assert q*x<p*(E+x+y) and q*y<w*(E+x+y)
    assert x+y<14 and 2*x+y<27
    assert x+rho*y+c==x+min(r*y+c0 for r,c0 in zip(rhos,base))
    assert y*scale==int(y*scale) and x*scale==int(x*scale)
    return int(y*scale)
def speed(C):
    p,q,w,i=C
    v=27-p-q-w
    return Q(2*q-p-w,v),(rhos[i]*(q-p)-(q-w))/v
def demo():
    x,y=top,floor
    amount=0
    rows=[]
    for A,B,D,U,T in data:
        d=Q(D,10**6);u=Q(U,10**6);t=Q(T,10**7)
        assert t>0 and 0<d<=x and y<=u
        a=speed(A)[0];b=speed(B)[1]
        x,y=d-a*t,u+b*t
        assert x>0 and y<19 and a>0 and b>0
        row=A+B+[int(d*scale),int(u*scale),T,int(x*scale),int(y*scale)]
        assert x*scale==int(x*scale) and y*scale==int(y*scale)
        for e,f in ((d,u),(x,y)):
            row.extend([contact(A,e,f,True),contact(B,e,f,False)])
        rows.append(row)
        amount+=t
    assert amount==Q(3704753,10**7)>Q(37,100)
    print("segments",len(rows),"duration",amount,"slack",amount-Q(37,100))
    return rows
if __name__=="__main__":
    for row in demo():print(*row)
