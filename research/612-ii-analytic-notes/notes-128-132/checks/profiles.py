"""Third profile check. Only the proposed updates come from the sweep programs.
The 2D and 3D polyhedra, slopes, entry tests and integrals are reconstructed here.
"""
from itertools import combinations, product
from fractions import Fraction as Q
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import runpy
from math import gcd

if not __debug__:
    raise SystemExit("Enable assertions")
ROOT = Path(__file__).resolve().parent
N = 100000
NN = N*N


def clip(poly, face):
    # Convex polygon in homogeneous integer coordinates (d,Y,denominator).
    a,b,c = face
    ans = []
    if not poly:
        return ans
    x,y,t = poly[-1]
    f = a*x + b*y - c*t
    for X,Y,T in poly:
        F = a*X + b*Y - c*T
        if f*F < 0:
            u,v,d = f*X-F*x, f*Y-F*y, f*T-F*t
            div = gcd(u,v,d)*(1 if d > 0 else -1)
            ans.append((u//div, v//div, d//div))
        if F <= 0:
            ans.append((X,Y,T))
        x,y,t,f = X,Y,T,F
    return ans


def base(t,r,p,q,w,top):
    # Pointwise pair constraints before introducing a profile.
    u,v = q-w,q-p
    h = 14 if t==9 else 12
    poly = [(0,0,1),(h,0,1),(0,h//2,1)]
    for k,dx in [(p,v),(w,-w)]:
        cor = max(0,k*(t-k),k*(t-q)-u*v)
        poly = clip(poly,(dx*r,(q-2*k)*r,k*(2*q-3*t)*r+cor))
    poly = clip(poly,(N,0,top))
    if poly:
        span = [Q(x*N,d) for x,y,d in poly]
        return min(span),max(span),poly


def projection(t,shape,old):
    left,right,poly = shape
    a,b = (2,15) if t==9 else (1,5)
    for lo,hi,k,c in old:
        if lo>=right or hi<=left:
            continue
        zone = clip(clip(poly,(-N,0,-lo)),(N,0,hi))
        region = clip(zone, ((k-a*N)*N,-b*NN,-c))
        if region:
            xs = [Q(x*N,d) for x,y,d in region]
            yield min(xs),max(xs)


def verts(rows):
    # Vertices in coordinates (d,Y,e). Keep degenerate feasible intersections.
    for (a,b,c,k),(d,e,f,l),(g,h,i,m) in combinations(rows,3):
        A,B,C = e*i-f*h, f*g-d*i, d*h-e*g
        det = a*A+b*B+c*C
        if not det:
            continue
        x = k*A+l*(c*h-b*i)+m*(b*f-c*e)
        y = k*B+l*(a*i-c*g)+m*(c*d-a*f)
        z = k*C+l*(b*g-a*h)+m*(a*e-b*d)
        if det < 0:
            x,y,z,det = -x,-y,-z,-det
        if all(u*x+v*y+w*z <= b*det for u,v,w,b in rows):
            yield Q(N*x,det)


def at7(p,q,w):
    u,v = q-w,q-p
    return [(0,0,39,1), (0,0,-63,-1), (0,-1,1,0), (-1,-1,u+1,0),
            (v,q-2*p,p*(14+p-2*q),p*(2*q-21)),
            (-w,q-2*w,w*(14+p-2*q)+q*v,w*(2*q-21))]


def origins(rows,old):
    end = 505000
    y = old[-1][2]*end + old[-1][3]
    # Above U, move the 0.6(d-U) correction to the profile side.
    for lo,hi,k,c in old+[(end,10*N,-60000,y+60000*end)]:
        space = rows + [(-N,0,0,-lo),(N,0,0,hi),((k-N)*N,-6*NN,0,-c)]
        xx = list(verts(space))
        if xx:
            yield min(xx),max(xx)


def directions(t,r,top):
    # No prefilter by the size or sign of a required slope.
    cap = {7:21,8:26,9:30}[t]
    for p,q,w in product(range(1,cap+1), repeat=3):
        m = p+q+w-3*t
        if p+q+w > cap:
            continue
        if t==7 and q<11:
            continue
        if t==8 and (q<10 or (m<=1 and q<11) or (m<=0 and q<13)):
            continue
        if t==9 and (q<11 or (m<=1 and q<12) or (m<=0 and q<14)):
            continue
        s = 2*q-p-w
        assert 0 < s <= 54
        u,v = q-w,q-p
        f = {7:u-5*v, 8:u-4*v, 9:2*u-13*v}[t]
        shape = at7(p,q,w) if t==7 else base(t,r,p,q,w,top)
        yield m,s,f,shape


def dominates(lines,left,right):
    # If max of the affine differences is ever strictly negative, all lines
    # must be negative on a common open interval. The domain has positive length.
    assert left < right
    a,b = left,right
    for m,v in lines:
        if m > 0:
            b = min(b,-v/m)
        elif m < 0:
            a = max(a,-v/m)
        elif v >= 0:
            return
    assert a>=b, (lines,a,b)


def entry(t,r,old,steps,C,theta):
    if t==7:
        assert C+sum(f*(y-x) for x,y,g,f in steps)==1365*NN//100
        return
    if t==8:
        assert C+sum(f*(y-x) for x,y,g,f in steps)<=1319*NN//100
    else:
        loss = Q(198,360) if r==360 else Q(216,390)
        c37 = Q(35659,1000)-loss
        ct = c37 if theta==37 else Q(1007,25)-(Q(273,360) if r==360 else Q(297,390))
        h = Q(999,25)-loss
        z = Q(theta,37)
        beta = 1-Q(2,5)*z
        w = 3 if theta==37 else 4
        rate = Q(54,25)
    A = 0
    for x,y,g,f in steps:
        slope = Q(f,N)
        intercept = Q(C+A-x*f,NN)
        for lo,hi,k,b in old:
            l,u = Q(max(x,lo),N),Q(min(y,hi),N)
            if l>=u:
                continue
            k,b = Q(k,N),Q(b,NN)
            if t==8:
                a,c = -Q(4,11)-slope,Q(153,10)-intercept
                dominates([(a,c),(a+Q(39,100)*(k-1),c+Q(39,100)*b)],l,u)
            else:
                flat = -slope,ct-intercept
                dominates([flat,(-w-slope,ct+w*(Q(17,2)-Q(18,r))-intercept)],l,u)
                for_k = (beta*k-z*rate-slope, z*h+beta*b-intercept)
                at_cut = ((Q(5,3)*beta-z)*rate-slope,z*h+beta*Q(5,3)*(c37-h)-intercept)
                dominates([flat,for_k,at_cut],l,u)
                if f<0 and u>Q(127,20)-Q(54,r):
                    # For every interior point the left side is then larger.
                    assert 11*(k*u+b) >= 37*u-54+Q(103*54,r)
        A += (y-x)*f


def verify(num,t,r,top,schedule,total_cells,max_pieces,goal):
    old_state = [(0,top,0,0)]
    shapes = list(directions(t,r,top))
    joined = biggest = count = 0

    def test(old,theta,C,ins,new):
        nonlocal old_state,joined,biggest,count
        assert old==old_state and theta==schedule[count] and type(C)==int
        count += 1
        last = M = A = 0
        cells,profile = [],[]
        for x,y,g,f,M0,A0 in ins:
            assert all(type(z)==int for z in (x,y,g,f,M0,A0))
            assert last==x<y<=top and (M0,A0)==(M,A)
            if t==9:
                assert 0<=37*g<=16*theta*N and -4*N<=f and 37*f<=(407+16*(theta-37))*N
            elif t==8:
                assert 0<=g<=6*N and -130000<=f<=6*N
            else:
                assert 0<=g<=8*N and -N<=f<=8*N
            if t!=7:
                assert -6*N<=f-g<=0
            k,b = f-g,C+A-M-x*(f-g)
            for parts,params in [(cells,(g,f)),(profile,(k,b))]:
                if parts and parts[-1][2:]==params:
                    parts[-1] = (parts[-1][0],y,*params)
                else:
                    parts.append((x,y,*params))
            M += (y-x)*g
            A += (y-x)*f
            last = y
        assert last==top and new==profile
        joined += len(cells)
        biggest = max(biggest,len(profile))
        entry(t,r,old,cells,C,theta)
        for m,s,raw,shape in shapes:
            if not shape:
                continue
            bad = [(x,y) for x,y,g,f in cells
                   if s*g < -theta*m*N or s*f < (raw-theta*m)*N]
            if bad:
                ranges = origins(shape,old) if t==7 else projection(t,shape,old)
                for lo,hi in ranges:
                    if t==7:
                        lo -= Q(s*N,39)
                    for x,y in bad:
                        assert max(lo,x)>=min(hi,y), (t,count,lo,hi,x,y,m,s)
        old_state = profile

    with redirect_stdout(StringIO()):
        runpy.run_path(str(ROOT / f"sweep{num}.py"))["proof"](emit=test)
    assert (count,joined,biggest)==(len(schedule),total_cells,max_pieces), (count,joined,biggest)
    if t==7:
        losses = [shape for m,s,raw,shape in shapes if m<0]
        assert len(shapes)==165 and len(losses)==120
        for rows in losses:
            assert not list(origins(rows,old_state))
        result = "no point for any of the 120 loss directions"
    else:
        weight = 5 if t==9 else Q(3,2)
        low = min(Q(k*x+b,NN)+weight*Q(x,N) for l,h,k,b in old_state for x in (l,h))
        assert low==goal and low>(Q(125,2) if t==9 else 18)
        result = f"final minimum {low}"
    print(f"{num} t={t} r>={r} updates={count} slope cells={joined} max pieces={biggest} {result}")


if __name__=="__main__":
    verify(135,9,390,850000,[37]*74+[51]*24,1966,27,Q(126263885927,2000000000))
    verify(136,8,115,560000,[15]*80,1324,20,Q(1801665573,100000000))
    verify(138,9,360,850000,[37]*86+[51]*25,2232,27,Q(126666903557,2000000000))
    verify(139,7,40,505000,[20]*17,161,17,None)
