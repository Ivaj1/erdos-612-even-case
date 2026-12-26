"""Independent integer check for the two cut surfaces. No external dependencies."""
from collections import Counter
import json
from pathlib import Path

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])

def meet(forms):
    # The forms are values on the three vertices. In barycentric coordinates
    # their scalar products with the coordinate vector must be nonnegative.
    # Any nonempty compact intersection has a vertex at two active lines.
    lines = [(1,0,0),(0,1,0),(0,0,1)]+forms
    for i,(a,b,c) in enumerate(lines):
        for d,e,f in lines[:i]:
            X,Y,Z = b*f-c*e,c*d-a*f,a*e-b*d
            if X+Y+Z<0:
                X,Y,Z=-X,-Y,-Z
            if X<0 or Y<0 or Z<0 or X+Y+Z==0:
                continue
            if all(A*X+B*Y+C*Z>=0 for A,B,C in forms):
                return True
    return False

def verify(data,t=8):
    assert __debug__ and t in (8,9)
    D,U = data['unit'],data['cutoff']
    assert all(type(x) is int for x in (D,U)) and D>0 and U>=27
    if t==8:
        K = data['height']
        assert type(K) is int and 23*D<=2*K and 25*K<=292*D
        r = 193
    else:
        r = 3000
        assert data['r']==r
    H0=3*r-1
    V = data["vertices"]
    faces = data["faces"]
    assert V and faces and len({(x,z) for x,z,h in V})==len(V)
    for x,z,h in V:
        assert all(type(v) is int for v in (x,z,h))
        assert x>=z>=0
        assert x!=z or h==0
        if t==8:
            assert 8*abs(h)<=K-x-z
        else:
            assert 3000*(8*abs(h)+x+z)<=(14*3000-133)*D
            assert 3000*(16*abs(h)+2*x+z)<=(27*3000-122)*D
    edges = Counter()
    area = 0
    for i,j,k in faces:
        assert all(type(v) is int and 0<=v<len(V) for v in (i,j,k))
        det = orient(V[i],V[j],V[k])
        assert det>0
        area += det
        for e in ((i,j),(j,k),(k,i)):
            edges[e]+=1
    assert max(edges.values())==1
    # Unpaired sides must constitute a single oriented simple circuit.
    # For t=9 the outer arc need not be straight. Require strictly
    # increasing angle and a zero price on every side of that arc.
    border={}
    for i,j in edges:
        if (j,i) in edges:
            continue
        x,z,h=V[i]
        u,v,g=V[j]
        assert i not in border
        border[i]=j
        if z==v==0:
            assert x<u
        elif x==z and u==v:
            assert x>u
        else:
            assert x*v>u*z and h==g==0
            if t==8:
                assert x+z==u+v==K
            else:
                assert 5*min(x+z,u+v)>=66*D
    origin=V.index([0,0,0])
    curr=origin
    for _ in range(len(border)):
        curr=border.pop(curr)
    assert curr==origin and not border
    if t==8:
        assert 2*area==K*K
    print(len(V),"vertices,",len(faces),"positive triangles, boundary and height checks passed",flush=True)
    total=0
    detailed=0
    failures=[]
    for number,(i,j,k) in enumerate(faces):
        a,b,c=tri=V[i],V[j],V[k]
        det=orient(a,b,c)
        # Affine slope (gx,gz)/det. Coordinates and heights use the same unit.
        gx = (b[2]-a[2])*(c[1]-a[1])-(c[2]-a[2])*(b[1]-a[1])
        gz = (c[2]-a[2])*(b[0]-a[0])-(b[2]-a[2])*(c[0]-a[0])
        P,Q,W = det+gz,det+gx-gz,det-gx
        assert P>=0 and W>=0 and r*Q>=det
        def ok(p,q,w):
            return r*(P*p+Q*q+W*w-3*t*det)>=max(q-t,0)*det
        assert ok(1,U,1) and ok(U,6,1) and ok(1,6,U), (number,"tail")
        X = [H0*v[0] for v in tri]
        Z = [H0*v[1] for v in tri]
        for q in range(6,U):
            target = r*(3*t*det-Q*q)+max(q-t,0)*det
            if r*(P+W)>=target:
                continue
            R = [x+z+H0*D*(2*q-3*t) for x,z in zip(X,Z)]
            # For each p,w both incident pair bounds and their combined
            # bound are necessary, with the largest displacement error.
            for p in range(1,U):
                if r*(p*P+W)>=target:
                    break
                M = min(U-1,(target-1-r*p*P)//(r*W)) if W else U-1
                total += M
                C = [p*y-q*x for y,x in zip(R,X)]
                if max(C)+D*max(0,p*(2*q-3*p),2*p*q-3*q*q+3*(q-p)*(M if q>=p else 1)) < 0:
                    continue
                for w in range(1,M+1):
                    S = p+w
                    if S==q and 2*q<=3*t:
                        continue
                    L = D*max(0,p*(2*q-3*p),2*p*q-3*q*q+3*w*(q-p))
                    if max(C)+L<0:
                        continue
                    F = D*max(0,w*(2*q-3*w),2*w*q-3*q*q+3*p*(q-w))
                    B = [w*y-q*z+F for y,z in zip(R,Z)]
                    if max(B)<0:
                        continue
                    E = D*max(0,3*(q-S)*(p-q)-S*q,3*(q-S)*(w-q)-S*q)
                    H = [S*y-q*(x+z)+E for y,x,z in zip(R,X,Z)]
                    if max(H)<0:
                        continue
                    detailed+=1
                    if meet([[c+L for c in C],B,H]):
                        failures.append((number,p,q,w))
    print("Violating slope candidates",total,"including",detailed,"full intersection tests",flush=True)
    assert not failures,(len(failures),failures[:12])
    print("All closed contacts and tail bounds passed.")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for t in (8,9):
        name=Path(__file__).with_name(f"surface{t}.json")
        print(name.name)
        verify(json.loads(name.read_text()),t)
