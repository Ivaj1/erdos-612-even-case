"""Alternative exact check. No imports from the search or main checker.

Check the embedding, all integer triples in a box (no pruning) and three
infinite tails. Clip the surviving polygons over the rationals. A
nonempty segment or a singleton counts as a nonempty intersection.
"""
from fractions import Fraction
from pathlib import Path
import json


def det(u, v, w):
    return ((u[0]-w[0])*(v[1]-w[1]) - (v[0]-w[0])*(u[1]-w[1]))


def clipping(poly, plane):
    result = []
    for a, b in zip(poly, poly[1:]+poly[:1]):
        fa, fb = plane(*a), plane(*b)
        if fa >= 0:
            result.append(a)
        if fa * fb < 0:
            lam = Fraction(fa, fa-fb)
            result.append(tuple(x+lam*(y-x) for x,y in zip(a,b)))
    return result


def embedding(nodes, triangles, t, unit):
    k=1168000000000
    edges = {}
    area = 0
    assert len(set((x,z) for x,z,_ in nodes)) == len(nodes)
    for x,z,h in nodes:
        assert 0 <= z <= x
        if t==8:
            assert x+z+abs(8*h) <= k
        else:
            assert 3000*(14*unit-x-z-abs(8*h))>=133*unit
            for m in (x,z):
                assert 1500*(27*unit-x-z-m-abs(16*h))>=61*unit
        if x == z:
            assert h == 0
    for a,b,c in triangles:
        assert det(a,b,c) > 0
        area += det(a,b,c)
        for u,v in [(a,b),(b,c),(c,a)]:
            assert (u,v) not in edges
            edges[u,v] = 1
    if t==8:
        assert area*2 == k*k
    arc = []
    lines = []
    for u,v in edges:
        if (v,u) not in edges:
            if u[0]==u[1] and v[0]==v[1]:
                assert u[0]>v[0]
            elif u[1]==v[1]==0:
                assert u[0]<v[0]
            else:
                assert u[2]==v[2]==0 and det((0,0),u,v)>0
                arc.append((u,v))
                for p in (u,v):
                    assert 5*(p[0]+p[1]) >= (66 if t==9 else 57)*unit
        elif u > v:
            continue
        left,right = sorted([u[0],v[0]])
        low,high = sorted([u[1],v[1]])
        for t in nodes:
            if left<=t[0]<=right and low<=t[1]<=high and t!=u and t!=v:
                assert det(u,v,t)!=0
        for a,b in lines:
            if not (a==u or a==v or b==u or b==v):
                if det(a,b,u)*det(a,b,v)<0:
                    assert det(u,v,a)*det(u,v,b)>=0
        lines.append((u,v))
    arc.sort(key=lambda e:Fraction(e[0][1],e[0][0]))
    assert arc[0][0][1]==0 and arc[-1][1][0]==arc[-1][1][1]
    assert all(a[1]==b[0] for a,b in zip(arc,arc[1:]))
    assert area==sum(det((0,0),a,b) for a,b in arc)
    print("Straight-line embedding checked,",len(lines),"segments",flush=True)


def check(vertices, unit, t, cap, r):
    a,b,c = vertices
    den = det(a,b,c)
    # Derivatives computed from projected areas.
    du = det(*[(h,z) for x,z,h in vertices])
    dv = det(*[(x,h) for x,z,h in vertices])
    assert r*(den+dv)>=0 and r*(den-du)>=0 and r*(den+du-dv)>=den
    for p,q,w in [(cap,6,1),(1,cap,1),(1,6,cap)]:
        assert r*(den*(p+q+w-3*t)-du*(w-q)-dv*(q-p))>=den*max(q-t,0)

    bad = clips = 0
    def contacts(p,q,w,x,z):
        # Endpoint errors with a common gain 3r-1. The third gate sums
        # actual endpoint errors before taking the maximum.
        left0 = p*(2*q-3*p)
        right0 = w*(2*q-3*p)+3*q*(p-q)
        left1 = p*(2*q-3*w)+3*q*(w-q)
        right1 = w*(2*q-3*w)
        center = x+z+(2*q-3*t)*unit
        l = (3*r-1)*(p*center-q*x)
        j = (3*r-1)*(w*center-q*z)
        return (l+unit*max(0,left0,left1),j+unit*max(0,right0,right1),
                l+j+unit*max(0,left0+right0,left1+right1))

    for q in range(6,cap):
        fee = den*max(q-t,0)
        for p in range(1,cap):
            for w in range(1,cap):
                if r*(den*(p+q+w-3*t)-du*(w-q)-dv*(q-p))>=fee:
                    continue
                bad += 1
                if p+w==q and 2*q<=3*t:
                    continue
                poly = [v[:2] for v in vertices]
                values = [contacts(p,q,w,x,z) for x,z in poly]
                if any(max(side)<0 for side in zip(*values)):
                    continue
                clips += 1
                for j in range(3):
                    poly = clipping(poly,lambda x,z:contacts(p,q,w,x,z)[j])
                assert not poly,(vertices,p,q,w,poly)
    return bad,clips


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for t,cap,r in ((8,50,193),(9,60,3000)):
        print("Column",t,flush=True)
        raw=json.loads(Path(__file__).with_name(f"surface{t}.json").read_text())
        assert raw['unit']==10**11 and raw['cutoff']==cap
        nodes=list(map(tuple,raw["vertices"]))
        assert all(type(u) is int for v in nodes for u in v)
        triangles=[tuple(nodes[i] for i in tri) for tri in raw["faces"]]
        embedding(nodes,triangles,t,raw["unit"])
        bad,clips=map(sum,zip(*(check(f,raw["unit"],t,cap,r) for f in triangles)))
        print("Checked",len(triangles)*(cap-6)*(cap-1)**2,"triple/face combinations and all tails.")
        print("Strict slope violations",bad,"before the gates,",clips,"polygons clipped, no survivors.",flush=True)
        assert (bad,clips)==((960094,11) if t==8 else (2535839,11))
