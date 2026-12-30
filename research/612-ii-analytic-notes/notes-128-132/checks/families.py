"""Check CXXX using the printed coefficients directly, one integer multiplier at a time.
No imports from either of the supplied programs. The variable r is unbounded.
"""
from pathlib import Path
import ast
import re

if not __debug__:
    raise SystemExit("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]


def blocks():
    paper = (ROOT / "notes/130-negativos-360.md").read_text()
    printed = paper.split("~~~\n")[1].strip()
    program = ast.parse((ROOT / "checks/sweep137.py").read_text())
    params, = [ast.literal_eval(a.value) for a in program.body if isinstance(a,ast.Assign)
               and getattr(a.targets[0],"id",None)=="PARAMETERS"]
    assert params.strip()==printed
    for block in printed.split("\n\n"):
        header,*data = block.splitlines()
        lines = []
        for row in data:
            col = row.split()
            vec = [int(x) for x in col[:8]]
            offset = {}
            for extra in col[8:]:
                j,v = map(int,extra.split("="))
                assert 1<=j<=len(lines) and j not in offset
                offset[j] = v
            lines.append((*vec,offset))
        yield (*map(int,header.split()),lines)


class Form:
    """Affine expression scaled by 3 L^2. Coordinates are 1, r-360, e_1,f_1,..."""
    def __init__(self,v):
        self.v = tuple(v)

    def __add__(self,other):
        if type(other)==int:
            return Form((self.v[0]+other*scale,*self.v[1:]))
        assert len(self.v)==len(other.v)
        return Form(a+b for a,b in zip(self.v,other.v))

    __radd__ = __add__

    def __mul__(self,t):
        assert type(t)==int
        return Form(a*t for a in self.v)

    __rmul__ = __mul__

    def __sub__(self,x):
        return self+(-1)*x

    def __rsub__(self,x):
        return self*(-1)+x

    def third(self):
        assert all(a%3==0 for a in self.v)
        return Form(a//3 for a in self.v)


def check_lean(rows,dirs):
    # Compare both the 19 equations of the rounding box and the row list.
    pick = (ROOT / "src/MarshPick.lean").read_text().split("def bounds ")[1]
    equations = [line.strip().removesuffix(" ∧") for line in pick.splitlines()
                 if line.startswith("  z.i")][:19]
    assert len(equations)==len(rows)==19
    for i,(*_,a,b,U) in enumerate(rows,1):
        terms = "+".join(f"({v})*e.i{j}" for j,v in U.items()) or "0"
        assert equations[i-1]==f"z.i{i}=10000*({a}+{b}*(r-360))+{terms}+10000*e.i{i}+f.i{i}"
    whole = (ROOT / "src/MarshWhole.lean").read_text()
    table = whole.split("def list (z : Col) : List Row := [")[1].split("]")[0]
    entries = re.findall(r"⟨(\d+),(\d+),(\d+),([^⟩]+)⟩",table)
    assert dirs==[tuple(map(int,row[:3])) for row in entries]
    terms = [-1,3]+[(2*q-p-w+1)%3-1 for p,q,w in reversed(dirs[1:])]
    assert entries[0][3]=="-1+3*z.i1"+"".join(f"{x:+}*z.i{i}" for i,x in enumerate(terms[2:],2) if x)
    assert all(e[3]==f"1*z.i{19-i}" for i,e in enumerate(entries[1:]))


def multiplicities(z,dirs,t,eta,h,s):
    if t==11:
        tail = z[:0:-1]
        return [3*z[0]-1+sum(n*((2*q-p-w+1)%3-1) for n,(p,q,w) in zip(tail,dirs[1:]))]+tail
    c = z[::-1] if eta else z
    n = [v-u for u,v in zip([0]+c,c)]
    if t%2:
        n[0] -= h*s
    return n


def span(dirs,ns):
    return sum(n*(2*q-p-w) for n,(p,q,w) in zip(ns,dirs))


def prove(t,L,s,h,eta,rows,dirs):
    global scale
    scale = 3*L*L
    r = Form([360*scale,scale]+[0]*2*len(rows))
    d,P = t*(3*r-1),(3*t+1)//2
    z = []
    for i,(*_,a,b,U) in enumerate(rows):
        coeff = [0]*2*len(rows)
        for j,x in U.items():
            coeff[2*j-2] = 3*x
        coeff[2*i:2*i+2] = [3*L,3]
        z.append(Form([3*L*a,3*L*b]+coeff))
    base = multiplicities(z,dirs,t,eta,h,s)
    if t==11:
        assert dirs[0]==(17,16,1)
        ends = [(d+1-2*span(dirs,base)).third()]
    elif t%2:
        assert dirs[0]==(P-1,P,1)
        ends = [1,P-1]
    else:
        ends = [t//2,t//2+P-2]
    tested = 0
    for H in ends:
        ns = base[:]
        if t!=11 and t%2:
            ns[0] -= H
        D = span(dirs,ns)
        G = sum(n*(3*t-p-q-w) for n,(p,q,w) in zip(ns,dirs))
        A = d+1-3*H-2*D
        tests = [H-1,r-H,A,(2*r-H)*P-(d+1-D-2*H),2*r*P-(d-H+P),
                 (P-1)*(t-4+2*G)-(2*P+1-3*t)*A]
        X,B = D+H,H
        for n,(p,q,w) in zip(ns,dirs):
            assert min(p,q,w)>0
            tests += [n-1,2*d-r*p,2*d-r*w]
            for j in [0,n-1]:
                x = X-j*(q-w)
                zz = B+(j+1)*(q-p)
                y = d+q-x-zz
                tests += [x-1,zz-1,y-1,r*p-x,r*w-zz,2*d-y,
                          2*r*p*q-q*(x+p-1)-p*y,2*r*w*q-q*(zz+w-1)-w*y]
            X -= n*(q-w)
            B += n*(q-p)
        assert not any((X-B).v)
        for expr in tests:
            if type(expr)==int:
                assert expr>=0
            else:
                a,b,*err = expr.v
                assert b>=0 and 2*a>=L*sum(map(abs,err)), (t,a,b)
                tested += 1
    return tested


def cycle(t,L,s,h,eta,rows,dirs,r):
    d,P = t*(3*r-1),(3*t+1)//2
    W = P-1
    errors,z = {},[]
    for i,(*_,a,b,U) in enumerate(rows,1):
        J = sum(x*errors[j] for j,x in U.items())
        v = (2*J+L)//(2*L)
        u = a+b*(r-360)+v
        z.append((2*u+L)//(2*L))
        errors[i] = L*z[-1]-u
        assert max(abs(errors[i]),abs(L*v-J))*2<=L
    ns = multiplicities(z,dirs,t,eta,h,s)
    D = span(dirs,ns)
    if t==11:
        H = (d+1-2*D)//3
    elif t%2:
        H = 1+(d-2*D)%W
        ns[0] -= H
    else:
        a = t//2
        H = a+a*(d+1-3*a-2*D)%W
    D = span(dirs,ns)
    A = d+1-3*H-2*D
    k,rem = divmod(A,W)
    assert min(ns)>0 and k>=0 and rem==0 and (t!=11 or k==0)
    x,B = D+H,H
    first,claims = [],[]
    for n,(p,q,w) in zip(ns,dirs):
        for _ in range(n):
            first.extend((x,d+p-x-B,B+q-p))
            claims.extend((p,q,w))
            x,B = x+w-q,B+q-p
    assert x==B
    a = first+first[::-1]+[H]
    u = claims+claims[::-1]+[1]
    for j in range(k):
        b = D+H+j*W
        a.extend([d+1-H-b,b+W,H])
        u.extend([P,P,1])
    period = len(a)
    assert period==6*sum(ns)+1+3*k and 1<=min(a)<=max(a)<=2*d
    actual = [a[i-1]+x+a[(i+1)%period]-d for i,x in enumerate(a)]
    assert actual==u and min(actual)>0
    for i,y in enumerate(a):
        m = (y-1)//u[i]+1
        assert 1<=m<=2*r
        assert y+sum(max(0,a[j]-(2*r-m)*u[j]) for j in (i-1,(i+1)%period))<=m*u[i]
    G = sum(n*(3*t-p-q-w) for n,(p,q,w) in zip(ns,dirs))
    loss = r*t*period-sum(a)
    assert -3*loss==1-t+(2*P+1-3*t)*k-2*G<=-3
    if t==11:
        if r in [360,390]:
            assert (H,period,loss)=={360:(256,1867,2),390:(290,2017,2)}[r]
        print(f"t=11 r={r} H={H} k={k} period={period} deficit={loss}")
    return period


if __name__=="__main__":
    seen = set()
    count = tests = layers = 0
    for T,L,K,h,eta,rows in blocks():
        assert L>0 and eta in (0,1)
        count += 1
        for s in range(K+1):
            t = T+s*(6 if T%2 else 4)
            assert t not in seen
            seen.add(t)
            dirs = [(p+s*a,q+s*b,w+s*c) for p,q,w,a,b,c,*_ in rows]
            if t==11:
                check_lean(rows,dirs)
            tests += prove(t,L,s,h,eta,rows,dirs)
            for r in (360,361,390,1000):
                layers += cycle(t,L,s,h,eta,rows,dirs,r)
    assert count==9 and sorted(seen)==list(range(11,58))
    print(f"9 blocks, 47 disjoint multipliers 11..57, {tests} affine bounds on r>=360")
    print(f"188 sample cycles, {layers} layers, all exact neighbouring contacts and deficits checked")
