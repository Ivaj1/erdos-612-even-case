"""Exact cross-checks for CX sections 2 to 4. No input from the Lean proof.

The endpoint and tiny-lattice tests below are diagnostics. The general
argument from a real price to an integer Profile is the written proof.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

L, M, R0 = 10**42, 10**12, 10**65


def constants():
    # Worst normalized errors, independent of r >= R0.
    err = F(100*M*(M+1)+20000*M,L)
    width = F(4*L,R0)
    assert err < F(1,10**14) and width < F(1,10**20)
    assert 2*(2*err+width) < F(1,10**8)
    assert (R0//10**10-8*L) > 2*32
    assert 10000*(400*L+10000) < R0
    # Lower bound from the retained cores minus both discarded ends.
    assert 100*(F(1,2)-F(1,2*R0)-F(2,10**7))-F(48*10**6,10**7) > 1
    print("Translation, width, rounding, endpoint and discarded-strip margins passed.")


def combinations():
    # Normalize N to 1, E to 1/10^8. Each row evaluates to <= 0.
    # Coordinates are (A,Z,D,B,constant), with X=27-A-Z.
    eps = F(1,10**8)
    rows = [(3,12,M,16,5),(3,12,60,16,6),(4,12,36,16,6),(4,12,28,15,8),
            (5,11,M,15,8),(5,11,99,15,9),(6,11,55,15,9),(6,11,41,15,9)]
    target = [60,221,89,239,221,149,-1,174]
    for (l,q,h,Q,W),rate in zip(rows,target):
        system = [
            (-1,-1,0,1,26-eps), (0,1,-l,0,-eps),
            (h,q,0,-q*h,-2*q*h-h*eps), (0,0,Q-W,2-Q,25-2*Q-eps)]
        weights = [h,h-q,1,F(l*(h-q),Q-W)]
        assert min(weights)>0
        coeff = [sum(c*v for c,v in zip(weights,col)) for col in zip(*system)]
        assert coeff[:3] == [0]*3 and coeff[3]<0
        assert 10000*coeff[4]/(-coeff[3]) >= rate
    for K,cap,rate in [(14,13072,-125),(30,13034,-57)]:
        assert 13+F(1,K)+F(1,10**10) < F(cap,1000)
        # For B < 0 use the lower ratio 13 on the B term only.
        assert 10000*(26-2*F(cap,1000)-3*eps)/12 >= rate
    assert sum(target)==1152 and 1152-2*125-14*57 == 104
    print("Eight nonnegative combinations passed. Net band coefficient 104.")
    return rows


def close(r,interior,p,first,last):
    # Check the actual periodic word, including the two added copies of d.
    d = 27*r-9
    a = [first,*interior,last,d,d]
    n = len(a)
    assert min(a)>=1 and max(a)<=2*d
    u = [a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
    assert u[1:-3] == p and min(u)>0
    m = [1+(x-1)//z for x,z in zip(a,u)]
    assert m[0] == m[-1] == m[-2] == m[-3] == 1
    assert max(m[i]+m[i-1] for i in range(n))<=2*r
    for i,x in enumerate(a):
        assert x+sum(max(0,a[j]-(2*r-m[i])*u[j])
                     for j in [i-1,(i+1)%n])<=m[i]*u[i]


def probe(r,rows):
    R,e,g = r//2,r//10**10,r//10**7
    d = 27*r-9
    count = 0
    for i in range(2,26):
        start = r+(i-2)*R
        for j in (start+g,start+R-g-1):
            assert i*r+500*e <= 2*j <= (i+1)*r-500*e
            y = 26*r-j
            middle = 4<=i<=11
            if middle:
                l,q,h,Q,W = rows[i-4]
                assert j+e<=l*r and 2*y+e<=3*Q*r and (2*Q*r-y)*W-Q*j>=e*W
                pairs = [(q,h)]
            else:
                f = 1 if i<4 else 1+i//4
                q = 14-f
                left,right = 2*q*r-y,2*f*r-j
                h = 14 if i<4 else q*j//(left-e)+1
                k = f*y//(right-e)+1
                pairs = [(q,h),(k,f)]
                assert q<h and k>f
                rho = F((k-f)*q*h+(h-q)*k*f,h*k-q*f)
                assert 13<=rho<=F(13072 if i<4 else 13034,1000)
            for x,z in product((r-L+1,r),(j,j+L-1)):
                Y = d-x-z
                close(r,[x],[1],z,Y+1)
                count += 1
                for q,h in pairs:
                    assert 1<=min(q,h)<=13 and max(q,h)<=M
                    assert (2*r*q-y)*h-q*j>=max(q,h)*e
                    close(r,[Y+q,z],[q,h],x,x+h-q)
                    count += 1
                if middle:
                    assert z<=r*l and z<=W*r and Q>2+W
                    close(r,[z],[l],Y,x+l)
                    close(r,[x,Y+Q,z],[2,Q,W],z+2-Q,x+W-Q)
                    count += 2
                for p,q,h in ((30,30,31),(31,31,30),(30,31,31),(31,30,30)):
                    close(r,[x,Y+p,z+q-p],[p,q,h],z,x+h-q)
                    count += 1
    return count


def translations():
    # Count surviving coefficients of an arbitrary sequence of unit
    # increments on a short side. No smoothness of these increments.
    for length in range(1,14):
        for shift in range(-length,length+1):
            coeff = {}
            for x in range(length):
                for k in range(min(x,x+shift),max(x,x+shift)):
                    coeff[k] = coeff.get(k,0)+(1 if shift>0 else -1)
                coeff[x] = coeff.get(x,0)-shift
            bound = abs(shift)*(abs(shift)+1)
            assert sum(abs(z) for z in coeff.values())<=bound
    print("Both shift signs passed on all sides of length 1 through 13.")


if __name__ == "__main__":
    constants()
    translations()
    rows = combinations()
    samples = [R0,R0+1,R0+10**10-1,10**78+273]
    print("Padded cyclic windows at band boundaries",sum(probe(r,rows) for r in samples))
