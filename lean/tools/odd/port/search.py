"""Optional *proposal* stage. Requires NumPy and SciPy's MILP interface.
The proofs and the audit do not depend on these packages or optimality.
"""
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from ranks import spans
from witness import DATA, profile, test


def propose(t, controls, low=193):
    # Unknowns are the repetition counts, initial signed offset, rank ceiling,
    # and a coordinate fixed to one for constants. The starting cut is equal.
    k = len(controls)
    basis = np.eye(k + 3)
    start, top, one = basis[-3:]
    equal = sum((2*q-p-w)*basis[j] for j,(p,q,w) in enumerate(controls))
    equal += (controls[0][0]-t)*one-3*start
    cost = sum((p+q+w-3*t)*basis[j] for j,(p,q,w) in enumerate(controls))
    cost += (t-controls[0][0])*one
    rows = [-one-cost]

    def gate(x,y,z,p,q,w):
        # Eliminate a real rank variable separately at each step. A margin
        # makes an integer choice possible. These sufficient inequalities
        # deliberately lose some possible contacts at a shared colour.
        lower,upper = [low*one],[top]
        for width,cap in zip((x,y,z),(p,q,w)):
            lower.append((one-width)/t)
            factor = 2*cap-t
            if factor > 0:
                lower.append(width/factor)
            elif factor < 0:
                upper.append(width/factor)
            else:
                rows.append(-width)
        for width in ((p-t)*one-x-y,(w-t)*one-y-z):
            lower.extend([(one-width)/t,(width+2*t*one)/(5*t)])
        for width,cap in ((x,p),(z,w)):
            slope = 2*cap*q-t*(cap+q)
            rhs = width*q+y*cap+q*cap*one
            if slope > 0:
                lower.append(rhs/slope)
            elif slope < 0:
                upper.append(rhs/slope)
            else:
                rows.append(-rhs)
        rows.extend(h-l-one for h in upper for l in lower)

    X = Y = start
    for j,(p,q,w) in enumerate(controls):
        count = basis[j]
        # All interior inequalities are affine in the repetition number.
        # Check both ends, then the junction to the next control separately.
        for shift,end in ((0,False),(count-2*one,False),(count-one,True)):
            x = X+(w-q)*shift
            y = Y+(p-w)*shift
            z = (q-t)*one-x-y
            following = controls[j+1][0] if j+1 < k else w
            u = following if end else p
            x1,y1 = x+(w-q)*one,y+(u-w)*one
            gate(x,y,z,p,q,w)
            gate(y,z,x1,q,w,u)
            if not (end and j == k-1):
                gate(z,x1,y1,w,u,q if not end else controls[j+1][1])
        X = X+(w-q)*count
        Y = Y+(p-w)*count+(following-p)*one

    result = milp(top, integrality=[1]*(k+1)+[0,0],
                  bounds=Bounds([2]*k+[1,low,1], [10000]*(k+2)+[1]),
                  constraints=[LinearConstraint(np.array(rows),0,np.inf),
                               LinearConstraint(np.array([equal]),0,0)],
                  options={"time_limit":5})
    if result.x is None:
        print("No candidate from heuristic", result.message)
        return
    initial = round(result.x[-3])
    runs = [(*c,round(result.x[i])) for i,c in enumerate(controls)]
    a,u = profile(t,initial,runs)
    assert sum(a[1:-1]) < 0
    H = int(np.ceil(result.x[-2]))
    windows = [a[i:i+3]+u[i:i+3] for i in range(len(a)-2)]
    # Independently recompute the full sets admitted by the integer contacts.
    allowed = []
    for window in windows:
        ranks = {r for b,e,h in spans(low,H,t,*window) for r in range(b,e+1,h)}
        assert ranks == {r for r in range(low,H+1) if test(r,t,*window)}
        assert ranks
        allowed.append(ranks)
    print("t",t,"initial",initial,"runs",runs)
    print("centred mass",sum(a[1:-1]),"common ranks in search interval",
          sorted(set.intersection(*allowed)))
    print("same data as kernel witness", (initial,runs) == DATA[t])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for t,(_,m) in DATA.items():
        propose(t,[row[:3] for row in m])
