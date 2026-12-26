"""Scalar estimates adapted from catalog/gates.py with a free offset.

The ultimate feasibility and optimality checks are Lean proofs in PrismReach.
"""
from math import gcd


def shift_at(t,J):
    # At J=46, the least admissible shift costs a rank on the row width.
    return 3*(J+35-t)+1+(6 if t==8 else 0)


def bounds(t,J,bias):
    q,start=(4100,1050000) if t==8 else (37000,14000000)
    rad=q+36
    shift=3*(rad+36)+1
    offset=shift_at(t,J)
    R=2848*J
    area=3*R**2+3*R+1
    beta=8544*area*bias

    def first(b,z,v,g):
        cap=max(5696*b//(3*t),
                (17088*start*b+2848*shift*z+8544*rad*v)//(9*t*start+3*shift))
        above=(cap//g+1)*g
        num=2848*offset*z+8544*J*v-3*offset*above
        den=9*t*above-17088*b
        if den<=0:
            raise ValueError('invalid coefficient')
        return num//den+1

    tests={'row-span':(8544*(2*J+36)-3*offset)//(9*t)+1}
    for w in range(1,36):
        tests['single '+str(w)]=first(w,1,1,1)
        for u in range(1,w+1):
            tests[f'pair {u},{w}']=first(u*w,u+w,max(u,w),gcd(u,w))
        d=w-t
        loss=(36-t)*33423-d*(33423 if d>=0 else 131071)
        C=(loss*abs(d)+q-1)//q
        M=3*J*(C+bias*d)//(2*abs(d))-69 if d else 0
        fee=2848*abs(d)*(8544*M+585888)
        if (2*R+1)*fee > 8544*area*C+beta*d:
            raise ValueError('unfunded plan')
    need=max(tests.values())
    print('t',t,'reach',J,'offset',offset,'beta',beta,'rank',need,
          'binding',[k for k,v in tests.items() if v==need],'span',tests['row-span'])
    return need
