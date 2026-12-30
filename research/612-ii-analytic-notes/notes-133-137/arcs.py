"""Enumerate feasible integer windows rank by rank from the original pair inequalities."""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent/"137"))
from sweep144 import records
if not __debug__:
    raise SystemExit("Enable assertions")
for a,b in [(16,19),(20,25)]:
    data = records(a,b)
    arcs = list(zip(*(v.tolist() for v in data)))
    for r in range(a,b+1):
        result = Counter()
        d = 21*r-7
        for q in range(11,20):
            for p in range(1,21-q):
                for w in range(1,22-q-p):
                    m = p+q+w-21
                    s = 2*q-p-w
                    for L in range(1,d//4+1):
                        z = L+q-p
                        for x in range(L+1,(d-1)//2-L+1):
                            R = x+w-q
                            y = d+q-x-z
                            if R<1 or y<1 or 2*(R+z)>=d:
                                continue
                            if q*x+p*y>2*r*p*q or q*z+w*y>2*r*w*q:
                                continue
                            D = x-L
                            if m==0 and R<z:
                                continue
                            g = (20000*(-m)*min(D,s)+s-1)//s
                            result[D,x+5*L,max(0,R-z),R+5*z,g] += 1
        assert result==Counter(row[:-1] for row in arcs if row[-1]<=r-a)
        print("r",r,"arcs with multiplicity",sum(result.values()))
