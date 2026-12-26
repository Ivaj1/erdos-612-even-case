"""Cross-check the proposed rank lists in the two balanced obstructions."""
from collections import Counter
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(root/'tools/odd/port'))
from witness import test

def check():
    base=(root/'Odd/JumpWalk.lean').read_text()
    ranks=(root/'Odd/JumpRanks.lean').read_text()
    for l,h,k,initial in [(42,50,56,225),(199,248,279,1112)]:
        s=base.split(f'def mixed9_{l} : List Port.Step := [')[1].split(']')[0]
        cuts=[(initial,14)]*2
        for x,y,z in re.findall(r'\((\d+),(\d+),(\d+)\)',s):
            cuts.append((int(y)-9*h,int(z)))
        rs=ranks.split(f'def ranks{l} : List ℕ := [')[1].split(']')[0]
        rs=list(map(int,rs.split(',')))
        assert min(rs)==l and max(rs)==k and len(rs)+2==len(cuts)
        assert cuts[-1]==cuts[-2]
        mass=sum(x for x,_ in cuts[1:-1])
        assert mass<0
        ledger=Counter()
        for i,r in enumerate(rs):
            (x,p),(y,q),(z,w)=cuts[i:i+3]
            assert test(r,9,x,y,z,p,q,w)
            ledger[p,q]+=r
            ledger[q,p]-=r
            ledger[q,w]-=r
            ledger[w,q]+=r
        if any(ledger.values()):raise ValueError('rank slope does not cancel')
        print('Balanced path',l,k,'centred mass',mass,'steps',len(rs),'all coefficients zero')
if __name__=='__main__':check()
