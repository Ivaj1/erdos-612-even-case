"""Storage and comparison accounting. No witness generation or proof is performed."""
import csv
from pathlib import Path
from groups import chunks, cost
from compare import compare

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[3]/'out'


def reproduce():
    compare()
    with (HERE.parent/'beam'/'tapes.csv').open() as f:
        tapes = list(csv.DictReader(f))
    selected = [(int(x['first']),int(x['last'])) for x in tapes if 196 <= int(x['first']) <= 455]
    if not (len(selected)==67 and selected[0]==(196,198) and selected[-1]==(453,458)
            and all(a[1]+1==b[0] for a,b in zip(selected,selected[1:]))):
        raise ValueError("Unexpected grid intervals")
    prior = {}
    for line in (OUT/'odd-v21'/'profile.txt').read_text().splitlines():
        if line.startswith('ranks '):
            x = line.split()
            prior[int(x[1]),int(x[2])] = tuple(map(int,x[7:]))
    print('v21 batch accounting in order of batches, entries, padding, strips')
    print('First',prior[193,195])
    print('Remaining',tuple(map(sum,zip(*(prior[r] for r in selected)))))
    print('v22 strip accounting for 193-195 in order of q, proof chunks, bands, rows')
    totals = []
    for q in range(7,37):
        l = list(chunks(q))
        counts = (len(l),sum(k for _,_,k,_ in l),sum(h for _,_,_,h in l))
        totals.append(counts)
        print(q,*counts)
    pieces, bands, rows = map(sum,zip(*totals))
    print('Chunks',pieces,'bands',bands,'rows',rows,'padded lanes',rows*14*195)
    print('Rank intervals still within Bounds',[(a,b) for a,b in selected if b<=205])
    print('Rank intervals with 14*b-1 > 4095',sum(14*b-1>4095 for a,b in selected))
    print('Storage projections for the 67 remaining square layouts, ignoring bit and proof bounds')
    for coeff, label in [(3,'one 24-bit price array'),(9,'three 24-bit literals')]:
        values=[coeff*(14*b)**2 for _,b in selected]
        print(label,'bytes',sum(values),'peak',max(values))
    print('Hypothetical C11 crops at the current cutoffs, without testing the witnesses')
    for t,lo,hi,u in [(8,45,85,25),(9,41,192,29)]:
        stop=min(hi,(2047+t-u)//(3*t))
        n=[t*(3*r-1)+u+1 for r in range(lo,stop+1)]
        print(t,'radius <= 2047',lo,stop,'within',len(n),'outside',hi-stop,
              'packed literal bytes excluding headers',sum(3*(6+u)*k*k for k in n))
    print('Projected counts only. No v22 board was checked for the following blocks.')
    for a,b in (selected[0],selected[1],selected[2],selected[-1]):
        active=[h for q in range(7,37) for p in range(1,110) for w in range(1,110)
                if (h:=cost(p,q,w,a,b))>0]
        print(a,b,'bands',len(active),'rows',sum(active),'padded lanes',sum(active)*14*b)


if __name__=='__main__':
    reproduce()
