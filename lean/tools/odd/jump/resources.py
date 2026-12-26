"""Workload and illustrative projections, not measured completion times."""
from study import out
import csv
from collections import Counter

def data(path):
    with (out/path).open() as f:return list(csv.DictReader(f))

rows=data('odd-v23/certificates.csv')
todo={(int(x['r']),int(x['t'])):x for x in rows}
seconds=replay=0
for t,lo,hi,sample,b,c in [(8,46,85,45,300,233.293),(9,42,192,41,414,239.972)]:
    ref=int(todo[sample,t]['checks'])
    jobs=[todo[r,t] for r in range(lo,hi+1)]
    checks=sum(int(j['checks']) for j in jobs)
    original=[]
    for j in jobs:
        r=int(j['r']); u=int(j['U']); n=3*r*t; m=n-t+u
        original.append(4*n*n+u*(m+1)*(m+2)//2)
    print('C11',t,'count',len(jobs),'checks',checks,'sample',ref,'bytes',sum(original),'largest',max(original))
    seconds+=checks/ref*b;replay+=checks/ref*c
print('Linear C11 projection from small samples, hours %.1f build %.1f replay'%(seconds/3600,replay/3600))
print('Scaled stripe projections from 196-198, ignoring implementation limits')
for file in ['odd-v23/widths.csv','odd-v24/half.csv']:
    total=sum(int(x['padded_lanes']) for x in data(file) if int(x['first'])>=199)
    ratio=total/(615645*2772)
    print(file,total,'lanes, hours %.1f build %.1f replay'%(ratio*598.020/3600,ratio*1833.059/3600))
new=data('odd-v24/study.csv')
print('Number of blocks by gradient triple',Counter((r['A'],r['B'],r['C']) for r in new))
print('Active price cells',sum(int(r['cells']) for r in new),'read-only direct tests',sum(int(r['tests']) for r in new))
