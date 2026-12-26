"""Reconcile v22 with v21 at bit level. Report witness sizes."""
import csv
from query import DATA,HERE,index,spans,require

def compare():
    old=DATA.parent/'odd-v21'
    for name in ['positive.bits','known.bits','certificates.csv','blocks.csv']:
        require((DATA/name).read_bytes()==(old/name).read_bytes(),name)
    before,after=(int.from_bytes((folder/'kernel.bits').read_bytes(),'little')
                  for folder in (old,DATA))
    delta=0
    for t,lo,hi,label in spans():
        if label in {'Slab','Crest','Broad','Octagon'}:
            delta|=((1<<(hi-lo+1))-1)<<index(lo,t)
    require(before & delta==0 and before | delta==after,'overlap or loss')
    require((before.bit_count(),delta.bit_count(),after.bit_count())==(6906391,31,6906422),'counts')
    print('v21 and v22 have identical answer bits, known bits and historical manifests.')
    print('Kernel positions',before.bit_count(),'+',delta.bit_count(),'=',after.bit_count())
    with (DATA/'certificates.csv').open() as f:
        rows={(int(a['r']),int(a['t'])): a for a in csv.DictReader(f)}
    total=checks=count=peak=0
    for t,lo,hi,label in spans():
        if label!='C11':continue
        for r in range(lo,hi+1):
            row=rows[r,t]
            u,n=int(row['U']),3*r*t
            m=n-t+u
            size=4*n*n+u*(m+1)*(m+2)//2
            total+=size
            peak=max(peak,size)
            count+=1
            checks+=int(row['checks'])
    require(count==193,'C11 count')
    print('Remaining C11',count,'checks',checks,'original bytes',total,'peak',peak)
    with (HERE.parent/'beam'/'tapes.csv').open() as f:
        rows=list(csv.DictReader(f))[1:68]
    totals={key:sum(int(a[key]) for a in rows) for key in ('cells','comparisons','fields','bytes')}
    print('Remaining blocks',len(rows),'dense bytes',4*totals['cells'],totals)

if __name__=='__main__':compare()
