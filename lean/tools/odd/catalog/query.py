"""Consult the private v11 inventory. Python 3.10+, standard library only."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
DATA=HERE if (HERE/'catalog.json').is_file() else HERE.parents[3]/'out'/'odd-v11'
N=6906875
SIZE=(N+7)//8
COLS={6:(0,80),7:(62,278),8:(322,462871),9:(463175,6443718)}
STOPS={8:25255,9:227878}
FOUND={6:30,7:22}
PLANES=('known','positive','kernel')
BASE='6aceb7b5363fec636840aae9b5897b994f107207'


def spans():
    for t,(base,hi) in COLS.items():
        if t in FOUND:
            yield t,19,FOUND[t],'kernel'
            yield t,FOUND[t]+1,hi,'C11'
        else:
            yield t,19,96,'C11'
            yield t,97,STOPS[t]-1,'unknown'
            yield t,STOPS[t],hi,'L11'


def index(r,t):
    if t in COLS and 19<=r<=COLS[t][1]:
        return COLS[t][0]+r-19
    return None


def rule(r,t):
    return (r==2 or t<=9 or (t==10 and (r<=9 or r==12)) or
            (t==11 and r<=15) or (r<=7 and t<=13) or (r<=6 and t<=14) or
            (r<=4 and t<=16) or (r<=3 and t<=21))


def require(p,msg):
    if not p:
        raise ValueError(msg)


def expected():
    planes={k:0 for k in PLANES}
    b=io.StringIO()
    writer=csv.writer(b,lineterminator='\n')
    writer.writerow(['t','r_min','r_max','first_index','length','value','evidence'])
    pos=0
    counts=dict.fromkeys(['kernel','C11','L11','unknown'],0)
    for t,lo,hi,status in spans():
        length=hi+1-lo
        require(index(lo,t)==pos and index(hi,t)==pos+length-1,'ordering')
        yes=status!='unknown'
        writer.writerow([t,lo,hi,pos,length,'true' if yes else '',status])
        counts[status]+=length
        for k in PLANES:
            if yes and (k!='kernel' or status=='kernel'):
                planes[k]|=((1<<length)-1)<<pos
        pos+=length
    require(pos==N and counts==dict(kernel=16,C11=462,L11=6653458,unknown=252939),'counts')
    entries={k+'.bits':val.to_bytes(SIZE,'little') for k,val in planes.items()}
    entries['intervals.csv']=b.getvalue().encode()
    meta=dict(version=11,base=BASE,part='612(ii)',total=N,bytes_per_plane=SIZE,
              order='by increasing t then r, bit i%8 of byte i//8, unused high bits zero',
              columns=[dict(t=t,r_min=19,r_max=hi,offset=off) for t,(off,hi) in COLS.items()],
              semantics={'known':'read before positive, zero means unknown',
                         'positive':'true iff known and positive',
                         'kernel':'one only for unconditional Lean proofs in this universe',
                         'C11':'external integer check for one pair, excluding kernel overlap',
                         'L11':'external integer check for a rank interval'},
              outside='Use query.py rule only outside the v10 universe for r>=2 and t>=1.',
              counts=counts,
              sha256={k:hashlib.sha256(v).hexdigest() for k,v in entries.items()})
    entries['catalog.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return entries


def lookup(r,t,planes):
    require(r>=2 and t>=1,'r >= 2, t >= 1')
    i=index(r,t)
    if i is None:
        return rule(r,t),'kernel-v10'
    known,positive,kernel=((planes[k][i//8]>>(i%8))&1 for k in PLANES)
    if not known:
        require(not positive and not kernel,'unknown with value')
        return None,'unknown'
    return bool(positive),'kernel' if kernel else ('C11' if t<=7 or r<=96 else 'L11')


def load():
    meta=json.loads((DATA/'catalog.json').read_text())
    out={}
    for k in PLANES:
        p=(DATA/(k+'.bits')).read_bytes()
        require(len(p)==SIZE and hashlib.sha256(p).hexdigest()==meta['sha256'][k+'.bits'],k)
        out[k]=p
    return out


def check():
    for name,raw in expected().items():
        require((DATA/name).read_bytes()==raw,'data mismatch '+name)
    p=load()
    for t,lo,hi,s in spans():
        for r in [lo,hi,(lo+hi)//2]:
            require(lookup(r,t,p)==(None if s=='unknown' else True,s),'endpoint')
    with (DATA/'certificates.csv').open() as f:
        rows=[(int(a['r']),int(a['t'])) for a in csv.DictReader(f)]
    require(rows==[(r,t) for t in COLS for r in range(19,(COLS[t][1] if t<8 else 96)+1)],
            'individual certificate coverage')
    for r,t,v in [(2,99,True),(3,22,False),(9,10,True),(10,10,False),(10,11,True),
                  (11,10,False),(11,11,True),(12,10,True),(13,10,False),(15,11,True),
                  (16,11,False),(18,9,True),(6443719,9,True),(6443719,10,False)]:
        require(lookup(r,t,p)==(v,'kernel-v10'),'rule')
    print('Checked all',N,'bits in each plane, padding, intervals, manifest and rule regressions.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('r',type=int,nargs='?')
    parser.add_argument('t',type=int,nargs='?')
    parser.add_argument('--d',type=int,help='exact minimum degree instead of t')
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--write',action='store_true',help='rebuild only the bit planes and metadata')
    a=parser.parse_args()
    if a.check or a.write:
        if a.write:
            for name,payload in expected().items():
                (DATA/name).write_bytes(payload)
        return check()
    if a.r is None or a.r<2 or (a.t is None)==(a.d is None):
        parser.error('give r >= 2 and exactly one of t or --d')
    r=a.r
    if a.d is not None and (a.d<=0 or a.d%(3*r-1)):
        parser.error('d must be a positive multiple of 3r-1')
    t=a.t if a.t is not None else a.d//(3*r-1)
    if t<1:
        parser.error('t must be positive')
    val,status=lookup(r,t,load())
    print(json.dumps(dict(r=r,t=t,d=t*(3*r-1),index=index(r,t),value=val,evidence=status)))


if __name__=='__main__':
    main()
