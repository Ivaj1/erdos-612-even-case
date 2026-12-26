"""Consult the private v18 inventory. Python 3.10+, standard library only."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
DATA=HERE if (HERE/'catalog.json').is_file() else HERE.parents[3]/'out'/'odd-v18'
N=6906875
SIZE=(N+7)//8
COLS={6:(0,80),7:(62,278),8:(322,462871),9:(463175,6443718)}
STOPS={8:11433,9:99981}
VARY={8:14061,9:103276}
WEAVE={8:15180,9:133482}
PROVED={8:295634,9:4991304}
LAST={8:192,9:192}
FOUND={6:31,7:23,8:23,9:23}
PLANES=('known','positive','kernel')
BASE='606228b1d12bca3c0dd5613a1e758d991c987a1d'


def evidence(source):
    if source in ('kernel','Prism','Weave','Vary','Rim','kernel-v10'):
        return 'kernel'
    if source in ('C11','Cross','Block','Strip'):
        return 'external'
    if source=='unknown':
        return 'unknown'
    raise ValueError('unrecognized source')


def spans():
    for t,(_,hi) in COLS.items():
        yield t,19,FOUND[t],'kernel'
        end=hi if t<=7 else LAST[t]
        yield t,FOUND[t]+1,end,'C11'
        if t>=8:
            if t==9:
                yield t,end+1,1599,'Block'
                yield t,1600,2999,'Strip'
            yield t,(end+1 if t==8 else 3000),STOPS[t]-1,'Cross'
            yield t,STOPS[t],VARY[t]-1,'Rim'
            yield t,VARY[t],WEAVE[t]-1,'Vary'
            yield t,WEAVE[t],PROVED[t]-1,'Weave'
            yield t,PROVED[t],hi,'Prism'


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
    writer.writerow(['t','r_min','r_max','first_index','length','value','source','evidence'])
    pos=0
    counts=dict.fromkeys(['kernel','Prism','Weave','C11','Vary','Rim','Cross','Block','Strip','unknown'],0)
    for t,lo,hi,status in spans():
        length=hi+1-lo
        require(index(lo,t)==pos and index(hi,t)==pos+length-1,'ordering')
        yes=status!='unknown'
        writer.writerow([t,lo,hi,pos,length,'true' if yes else '',status,evidence(status)])
        counts[status]+=length
        for k in PLANES:
            if yes and (k!='kernel' or evidence(status)=='kernel'):
                planes[k]|=((1<<length)-1)<<pos
        pos+=length
    require(pos==N and counts==dict(kernel=28,Prism=1619653,Weave=5138276,C11=642,Vary=31325,Rim=5923,Cross=108221,Block=1407,Strip=1400,unknown=0),'counts')
    entries={k+'.bits':val.to_bytes(SIZE,'little') for k,val in planes.items()}
    entries['intervals.csv']=b.getvalue().encode()
    meta=dict(version=18,base=BASE,part='612(ii)',total=N,bytes_per_plane=SIZE,
              order='by increasing t then r, bit i%8 of byte i//8, unused high bits zero',
              columns=[dict(t=t,r_min=19,r_max=hi,offset=off) for t,(off,hi) in COLS.items()],
              semantics={'known':'read before positive, zero means unknown',
                         'positive':'true iff known and positive',
                         'kernel':'one only for unconditional Lean proofs in this universe',
                         'Prism':'kernel-checked uniform interval proof using the two ranges',
                         'Cross':'external integer surface check, conditional Lean theorem',
                         'Block':'external integer lattice prices on 175 rank blocks',
                         'Strip':'new external integer surface valid from rank 1600',
                         'C11':'external integer check for one pair, excluding kernel overlap',
                         'Weave':'kernel-checked R12 evidence using the v13 witnesses',
                         'Rim':'kernel-checked interval with an exterior correction',
                         'Vary':'kernel-checked interval with per-excess costs'},
              outside='Use query.py rule only outside the v10 universe for r>=2 and t>=1.',
              by_source=counts,
              counts=dict(kernel=counts['kernel']+counts['Prism']+counts['Weave']+counts['Vary']+counts['Rim'],
                          external=counts['C11']+counts['Cross']+counts['Block']+counts['Strip'],unknown=counts['unknown']),
              by_t={str(t):{label:sum(hi-lo+1 for a,lo,hi,s in spans()
                           if a==t and evidence(s)==label) for label in ('kernel','external','unknown')}
                    for t in COLS},
              sha256={k:hashlib.sha256(v).hexdigest() for k,v in entries.items()})
    meta['sha256']['certificates.csv']=hashlib.sha256((DATA/'certificates.csv').read_bytes()).hexdigest()
    meta['sha256']['blocks.csv']=hashlib.sha256((DATA/'blocks.csv').read_bytes()).hexdigest()
    meta['sha256']['u1600.json']=hashlib.sha256((HERE/'u1600.json').read_bytes()).hexdigest()
    cross=HERE if (HERE/'surface8.json').exists() else HERE.parent/'cross'
    meta['sha256']['surface8.json']=hashlib.sha256((cross/'surface8.json').read_bytes()).hexdigest()
    meta['sha256']['surface9.json']=hashlib.sha256((cross/'surface9.json').read_bytes()).hexdigest()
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
    if kernel:
        return bool(positive),'Prism' if t in PROVED and r>=PROVED[t] else (
            'Weave' if t in WEAVE and r>=WEAVE[t] else (
                'Vary' if t in VARY and r>=VARY[t] else (
                    'Rim' if t in STOPS and r>=STOPS[t] else 'kernel')))
    if t==9 and 193<=r<3000:
        return bool(positive),'Block' if r<1600 else 'Strip'
    return bool(positive),'Cross' if t in (8,9) and r>LAST[t] else 'C11'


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
    from blocks import read
    segments=read()
    for lo,hi,*_ in segments:
        for i in [lo,hi]:
            require(lookup(i,9,p)==(True,'Block'),'block boundary')
    for t in COLS:
        require(lookup(FOUND[t],t,p)==(True,'kernel'),'last kernel position')
        require(lookup(FOUND[t]+1,t,p)==(True,'C11'),'first external position')
    with (DATA/'certificates.csv').open() as f:
        rows=[(int(a['r']),int(a['t'])) for a in csv.DictReader(f)]
    require(rows==[(r,t) for t in COLS for r in range(19,(COLS[t][1] if t<8 else LAST[t])+1)],
            'individual certificate coverage')
    require(hashlib.sha256((DATA/'certificates.csv').read_bytes()).hexdigest()==
            '8cff20cbe7040807af9c98ec45143bff3f4fbcb063d84081df191d5108b8da0f','historical certificate manifest differs')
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
    print(json.dumps(dict(r=r,t=t,d=t*(3*r-1),index=index(r,t),value=val,evidence=evidence(status),source=status)))


if __name__=='__main__':
    main()
