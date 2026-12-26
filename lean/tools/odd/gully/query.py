"""Consult the private v23 inventory. Python 3.10+, standard library only."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
DATA=HERE if (HERE/'catalog.json').is_file() else HERE.parents[3]/'out'/'odd-v23'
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
BEAM=HERE if (HERE/'large.json').is_file() else HERE.parent/'beam'
FLEX=HERE/'beam.inputs.sha256' if HERE==BEAM else BEAM/'inputs.sha256'
ANCHOR=HERE if (HERE/'ridge.json').is_file() else HERE.parent/'anchor'
CAPS=HERE/'anchor.inputs.sha256' if HERE==ANCHOR else ANCHOR/'inputs.sha256'
SLAB=HERE if (HERE/'crest.json').is_file() else HERE.parent/'slab'
BASE='18760075f1fa25d821f835e9f9c11274911b6cd0'


def evidence(source):
    if source in ('kernel','Prism','Weave','Vary','Rim','Cross','Strip','Short','Credit7','Beam','Flex','Extra','Box','Ridge','Broad','Slab','Gully','Sparse','Crest','Octagon','kernel-v10'):
        return 'kernel'
    if source in ('C11','Block'):
        return 'external'
    if source=='unknown':
        return 'unknown'
    raise ValueError('unrecognized source')


def spans():
    for t,(_,hi) in COLS.items():
        yield t,19,FOUND[t],'kernel'
        end=hi if t<=7 else LAST[t]
        first={6:32,7:34,8:115,9:193}[t]
        if t>=8:
            yield t,24,32,'Flex'
            low,high=(40,41) if t==8 else (35,37)
            yield t,33,low,'Extra'
            yield t,low+1,high,'Box'
            yield t,high+1,high+3,'Broad'
            yield t,high+4,high+4,'Sparse'
            yield t,high+5,85 if t==8 else 192,'C11'
            if t==8:
                yield t,86,88,'Octagon'
                yield t,89,114,'Beam'
        elif first>FOUND[t]+1:
            yield t,FOUND[t]+1,first-1,('Credit7' if t==7 else 'C11')
        if first<=end:
            yield t,first,end,'Short'
        if t>=8:
            if t==9:
                yield t,end+1,195,'Slab'
                yield t,196,198,'Gully'
                yield t,199,455,'Block'
                yield t,456,474,'Crest'
                yield t,475,549,'Ridge'
                yield t,550,1599,'Beam'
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
    counts=dict.fromkeys(['kernel','Prism','Weave','C11','Short','Credit7','Beam','Flex','Extra','Box','Ridge','Broad','Slab','Gully','Sparse','Crest','Octagon','Vary','Rim','Cross','Block','Strip','unknown'],0)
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
    require(pos==N and counts==dict(kernel=28,Prism=1619653,Weave=5138276,C11=191,Gully=3,Sparse=2,Octagon=3,Broad=6,Slab=3,Crest=19,Extra=11,Box=3,Ridge=75,Flex=18,Beam=1076,Short=372,Credit7=10,Vary=31325,Rim=5923,Cross=108221,Block=257,Strip=1400,unknown=0),'counts')
    entries={k+'.bits':val.to_bytes(SIZE,'little') for k,val in planes.items()}
    entries['intervals.csv']=b.getvalue().encode()
    meta=dict(version=23,base=BASE,part='612(ii)',total=N,bytes_per_plane=SIZE,
              order='by increasing t then r, bit i%8 of byte i//8, unused high bits zero',
              columns=[dict(t=t,r_min=19,r_max=hi,offset=off) for t,(off,hi) in COLS.items()],
              semantics={'known':'read before positive, zero means unknown',
                         'positive':'true iff known and positive',
                         'kernel':'one only for unconditional Lean proofs in this universe',
                         'Prism':'kernel-checked uniform interval proof using the two ranges',
                         'Cross':'kernel-checked v17 surfaces and graph proof',
                         'Block':'external integer lattice prices on 66 rank blocks restricted to 199<=r<=455',
                         'Strip':'kernel-checked v18 surface and graph proof from rank 1600',
                         'Short':'kernel-checked v19 surface with endpoint reserve 16',
                         'Beam':'kernel-checked v20 uniform surface with adjustable exterior budget',
                         'Flex':'kernel-checked v20 C11 with pointwise boundary checks',
                         'Extra':'kernel-checked v21 C11 using the v20 checker',
                         'Box':'kernel-checked v21 C11 with the actual radius',
                         'Broad':'kernel-checked v22 C11 with 12-bit coordinates',
                         'Sparse':'kernel-checked v23 C11 with a sparse witness',
                         'Gully':'kernel-checked v23 ragged prices and translated stripes',
                         'Slab':'kernel-checked v22 shared lattice and interval guards',
                         'Octagon':'kernel-checked v22 short-case surface at multiplier eight',
                         'Crest':'kernel-checked v22 surface with improved endpoint payments',
                         'Ridge':'kernel-checked v21 uniform surface using both endpoint squares',
                         'Credit7':'kernel-checked C11 data on 24..33 for t=7',
                         'C11':'external integer check for one pair, excluding kernel overlap',
                         'Weave':'kernel-checked R12 evidence using the v13 witnesses',
                         'Rim':'kernel-checked interval with an exterior correction',
                         'Vary':'kernel-checked interval with per-excess costs'},
              outside='Use query.py rule only outside the v10 universe for r>=2 and t>=1.',
              by_source=counts,
              counts=dict(kernel=counts['kernel']+counts['Prism']+counts['Weave']+counts['Vary']+counts['Rim']+counts['Cross']+counts['Strip']+counts['Short']+counts['Credit7']+counts['Beam']+counts['Flex']+counts['Extra']+counts['Box']+counts['Ridge']+counts['Broad']+counts['Slab']+counts['Gully']+counts['Sparse']+counts['Crest']+counts['Octagon'],
                          external=counts['C11']+counts['Block'],unknown=counts['unknown']),
              by_t={str(t):{label:sum(hi-lo+1 for a,lo,hi,s in spans()
                           if a==t and evidence(s)==label) for label in ('kernel','external','unknown')}
                    for t in COLS},
              sha256={k:hashlib.sha256(v).hexdigest() for k,v in entries.items()})
    meta['sha256']['certificates.csv']=hashlib.sha256((DATA/'certificates.csv').read_bytes()).hexdigest()
    meta['sha256']['blocks.csv']=hashlib.sha256((DATA/'blocks.csv').read_bytes()).hexdigest()
    strip=HERE if (HERE/'u1600.json').exists() else HERE.parent/'strip'
    meta['sha256']['u1600.json']=hashlib.sha256((strip/'u1600.json').read_bytes()).hexdigest()
    cross=HERE if (HERE/'surface8.json').exists() else HERE.parent/'cross'
    meta['sha256']['surface8.json']=hashlib.sha256((cross/'surface8.json').read_bytes()).hexdigest()
    meta['sha256']['surface9.json']=hashlib.sha256((cross/'surface9.json').read_bytes()).hexdigest()
    atlas=HERE if (HERE/'six.json').is_file() else HERE.parent/'atlas'
    for name in ('six','seven','oct'):
        meta['sha256'][name+'.json']=hashlib.sha256((atlas/(name+'.json')).read_bytes()).hexdigest()
    for name in ('large.json','small.json','tapes.csv'):
        meta['sha256'][name]=hashlib.sha256((BEAM/name).read_bytes()).hexdigest()
    meta['sha256']['beam.inputs.sha256']=hashlib.sha256(FLEX.read_bytes()).hexdigest()
    meta['sha256']['anchor.inputs.sha256']=hashlib.sha256(CAPS.read_bytes()).hexdigest()
    meta['sha256']['ridge.json']=hashlib.sha256((ANCHOR/'ridge.json').read_bytes()).hexdigest()
    for name in ('inputs.sha256','small.sha256','binary-inputs.csv'):
        meta['sha256'][name]=hashlib.sha256((HERE/name).read_bytes()).hexdigest()
    for name in ('crest.json','octagon.json'):
        meta['sha256'][name]=hashlib.sha256((SLAB/name).read_bytes()).hexdigest()
    require(meta['counts']==dict(kernel=6906427,external=448,unknown=0),'evidence')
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
    status=next((s for a,lo,hi,s in spans() if a==t and lo<=r<=hi),None)
    require(status and kernel==(evidence(status)=='kernel'),'inconsistent evidence bit')
    return bool(positive),status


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
    with (DATA/'blocks.csv').open() as f:
        segments=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
    require(len(segments)==175 and segments[0][0]==193 and segments[-1][1]==1599 and
            all(len(x)==6 and x[0]<=x[1] for x in segments) and
            all(a[1]+1==b[0] for a,b in zip(segments,segments[1:])), 'block coverage')
    require(hashlib.sha256((DATA/'blocks.csv').read_bytes()).hexdigest()==
            '1cc9a90c5d7c7aa8f6e6cf4bdcae47f944341e5197eecaa308ea5d5885c929fb','historical block manifest differs')
    for lo,hi,*_ in segments:
        for i in [lo,hi]:
            require(lookup(i,9,p)==(True,'Slab' if i<=195 else 'Gully' if i<=198 else 'Block' if i<=455 else 'Crest' if i<=474 else 'Ridge' if i<=549 else 'Beam'),'block boundary')
    with (BEAM/'tapes.csv').open() as f:
        rows=list(csv.reader(f))[1:]
    require([tuple(map(int,row[:6])) for row in rows] == segments[:83]
            and segments[82][1]==549 and sum(int(row[8]) for row in rows)==676217206,'block prefix')
    require([x.split()[1] for x in FLEX.read_text().splitlines()]==
            [f'{r}-{t}.c11' for r in range(24,33) for t in (8,9)],'Flex inventory')
    require(segments[70][:2]==(471,476) and sum(int(x[8]) for x in rows[:71])==468258625,
            'v21 block prefix and split')
    require([x.split()[1] for x in CAPS.read_text().splitlines()]==
            [f'{r}-{t}.c11' for r in range(33,42) for t in (8,9) if t==8 or r<=37],'v21 inventory')
    require(segments[67][:2]==(453,458) and sum(int(x[8]) for x in rows[1:68])==423136360,
            'v22 inventory')
    require(segments[2][:2]==(199,201) and len(rows[2:68])==66,'v23 block boundary')
    require([x.split()[1] for x in (HERE/'small.sha256').read_text().splitlines()]==
            ['45-8.c11','41-9.c11'],'v23 C11')
    require([x.split()[1] for x in (HERE/'inputs.sha256').read_text().splitlines()]==['196-198.bin'],'v23 prices')
    for t in COLS:
        require(lookup(FOUND[t],t,p)==(True,'kernel'),'last kernel position')
        require(lookup(FOUND[t]+1,t,p)==(True,{6:'Short',7:'Credit7'}.get(t,'Flex')),'first post-v15 position')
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
