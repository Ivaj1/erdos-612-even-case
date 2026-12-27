"""Classification and kernel coverage in v29. No inferred values in the table."""
from pathlib import Path
import argparse,csv,hashlib,importlib.util,io,json
here=Path(__file__).resolve().parent
data=here.parents[3]/'out/odd-v29'
spec=importlib.util.spec_from_file_location("baseline",here.parent/'fan/query.py')
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
old=base.old
groups=[(9,42,80,'C11','KeelLow'),(9,117,192,'C11','KeelMiddle'),(9,238,455,'Block','KeelHigh')]

def table():
    for t,l,h,s in base.table():
        at=l
        for u,lo,hi,prev,new in groups:
            if t!=u or lo>h or hi<l:continue
            old.require(at<=lo<=hi<=h and prev==s,'unexpected inherited group')
            if at<lo:yield t,at,lo-1,s
            yield t,lo,hi,new
            at=hi+1
        if at<=h:yield t,at,h,s

def level(s):
    return 'kernel' if s in {x[-1] for x in groups} else base.level(s)

def lookup(r,t,planes):
    entry=base.lookup(r,t,planes)
    for u,lo,hi,prev,new in groups:
        if u==t and lo<=r<=hi:
            old.require(entry['source']==prev and entry['value'] and entry['evidence']=='external','promotion')
            entry.update(source=new,evidence='kernel')
    return entry

def expected():
    counts=dict(kernel=0,external=0,unknown=0)
    b=io.StringIO()
    w=csv.writer(b,lineterminator='\n')
    w.writerow('t r_min r_max first_index length value source evidence'.split())
    pos=0;kernel=0;rest=[]
    for t,l,h,s in table():
        n=h+1-l
        old.require(old.index(l,t)==pos and old.index(h,t)==pos+n-1,'coverage')
        counts[level(s)]+=n
        w.writerow([t,l,h,pos,n,'true' if level(s)!='unknown' else '',s,level(s)])
        if level(s)=='kernel':kernel|=((1<<n)-1)<<pos
        else:rest.append([t,l,h,s])
        pos+=n
    old.require(counts==dict(kernel=6906875,external=0,unknown=0) and pos==old.N,'counts')
    old.require(rest==[],'residual')
    planes=old.load()
    bits=int.from_bytes(planes['kernel'],'little')
    patches=[]
    for t,l,h in ((8,46,85),(9,81,116),(9,199,237),(9,42,80),(9,117,192),(9,238,455)):
        offset=old.index(l,t)
        n=h+1-l
        mask=((1<<n)-1)<<offset
        old.require(not bits&mask,'nonempty old patch')
        bits^=mask
        patches.append(dict(offset=offset,length=n))
    old.require(bits==kernel and kernel.bit_count()==counts['kernel'],'coverage mismatch')
    hashes={f'../odd-v23/{k}.bits':hashlib.sha256(v).hexdigest() for k,v in planes.items()}
    hashes['intervals.csv']=hashlib.sha256(b.getvalue().encode()).hexdigest()
    hashes['../../lean/tools/odd/keel/binary-inputs.csv']=hashlib.sha256((here/'binary-inputs.csv').read_bytes()).hexdigest()
    meta=dict(base='5b54d9cdf003e3c4e81c28d6308b4afb6de5196d',
        public_base='a4310f4e8b5a209ae6aafdbbe091818156447e54',counts=counts,
        graph_theorem='E612.Odd.Keel.completed',global_target='E612.Odd.Keel.original',complete_eight='E612.Odd.Fan.original_eight',
        reduction='E612.Odd.Fan.exact_reduction',promoted=333-counts['external'],
        residual=rest,version=29,sha256=hashes,
        planes='Use v23 known and positive unchanged. XOR the v23 kernel plane at each zero-based offset with length consecutive one bits, least significant bit first.',
        xor=patches,derived_kernel_sha256=hashlib.sha256(kernel.to_bytes(old.SIZE,'little')).hexdigest())
    return {'intervals.csv':b.getvalue(),'catalog.json':json.dumps(meta,indent=2,sort_keys=True)+'\n'}
def check(write=False):
    base.check()
    p=old.load()
    for k,v in expected().items():
        if write:(data/k).write_bytes(v.encode())
        old.require((data/k).read_bytes()==v.encode(),k)
    for t,l,h,s in table():
        for r in [l,h,(l+h)//2]:
            v=lookup(r,t,p)
            old.require((v['value'],v['source'],v['evidence'])==(True,s,level(s)),'endpoint')
    for r,t,v in [(10,10,False),(10,11,True),(11,10,False),(11,11,True),(12,10,True),(13,10,False),(2,99,True)]:
        old.require(lookup(r,t,p)['value']==v,'exception')
    for t,l,h,_,s in groups:
        for r in range(l,h+1):
            v=lookup(r,t,p)
            old.require((v['value'],v['source'],v['evidence'])==(True,s,'kernel'),'promoted entry')
    print('v29 promotions, interval boundaries, exception tests and all evidence bits checked.')
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('r',type=int,nargs='?')
    ap.add_argument('t',type=int,nargs='?')
    ap.add_argument('--d',type=int)
    ap.add_argument('--check',action='store_true')
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    if a.check or a.write:return check(a.write)
    if a.r is None or a.r<2 or (a.t is None)==(a.d is None):ap.error('supply r >= 2 and one of t or --d')
    if a.d is not None and (a.d<=0 or a.d%(3*a.r-1)):ap.error('d must be a positive multiple of 3r-1')
    t=a.t if a.t is not None else a.d//(3*a.r-1)
    if t<=0:ap.error('t must be positive')
    print(json.dumps(lookup(a.r,t,old.load())))
if __name__=='__main__':main()
