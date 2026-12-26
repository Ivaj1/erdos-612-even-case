"""Classification and evidence level in v26, using the historical v23 planes."""
from pathlib import Path
import argparse,csv,hashlib,importlib.util,io,json
here=Path(__file__).resolve().parent
data=here.parents[3]/'out/odd-v26'
spec=importlib.util.spec_from_file_location("history",here.parent/'gully/query.py')
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
def table():
    for t,l,h,s in old.spans():
        if s=='Block':
            old.require((t,l,h)==(9,199,455),'unexpected historical block')
            yield 9,199,201,'Tile199'
            yield 9,202,204,'Tile202'
            yield 9,205,207,'Wide205'
            yield 9,208,455,'Block'
        else:yield t,l,h,s
def level(s):
    return 'kernel' if s in ('Tile199','Tile202','Wide205') else old.evidence(s)
def lookup(r,t,planes):
    v,s=old.lookup(r,t,planes)
    if t==9 and 199<=r<=207:
        old.require((v,s)==(True,'Block'),'unexpected old result')
        s='Tile199' if r<=201 else 'Tile202' if r<=204 else 'Wide205'
    return dict(r=r,t=t,d=t*(3*r-1),index=old.index(r,t),value=v,evidence=level(s),source=s)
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
    old.require(counts==dict(kernel=6906436,external=439,unknown=0) and pos==old.N,'counts')
    old.require(rest==[[8,46,85,'C11'],[9,42,192,'C11'],[9,208,455,'Block']],'residual')
    planes=old.load()
    old.require(int.from_bytes(planes['kernel'],'little')^(511<<old.index(199,9))==kernel,'kernel delta')
    hashes={f'../odd-v23/{k}.bits':hashlib.sha256(v).hexdigest() for k,v in planes.items()}
    hashes['intervals.csv']=hashlib.sha256(b.getvalue().encode()).hexdigest()
    hashes['../../lean/tools/odd/wide/binary-inputs.csv']=hashlib.sha256((here/'binary-inputs.csv').read_bytes()).hexdigest()
    meta=dict(base='ee766d7c495377fbf747dc6999ac8647e8fa2ce7',counts=counts,
        residual=rest,version=26,sha256=hashes,
        planes='Use v23 known and positive unchanged. For kernel XOR the v23 plane with the following patch at zero-based bit offset, least significant bit first.',
        xor_offset=old.index(199,9),xor_word=511,derived_kernel_sha256=hashlib.sha256(kernel.to_bytes(old.SIZE,'little')).hexdigest())
    return {'intervals.csv':b.getvalue(),'catalog.json':json.dumps(meta,indent=2,sort_keys=True)+'\n'}
def check(write=False):
    old.check()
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
    print('v26 evidence, all nine promoted positions, all interval boundaries and exceptions checked.')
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
