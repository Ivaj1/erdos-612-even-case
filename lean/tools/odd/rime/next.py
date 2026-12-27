"""Prepare or verify one further multiplier-9 certificate in a prepared v28 tree.
The pinned table is intentionally never edited. Inspect and include any successful
module in a subsequent classification before changing the evidence manifest."""
from pathlib import Path
import argparse, csv, hashlib, importlib.util, os, subprocess as sp, tempfile
import prepare as rime

HERE=Path(__file__).resolve().parent
LEAN=HERE.parents[2]
ROOT=LEAN.parent
NS='E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide'

def load(path):
    spec=importlib.util.spec_from_file_location(path.stem+'v28',path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def blocks():
    rfile=ROOT/'out/odd-v28/next-rime.csv'
    if hashlib.sha256(rfile.read_bytes()).hexdigest()!='910701e4a098267a3b05627e59b544b5cc7c993f6c35d10b72f06fd5c9412682':
        raise ValueError(rfile)
    with rfile.open() as fp:
        rows={int(x['a']):int(x['cells']) for x in csv.DictReader(fp)}
    for a,b,relaxed in load(HERE/'queue.py').schedule():
        if relaxed==rime.low_slopes(a):raise ValueError(a)
        yield a,b,'rime',rows[a]+2*(14*b-1)
    cursor=238
    with (ROOT/'out/odd-v24/study.csv').open() as fp:
        for item in csv.DictReader(fp):
            a,b,A,B,C,cells=[int(item[k]) for k in ('first','last','A','B','C','cells')]
            if a<238:continue
            if a!=cursor or (A,B,C)!=(51,12,8):raise ValueError(item)
            yield a,b,'fan',2*cells+2*(14*b-1)
            cursor=b+1
    if cursor!=459:raise ValueError('unexpected final endpoint')

def source(a,b,family):
    if family=='fan':
        fan=load(HERE.parent/'fan/prepare.py')
        emit=(HERE.parent/'gully/emit.cpp').read_text().replace('Grid g(a,b);',
            'A0=51;B0=12;C0=8; Grid g(a,b);')
        return fan.module(a,b),rime.driver().split('int main(')[0]+emit,NS
    suffix='' if rime.low_slopes(a) else 'R'
    ns=NS+'.North'+('.Relaxed' if suffix else '')
    s=rime.module([(a,b)]).replace('import Odd.RimeCode','import Odd.RimeSound')
    s=s.replace('end '+ns, f'''theorem claim{a} {{r d : ℕ}} (l : {a}≤r) (u : r≤{b}) (hd : d=9*(3*r-1)) :
    Claim r d := claim9{suffix} good{a} sharp{a} full{a} l u hd
end {ns}''')
    return s,rime.code(),ns

def save(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists():
        with path.open('xb') as out:out.write(data)
    if path.read_bytes()!=data:raise ValueError(f'conflicting file {path}')

def one(block,build,prepare=False):
    a,b,family,expected=block
    s,code,ns=source(a,b,family)
    with tempfile.TemporaryDirectory() as tmp:
        exe=rime.build(Path(tmp)/'next.cpp',code)
        data=sp.check_output([exe,str(a),str(b)])
    if len(data)!=expected:raise ValueError((len(data),expected))
    print(f'{a}-{b}',family,len(data),hashlib.sha256(data).hexdigest(),flush=True)
    if not (build or prepare):return
    name=f'Next{a}'
    save(LEAN/'.lake'/family/f'{a}-{b}.bin',data)
    save(LEAN/'Odd'/f'{name}.lean',s.encode())
    if not build:return
    env=dict(os.environ,LEAN_NUM_THREADS='1')
    # Only a byte-identical regenerated binary may be reused with Lake.
    sp.run(['lake','build',f'Odd.{name}'],cwd=LEAN,env=env,check=True)
    report=f'import Odd.{name}\n#print axioms {ns}.claim{a}\n'
    sp.run(['lake','env','lean','--stdin'],input=report,text=True,cwd=LEAN,env=env,check=True)
    print('This run does not change Odd.FanFinish or the evidence table.')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('first',type=int,nargs='?',help='first rank of a listed block')
    ap.add_argument('--verify',action='store_true',help='save Lean source and prices, elaborate, print axioms')
    ap.add_argument('--prepare',action='store_true',help='materialize the selected block without compiling it')
    args=ap.parse_args()
    plan=list(blocks())
    if args.first is None:
        if args.verify or args.prepare:ap.error('select one starting rank')
        for row in plan:print(*row)
        print(len(plan),'blocks,',sum(x[3] for x in plan),'bytes')
    else:
        rows=[row for row in plan if row[0]==args.first]
        if len(rows)!=1:ap.error('unknown starting rank')
        one(rows[0],args.verify,args.prepare)
