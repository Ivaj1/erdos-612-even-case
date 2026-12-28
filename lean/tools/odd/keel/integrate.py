#!/usr/bin/env python3
"""Join the two existing proof caches. No data generator or historical build.
Run from lean/ with Python 3.10+, on trusted caches from this exact source.
"""
from pathlib import Path
import argparse, csv, hashlib, os, re, subprocess, sys, tempfile
from functools import lru_cache

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2]
ROOT = LEAN.parent
BASE = 'ce5640ce9b7c8ed3240fa6e8e4f5183c381644ca'
FAN, PROOF, FINISH = 'Odd.FanFinish', 'Odd.KeelProof', 'Odd.KeelFinish'
LIB = LEAN/'.lake/build/lib/lean'
READERS = re.compile(r'^(?:public\s+)?import\s+([\w.]+)', re.M)
FRONT = ('Odd.KeelBridge','Odd.KeelEnd','Odd.KeelCycle','Odd.KeelTransfer',
         'Odd.KeelLowBridge','Odd.KeelRanks42','Odd.KeelRanks117',
         'Odd.KeelRanks238', PROOF, FINISH)

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1<<20), b''):
            h.update(b)
    return h.hexdigest()

def stem(name):
    return Path(*name.split('.'))

@lru_cache(None)
def local(name):
    src = LEAN / stem(name).with_suffix('.lean')
    return src if src.is_file() else None

@lru_cache(None)
def children(name):
    # All local imports in the pinned project precede the module body.
    src = local(name)
    return [t for t in READERS.findall(src.read_text()) if local(t)]

def closure(name):
    seen = set()
    def visit(x):
        if x not in seen:
            seen.add(x)
            for t in children(x):
                visit(t)
    visit(name)
    return seen

def tables():
    rows = list(csv.DictReader((HERE/'binary-inputs.csv').open()))
    old = list(csv.DictReader((HERE.parent/'fan/binary-inputs.csv').open()))
    require([r for r in rows if r['group']!='keel']==old, 'v28 manifest changed')
    fresh = {r['consumer']:r for r in rows if r['group']=='keel'}
    cert = list(csv.DictReader((HERE/'verified.csv').open()))
    require(len(rows)==279 and len(fresh)==len(cert)==143, 'invalid inventory')
    present = 0
    for row in rows:
        p = ROOT/row['path']
        if p.exists():
            require(p.stat().st_size == int(row['bytes']) and sha(p)==row['sha256'], p)
            present += 1
        else:
            require(row['storage']=='generated', p)
    sizes = {}
    for r in cert:
        n = 'Odd.KeelBlock'+r['first']
        f = fresh[n]
        require(sha(local(n))==r['source_sha256'], n)
        require((f['path'],f['bytes'],f['sha256']) ==
                (f"lean/.lake/keel/{r['first']}-{r['last']}.bin",r['bytes'],r['sha256']), n)
        sizes[n] = int(r['olean_bytes'])
    require(set(sizes)==set(fresh), 'nonunique streams')
    print(f'Manifests agree on {len(old)} inherited and {len(fresh)} new rows.')
    print(f'Checked {present} files by size and SHA-256. Absent generated files: {len(rows)-present}.')
    print(f'Checked {len(sizes)} data module source hashes. Recorded isolated object bytes: {sum(sizes.values())}.')
    return sizes

def plan(args):
    subprocess.run(['git','diff','--quiet', BASE, '--','lean','out/odd-v29',
                    ':(exclude)lean/tools/odd/keel/integrate.py'], cwd=ROOT,check=True)
    sizes = tables()
    fan, proof, allmods = [closure(n) for n in (FAN,PROOF,FINISH)]
    require(len(fan)==1847 and len(proof)==1894 and len(allmods)==2007, 'unexpected import closure')
    require(allmods == fan|proof|{FINISH}, 'unexpected final imports')
    require(FAN in children(FINISH) and PROOF in children(FINISH), 'missing import')
    print(f'Local source closures: Fan {len(fan)}, Keel {len(proof)}, shared {len(fan&proof)}, total {len(allmods)}.')
    joins = FRONT if args.isolated else (FINISH,)
    historic = fan if args.isolated else allmods-set(joins)
    leaves = allmods-historic-set(joins)
    if args.isolated:
        require(len(leaves)==150 and set(sizes)<=leaves, 'unexpected independent leaves')
        for n in leaves:
            require(set(children(n)) <= leaves|{'Odd.WideWords'}, 'unsafe slim import '+n)
    ready = historic|leaves
    for name in joins:
        require(set(children(name)) <= ready, 'import order '+name)
        ready.add(name)
    # Never put the isolated import root on the search path alongside Fan.
    # The grouped generic declarations would duplicate original declarations.
    inputs = {}
    for n in sorted(historic|leaves):
        home = args.isolated if n in leaves else LIB
        p = home/stem(n).with_suffix('.olean')
        inputs[n]=p
        if n in leaves and n in sizes and p.is_file():
            require(p.stat().st_size==sizes[n], 'object length mismatch '+str(p))
    missing = [n for n,p in inputs.items() if not p.is_file()]
    print('Compile in order:', ' '.join(joins))
    print('Missing historical project objects:',len(set(missing)&fan),'of',len(fan))
    print('Missing additional objects:',len(set(missing)-fan),'of',len(inputs)-len(fan))
    if args.inventory:
        with args.inventory.open('x') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(('module','origin','object','present'))
            for n,p in inputs.items():
                writer.writerow((n,'isolated' if n in leaves else 'lake',stem(n).with_suffix('.olean'),int(p.is_file())))
    if missing:
        print('BLOCKED. Restore trusted project objects and matching Mathlib cache before linking.')
        return None
    return joins,inputs,leaves

def overlay(out,inputs):
    # Lean 4.37 chooses one search root per top-level package. An Odd/
    # directory containing only new modules hides every other Odd module.
    # Link the full, already filtered Odd portion of the import closure.
    (out/'Odd').mkdir(exist_ok=True)
    for n,src in sorted(inputs.items()):
        if not n.startswith('Odd.'):
            continue
        require(src.is_file(), 'missing object '+str(src))
        for suffix in ('.olean','.olean.private','.olean.server','.ir'):
            f=src.with_suffix(suffix)
            if f.is_file():
                dst=out/stem(n).with_suffix(suffix)
                dst.parent.mkdir(parents=True,exist_ok=True)
                dst.symlink_to(f.resolve())

def link(joins,inputs,leaves):
    # Require the existing Mathlib checkout before invoking Lake for its paths.
    require((LEAN/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib').is_dir(),
            'restore the existing Mathlib cache')
    out=Path(tempfile.mkdtemp(prefix='keel-integration-',dir=LEAN/'.lake'))
    print('Fresh output:',out,flush=True)
    overlay(out,inputs)
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(out)+os.pathsep+paths)
    def run(title,cmd):
        print('$',' '.join(str(x) for x in cmd),flush=True)
        dest=out/(title+'.log')
        with dest.open('w') as f:
            p=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT)
        print(dest.read_text(),end='',flush=True)
        require(p.returncode==0, 'failed '+title)
        return dest
    version=run('version',['lean','--version']).read_text()
    require('version 4.37.1,' in version,'wrong Lean')
    for n in joins:
        run(n,['lean','-R','.', '-o',out/stem(n).with_suffix('.olean'),stem(n).with_suffix('.lean')])
    log=run('audit',['lean','-R','.', '-o',out/'OddKeelTests.olean','OddKeelTests.lean'])
    run('validation',[sys.executable,HERE/'validate.py','--global-audit',log])
    run('replay',['leanchecker','--verbose',*joins,'OddKeelTests'])
    print('Completed real graph integration and replay.')

if __name__=='__main__':
    os.chdir(LEAN)
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--isolated',type=Path,help='v29 .lake/keel-slim/obj, absolute or relative to lean/')
    a.add_argument('--inventory',type=Path,help='new CSV path for project dependencies')
    a.add_argument('--run',action='store_true',help='perform integration after successful preflight')
    opts=a.parse_args()
    state=plan(opts)
    if state is None:sys.exit(2)
    if opts.run:link(*state)
