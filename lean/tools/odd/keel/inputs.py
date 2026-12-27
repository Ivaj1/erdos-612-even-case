"""Audit every binary input of the v29 target and its import closure. Run from lean/."""
import argparse
import csv
import hashlib
import io
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LEAN = ROOT/'lean'
MANIFEST = HERE/'binary-inputs.csv'

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def files():
    queue = ['Odd.KeelFinish']
    seen = set()
    readers = set()
    modules = {}
    while queue:
        name = queue.pop()
        if name in seen:
            continue
        seen.add(name)
        src = LEAN/(name.replace('.', '/')+'.lean')
        if not src.is_file():
            raise ValueError(f'Cannot resolve {name}')
        text = src.read_text()
        if 'IO.FS.readBinFile' in text:
            readers.add(name)
        for mod in re.findall(r'^(?:public\s+)?import\s+([\w.]+)',text,re.M):
            if (LEAN/(mod.replace('.', '/')+'.lean')).is_file():
                queue.append(mod)
        if "creditCertificate%" not in text and "weaveData%" not in text and "slabInput%" not in text and "gullyInput%" not in text and "sparseInput%" not in text and "keelInput%" not in text and "wideInput%" not in text:
            continue
        for file in re.findall(r'(?:creditCertificate%|weaveData%|slabInput%|gullyInput%|sparseInput%|wideInput%|keelInput%)[^"\n]*"([^"\n]+)"',text):
            if file in modules:
                raise ValueError('repeated path '+file)
            modules[file] = name
    if readers != {'Odd.WeaveLoad','Odd.CreditLoad','Odd.SlabLoad','Odd.GullyLoad','Odd.GullyCredit','Odd.WideCode','Odd.KeelCode'} or len(modules)!=277:
        raise ValueError((readers,len(modules)))
    for file,name in sorted(modules.items()):
        group = file.split('/')[1] if file.startswith('.lake/') else 'credit'
        yield 'lean/'+file, name, group, 'tracked' if group=='credit' else 'generated'
    for t in (8,9):
        yield f'out/odd-v13/reserve{t}.r12.xz','tools/odd/weave/prepare.py','reserve','tracked'

def render(new_only=False):
    old_path = HERE.parent/'fan/binary-inputs.csv'
    old = {r['path']:r for r in csv.DictReader(old_path.open())}
    out = io.StringIO()
    w = csv.writer(out,lineterminator='\n')
    w.writerow(['path','bytes','sha256','consumer','group','storage'])
    groups = {}
    for rel,name,group,storage in files():
        path = ROOT/rel
        if new_only and group!='keel':
            size,sha = int(old[rel]['bytes']),old[rel]['sha256']
        else:
            size,sha = path.stat().st_size,digest(path)
        w.writerow([rel,size,sha,name,group,storage])
        n,b = groups.get(group,(0,0))
        groups[group] = n+1,b+size
    for g,(n,b) in sorted(groups.items()):
        print(g,n,'files',b,'bytes')
    print('Direct Lean inputs',sum(n for g,(n,b) in groups.items() if g!='reserve'),
          'files',sum(b for g,(n,b) in groups.items() if g!='reserve'),'bytes')
    rows=out.getvalue().splitlines(keepends=True)
    previous=''.join(row for row in rows if not row.startswith('lean/.lake/keel/'))
    if previous.encode()!=old_path.read_bytes():
        raise ValueError('Unexpected change in historical inputs')
    return out.getvalue()

def check(new_only=False):
    table = render(new_only)
    if MANIFEST.read_bytes() != table.encode():
        raise ValueError('Binary input mismatch. Restore the release inputs before building.')
    if new_only:
        print('All v29 binary inputs verified. Earlier rows matched to v28 manifest only.')
    else:
        print('All paths, consumers, lengths and SHA-256 digests match.')

if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--record',action='store_true',help='maintainer only, create a manifest')
    p.add_argument('--new-only',action='store_true',help='reuse the pinned v28 hashes for historical inputs')
    args=p.parse_args()
    if args.record:
        buf=render(args.new_only).encode()
        with MANIFEST.open('xb') as f:f.write(buf)
    else:check(args.new_only)
