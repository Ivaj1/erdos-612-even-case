"""Pack or verify the eight optional v23 ZIPs. Run in lean/ with Python 3.10+."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import shutil
import zipfile
import zlib
from inputs import HERE, MANIFEST, ROOT, check, digest

RELEASE = HERE/'extraction.json'
CAP = 2**31

def require(cond, detail):
    if not cond:
        raise ValueError(detail)

def layout():
    groups = {}
    with MANIFEST.open() as f:
        for record in csv.DictReader(f):
            rel = record['path']
            require(not Path(rel).is_absolute() and '..' not in Path(rel).parts,rel)
            groups.setdefault(record['group'],{})[rel] = record
    return groups

def make(path,items):
    with zipfile.ZipFile(path,'x',allowZip64=False) as z:
        for name in sorted(items):
            entry = zipfile.ZipInfo(name,(1980,1,1,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            entry.compress_type = zipfile.ZIP_DEFLATED
            with (ROOT/name).open('rb') as src,z.open(entry,'w') as dst:
                shutil.copyfileobj(src,dst,1<<20)

def verify(path,items):
    require(path.stat().st_size<CAP,path.name)
    with zipfile.ZipFile(path) as z:
        require(z.namelist()==sorted(items),path.name)
        for entry in z.infolist():
            row = items[entry.filename]
            require(entry.file_size==int(row['bytes']),entry.filename)
            h = hashlib.sha256()
            with z.open(entry) as src:
                for block in iter(lambda:src.read(1<<20),b''):
                    h.update(block)
            require(h.hexdigest()==row['sha256'],entry.filename)
    return dict(name=path.name,bytes=path.stat().st_size,sha256=digest(path),
                files=len(items),expanded_bytes=sum(int(r['bytes']) for r in items.values()))

def run(folder,create=False,record=False):
    if create:
        check()
        folder.mkdir(parents=True,exist_ok=True)
    records = []
    for group,items in sorted(layout().items()):
        version = 23 if group=='gully' else 22 if group=='slab' else 21
        path = folder/f'erdos-612-ii-v{version}-{group}.zip'
        if create and not path.exists():
            make(path,items)
        info = verify(path,items)
        records.append(dict(group=group,**info))
        print(group,info['files'],info['bytes'],info['sha256'],flush=True)
    manifest = dict(version=23,extract_into='repository root',maximum_bytes_exclusive=CAP,
        required_external_archives=[],archives=records,
        file_manifest='lean/tools/odd/gully/binary-inputs.csv',file_manifest_sha256=digest(MANIFEST),
        procedure=[
          'Use the source checkout. Every archive is optional.',
          'To use cached inputs, check this complete set with python3 tools/odd/gully/archives.py DIR from lean/.',
          'From the repository root extract the eight listed ZIPs with unzip -n. All paths are relative to the root.',
          'Credit and reserve duplicate tracked sources. The other six groups populate lean/.lake/.',
          'Run bash tools/odd/build-v23.sh --prepare from lean/ and follow PART-II-V23.md before using a warm build.'])
    if record:
        stored = dict(manifest,deflate_version=zlib.ZLIB_RUNTIME_VERSION)
        RELEASE.write_text(json.dumps(stored,indent=2)+'\n')
    expected = json.loads(RELEASE.read_text())
    expected.pop('deflate_version')
    require(expected==manifest,'extraction manifest mismatch')
    print('All archive members, order, digests and sizes checked.',sum(x['bytes'] for x in records),'bytes')

if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('--create',action='store_true',help='create missing ZIPs and verify existing ZIPs')
    p.add_argument('--record',action='store_true',help='maintainer only, write the extraction manifest')
    a = p.parse_args()
    if a.record and not a.create:
        p.error('--record requires --create')
    run(a.folder,a.create,a.record)
