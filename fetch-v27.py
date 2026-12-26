"""Verify the release input bundle. Use --install only in a clean checkout."""
import argparse, csv, hashlib, json, shutil, subprocess, sys, tempfile, urllib.request, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TOOLS = ROOT / 'lean/tools/odd'
URL = 'https://codeload.github.com/Ivaj1/erdos-612-even-case/zip/refs/tags/erdos-612-v27-inputs'

def check(ok, message):
    if not ok:
        raise ValueError(message)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zip', type=Path, help='previously downloaded GitHub tag ZIP')
    parser.add_argument('--install', action='store_true', help='restore missing generated inputs')
    args = parser.parse_args()
    manifest = json.loads((TOOLS/'gully/extraction.json').read_text())
    rows = list(csv.DictReader((TOOLS/'wide/binary-inputs.csv').open()))
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        archive = args.zip or folder/'bundle.zip'
        if not args.zip:
            urllib.request.urlretrieve(URL, archive)
        with zipfile.ZipFile(archive) as src:
            for item in manifest['archives']:
                name = item['name']
                parts = sorted(p for p in src.namelist() if Path(p).name.startswith(name+'.'))
                digest = hashlib.sha256()
                with (folder/name).open('xb') as dst:
                    for i, part in enumerate(parts):
                        check(Path(part).name == f'{name}.{i:03}', part)
                        data = src.read(part)
                        digest.update(data)
                        dst.write(data)
                    check(dst.tell()==item['bytes'] and digest.hexdigest()==item['sha256'], name)
        subprocess.run([sys.executable, str(TOOLS/'gully/archives.py'), str(folder)], check=True, cwd=ROOT/'lean')
        groups = {a['group']:a['name'] for a in manifest['archives']}
        missing = []
        for row in rows:
            p = ROOT/row['path']
            check(p.resolve()==p.absolute() and p.is_relative_to(ROOT), str(p))
            if not p.exists() and row['group'] not in groups:
                missing.append(row['path'])
                continue
            if not p.exists() and args.install and row['storage']=='generated':
                p.parent.mkdir(parents=True,exist_ok=True)
                with zipfile.ZipFile(folder/groups[row['group']]) as z, z.open(row['path']) as inp, p.open('xb') as out:
                    shutil.copyfileobj(inp,out)
            if p.exists() or row['storage']=='tracked':
                check(hashlib.sha256(p.read_bytes()).hexdigest()==row['sha256'], str(p))
        print('Inputs requiring local generation:', missing)
        if args.install:
            print('Follow REPRODUCE-V27.md for the final inputs and cache rules.')
if __name__ == '__main__':
    main()
