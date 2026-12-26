"""Reproduce the v21 archive digests and test extraction one member at a time."""
from pathlib import Path
import tempfile
import json
import zipfile
from archives import RELEASE, layout, make, verify, digest, require

def main():
    ref=json.loads(RELEASE.read_text())
    for group,items in sorted(layout().items()):
        with tempfile.TemporaryDirectory() as td:
            name=f'erdos-612-ii-v21-{group}.zip'
            path=Path(td)/name
            make(path,items)
            info=verify(path,items)
            require(dict(group=group,**info) in ref['archives'],name)
            with zipfile.ZipFile(path) as z:
                for file in sorted(items):
                    f=Path(z.extract(file,td))
                    require(digest(f)==items[file]['sha256'],file)
                    f.unlink()
            print('Regenerated identical ZIP, extracted and verified',group,len(items),flush=True)

if __name__=='__main__':main()
