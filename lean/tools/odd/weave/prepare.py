"""Unpack the v13 and v14 interval witnesses and index their labels for WeaveLoad."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2]
OUT = LEAN/'.lake'/'weave'
SOURCE = LEAN.parent/'out'/'odd-v13'
sys.path.insert(0, str(HERE.parent/'catalog'))
from vertices import export
from deform import surface

EXPECTED = {
    '8':'0d01c1efbb134f4c326785c34a2d71d7ae2b20defdae7c22cf6bf26b52a6ab59',
    '9':'ce4aee8674f69dac70b40fb7d522a85a83991c95986ab9e666e14816fe0167c7',
    'extra8':'dfe22b21d47a8ef4121be25f59b3b9fad9d1cdf8deac1f54539eef7d03d0a608',
    'warp9':'6593259db2102bd330f5675466b9e33f86c23ef4deb703a56f889c7941442391',
}


def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''):
            h.update(b)
    return h.hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true',help='regenerate and compare even when cached')
    args=p.parse_args()
    OUT.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=OUT) as directory:
        tmp=Path(directory)
        exe=tmp/'prepare'
        for file,key in EXPECTED.items():
            t=int(file[-1])
            path=OUT/f'{file}.raw'
            if path.is_file():
                if digest(path)!=key:
                    raise ValueError(f'Unexpected cached input {path}. Move it aside and run again.')
                if not args.check:
                    print(file,'cached',key)
                    continue
            elif args.check:
                raise FileNotFoundError(str(path))
            if not exe.is_file():
                sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',HERE/'prepare.cpp','-o',exe],check=True)
            chart=HERE.parent/f'joint{t}.txt'
            if file=='warp9':
                chart=surface(tmp,HERE/'moves9.txt',tmp/'vertices',LEAN/'Odd'/'WeaveVertex9.lean')
            else:
                export(t,tmp/'vertices')
            if file in ('extra8','warp9'):
                builder=tmp/'rebuild'
                if not builder.is_file():
                    sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',HERE/'rebuild.cpp','-o',builder],check=True)
                with chart.open() as f:
                    with sp.Popen([builder,HERE/f'vary{t}.txt'],stdin=f,stdout=sp.PIPE) as source:
                        proc=sp.run([exe,tmp/'vertices',tmp/'result'],stdin=source.stdout,check=True)
                if source.returncode:
                    raise ValueError('interval reconstruction failed')
            else:
                with lzma.open(SOURCE/f'reserve{t}.r12.xz') as r:
                    with sp.Popen([exe,tmp/'vertices',tmp/'result'],stdin=sp.PIPE) as proc:
                        shutil.copyfileobj(r,proc.stdin,2**20)
            if proc.returncode or digest(tmp/'result')!=key:
                raise ValueError(f'Unexpected generated input for t={t}')
            if not args.check:
                (tmp/'result').replace(path)
            print(file,'regenerated',key,flush=True)


if __name__=='__main__':
    main()
