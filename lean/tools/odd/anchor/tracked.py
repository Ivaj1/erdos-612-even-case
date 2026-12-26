"""Reproduce the tracked C11 and R12 binary inputs from text sources."""
import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
from inputs import HERE, MANIFEST, ROOT, digest

sys.path.insert(0,str(HERE.parent/'credit'))
from reproduce import compile_tool, emit_one, read_rows

def reserve(tmp,t,path):
    exe=compile_tool(tmp,'rebuild')
    env={k:v for k,v in os.environ.items() if k not in ('XZ_DEFAULTS','XZ_OPT')}
    with (HERE.parent/f'joint{t}.txt').open() as src,path.open('xb') as dest:
        with sp.Popen([exe,HERE.parent/'prism'/f'reserve{t}.txt'],stdin=src,stdout=sp.PIPE) as data:
            sp.run(['xz','-c','-4','-T2','--check=crc64','--block-size=12MiB'],
                   stdin=data.stdout,stdout=dest,env=env,check=True)
            if data.wait():
                raise RuntimeError(f'Raw R12 rebuild failed for {t}')

def main():
    if not __debug__:raise SystemExit('Run without -O.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--restore-missing',action='store_true',
                        help='restore missing files after checking, never replace existing files')
    args=parser.parse_args()
    with MANIFEST.open() as f:
        records=[row for row in csv.DictReader(f) if row['storage']=='tracked']
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        rows=read_rows()
        for row in records:
            name=row['path']
            dest=ROOT/name
            path=tmp/dest.name
            if row['group']=='credit':
                r,t=map(int,path.stem.split('-'))
                emit_one(tmp,rows,r,t,path)
            elif row['group']=='reserve':
                reserve(tmp,int(path.name[7]),path)
            else:raise ValueError(name)
            if path.stat().st_size!=int(row['bytes']) or digest(path)!=row['sha256']:
                raise ValueError(f'Unexpected bytes in {name}. For XZ, use the pinned xz version or Git.')
            if args.restore_missing and not dest.exists():
                dest.parent.mkdir(parents=True,exist_ok=True)
                with path.open('rb') as src,dest.open('xb') as out:
                    shutil.copyfileobj(src,out)
            if dest.exists() and dest.read_bytes()!=path.read_bytes():raise ValueError(name)
            print('Regenerated',name,row['sha256'],flush=True)
            path.unlink()

if __name__=='__main__':main()
