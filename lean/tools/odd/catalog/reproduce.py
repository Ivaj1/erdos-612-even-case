"""Check the C11 samples, L11 intervals and any chosen individual certificates."""
import argparse
import csv
import gzip
import hashlib
import lzma
import os
from pathlib import Path
import subprocess as sp
import tempfile

from vertices import export

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[3]/'out'/'odd-v11'
CONFIG = {6:(24,12,6),7:(26,12,7),8:(39,8,4),9:(39,8,4)}
LAST = {6:80,7:278,8:96,9:96}


def read_rows():
    with (OUT/'certificates.csv').open() as f:
        data = [row for row in list(csv.reader(f))[1:]]
    expected = [(r,t) for t in CONFIG for r in range(19,LAST[t]+1)]
    if [tuple(map(int,row[:2])) for row in data]!=expected:
        raise ValueError("coverage or order")
    for row in data:
        if len(row)!=12 or tuple(map(int,row[2:5]))!=CONFIG[int(row[1])]:
            raise ValueError(row)
    return dict(zip(expected,data,strict=True))


def compile_tool(tmp, name):
    exe=tmp/name
    if not exe.exists():
        sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',HERE/(name+'.cpp'),'-o',exe],check=True)
    return exe


def chart(tmp,t):
    if t<=7:
        return HERE.parent/f'packed{t}.txt'
    p=tmp/f'grid{t}'
    if not p.exists():
        with (HERE.parent/f'joint{t}.txt').open() as f,p.open('w') as out:
            sp.run([compile_tool(tmp,'chart')],stdin=f,stdout=out,check=True)
    return p


def check_result(rows,line):
    row=line.strip().split(',')
    if len(row)!=12 or row[:10]!=rows[int(row[0]),int(row[1])][:10]:
        raise ValueError("different result "+line)


def run_block(tmp,rows,t,lo,hi):
    with chart(tmp,t).open() as f:
        cmd=[compile_tool(tmp,'make'),*map(str,[lo,hi,t,*CONFIG[t]])]
        result=sp.run(cmd,stdin=f,capture_output=True,text=True,check=True)
    lines=result.stdout.splitlines()
    if [int(v.split(',')[0]) for v in lines]!=list(range(lo,hi+1)):
        raise ValueError('incomplete block')
    for line in lines:
        check_result(rows,line)
    print('Verified individual certificates',t,lo,hi,flush=True)


def emit_one(tmp,rows,r,t,path):
    with chart(tmp,t).open() as f,path.open('xb') as out:
        cmd=[compile_tool(tmp,'make'),*map(str,[r,r,t,*CONFIG[t]]),'--emit']
        result=sp.run(cmd,stdin=f,stdout=out,stderr=sp.PIPE,text=True,check=True)
    check_result(rows,result.stderr)
    with path.open('rb') as cert:
        p=sp.run([compile_tool(tmp,'recheck'),str(r),str(t)],stdin=cert,
                 stdout=sp.PIPE,text=True,check=True)
    row=rows[r,t]
    if p.stdout.strip().split(',')!=[row[i] for i in (0,1,8,9)]:
        raise ValueError('standalone check differs')
    print('Round trip',p.stdout.strip(),flush=True)


def samples(tmp,rows):
    for t in CONFIG:
        p=tmp/f'sample{t}'
        emit_one(tmp,rows,19,t,p)
        raw=p.read_bytes()
        if raw!=gzip.decompress((OUT/f'sample-19-{t}.c11.gz').read_bytes()):
            raise ValueError('sample bytes differ')
        bad=bytearray(raw)
        # H(0,1) and H(1,T-1) must agree.
        bad[bad.index(10)+5]^=1
        for altered in (bad,raw[:-1],raw+b'!'):
            trial=sp.run([tmp/'recheck','19',str(t)],input=altered,capture_output=True)
            if trial.returncode!=1:
                raise ValueError('bad certificate accepted')
    print('Rejected 12 damaged samples.')


def intervals(tmp,regen):
    for t in [8,9]:
        v=tmp/f'v{t}'
        export(t,v)
        path=OUT/f'link{t}.l11.xz'
        digest=hashlib.sha256()
        with lzma.open(path) as f, sp.Popen([compile_tool(tmp,'linkcheck'),str(t),v],stdin=sp.PIPE) as p:
            with p.stdin:
                for data in iter(lambda:f.read(262144),b''):
                    digest.update(data)
                    p.stdin.write(data)
            if p.wait():
                raise ValueError('link check failed')
        print('L11 raw SHA-256',t,digest.hexdigest(),flush=True)
        if regen:
            with (HERE.parent/f'joint{t}.txt').open() as f, sp.Popen(
                    [compile_tool(tmp,'linkmake')],stdin=f,stdout=sp.PIPE) as p:
                new=hashlib.sha256()
                for data in iter(lambda:p.stdout.read(262144),b''):
                    new.update(data)
                if p.wait() or new.digest()!=digest.digest():
                    raise ValueError('different interval certificate')
            print('Regenerated L11',t,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--check',action='store_true',help='samples and both complete interval checks')
    g.add_argument('--all',action='store_true',help='also regenerate every row and both interval certificates')
    g.add_argument('--links',action='store_true',help='check and regenerate both intervals')
    g.add_argument('--block',nargs=3,type=int,metavar=('T','LOW','HIGH'))
    g.add_argument('--row',nargs=2,type=int,metavar=('R','T'))
    parser.add_argument('--emit',type=Path,help='new raw C11 file, only with --row')
    a=parser.parse_args()
    if a.emit and not a.row:
        parser.error('use --emit with --row')
    rows=read_rows()
    print('Manifest covers',len(rows),'positions',flush=True)
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        if a.row:
            r,t=a.row
            if (r,t) not in rows:
                parser.error('pair outside individual certificate inventory')
            emit_one(tmp,rows,r,t,a.emit or tmp/'cert')
        elif a.block:
            t,lo,hi=a.block
            if lo>hi or (lo,t) not in rows or (hi,t) not in rows:
                parser.error('invalid interval')
            run_block(tmp,rows,t,lo,hi)
        else:
            if not a.links:
                samples(tmp,rows)
            intervals(tmp,a.all or a.links)
            if a.all:
                for t,hi in LAST.items():
                    run_block(tmp,rows,t,19,hi)


if __name__=='__main__':
    main()
