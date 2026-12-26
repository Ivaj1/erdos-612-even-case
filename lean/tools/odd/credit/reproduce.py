"""Check the C11 samples, R12 intervals and any chosen individual certificates."""
import argparse
import csv
import gzip
import hashlib
import lzma
import os
from pathlib import Path
import subprocess as sp
import tempfile

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'catalog'))
from vertices import export

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[3]/'out'/'odd-v12'
CONFIG = {6:(24,12,6),7:(26,12,7),8:(39,8,4),9:(39,8,4)}
LAST = {6:80,7:278,8:128,9:128}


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
        sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',(HERE if name in ('verify','rebuild') else HERE.parent/'catalog')/(name+'.cpp'),'-o',exe],check=True)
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
    # Every byte read by CreditLoad.lean, compared to a fresh search.
    for t in CONFIG:
      for r in ([31] if t==6 else [23] if t==7 else range(19,24)):
        p=tmp/f'sample{r}-{t}'
        emit_one(tmp,rows,r,t,p)
        raw=p.read_bytes()
        if raw!=(HERE/f'{r}-{t}.c11').read_bytes():
            raise ValueError('witness bytes differ')
        if t>=8 and r==19 and raw!=gzip.decompress(
                (OUT.parent/'odd-v11'/f'sample-19-{t}.c11.gz').read_bytes()):
            raise ValueError('v11 sample mismatch')
        bad=bytearray(raw)
        # H(0,1) and H(1,T-1) must agree.
        pos=bad.index(10)+5
        bad[pos:pos+4]=(1+int.from_bytes(raw[pos:pos+4],"little")).to_bytes(4,"little")
        for altered,reason in ((bad,b'rotation'),(raw[:-1],b'correction length'),
                               (raw+b'!',b'correction length')):
            trial=sp.run([tmp/'recheck',str(r),str(t)],input=altered,capture_output=True)
            if trial.returncode!=1 or trial.stderr.strip()!=reason:
                raise ValueError((r,t,reason,trial.returncode,trial.stderr))
    print('Rejected 36 damaged samples.')


def intervals(tmp,regen):
    for t in [8,9]:
        v=tmp/f'v{t}'
        export(t,v)
        path=OUT/f'reserve{t}.r12.xz'
        sparse=HERE/f'reserve{t}.txt'
        reach={8:48,9:357}[t]
        from gates import bounds
        rank=bounds(t,reach,235 if t==8 else 22)
        offset=3*(reach+35-t)+1
        r=2848*reach
        bias=8544*(3*r*r+3*r+1)*(235 if t==8 else 22)
        params='⟨Joint.T%d.cfg,%d,%d,%d,%d⟩'%(t,reach,offset,rank,bias)
        if params not in (HERE.parents[2]/'Odd'/'ReservePlans.lean').read_text():
            raise ValueError('Lean plan mismatch')
        if rank!={8:15655,9:139901}[t]:
            raise ValueError('rank mismatch')
        digest=hashlib.sha256()
        with lzma.open(path) as f, sp.Popen([compile_tool(tmp,'verify'),str(t),v,str(reach)],stdin=sp.PIPE) as p:
            with p.stdin:
                for data in iter(lambda:f.read(262144),b''):
                    digest.update(data)
                    p.stdin.write(data)
            if p.wait():
                raise ValueError('link check failed')
        print('R12 raw SHA-256',t,digest.hexdigest(),flush=True)
        if regen:
            with (HERE.parent/f'joint{t}.txt').open() as f, sp.Popen(
                    [compile_tool(tmp,'rebuild'),sparse],stdin=f,stdout=sp.PIPE) as p:
                new=hashlib.sha256()
                for data in iter(lambda:p.stdout.read(262144),b''):
                    new.update(data)
                if p.wait() or new.digest()!=digest.digest():
                    raise ValueError('different interval certificate')
            print('Regenerated R12',t,flush=True)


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
