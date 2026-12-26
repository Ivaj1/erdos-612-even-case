"""Regenerate the v14 integer witnesses. Checks here are external to Lean."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from credit import reproduce as old
from weave.parameters import analyze
from weave.deform import surface
from weave.query import COLS, DATA, LAST, STOPS, check

def compile_interval(tmp,name):
    exe=tmp/('vary-'+name)
    if not exe.is_file():
        sp.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',HERE/(name+'.cpp'),'-o',exe],check=True)
    return exe


def manifest():
    with (DATA/'certificates.csv').open() as f:
        rows=list(csv.reader(f))[1:]
    keys=[(r,t) for t,(_,hi) in COLS.items() for r in range(19,LAST.get(t,hi)+1)]
    if [tuple(map(int,row[:2])) for row in rows]!=keys:
        raise ValueError('individual coverage')
    for row in rows:
        if len(row)!=12 or tuple(map(int,row[2:5]))!=old.CONFIG[int(row[1])]:
            raise ValueError('configuration')
    return dict(zip(keys,rows,strict=True))


def interval(tmp,t):
    sparse=HERE/f'vary{t}.txt'
    if not sparse.is_file():
        if STOPS[t]!={8:15180,9:133482}[t]:
            raise ValueError('missing interval data')
        return
    with sparse.open() as f:
        a,reach,n=map(int,next(f).split())
        table=[tuple(map(int,next(f).split())) for _ in range(35)]
    if a!=t or min(map(len,table))!=2 or max(map(len,table))!=2:
        raise ValueError('prices')
    q,start,_,rank,offset=analyze(t,reach)
    prices=[0]+[p for p,m in table]
    charges=[0]+[m for p,m in table]
    name='nine' if t==9 else 'eight'
    plan=(HERE.parents[2]/'Odd'/'VaryPlans.lean').read_text().split('def '+name+' : Plan := ')[1]
    plan=plan.split('theorem safe')[0]
    params=f'⟨⟨{t},{q},{start}⟩,{reach},{offset},{rank},'
    if not plan.startswith(params) or rank!=STOPS[t] or f'({prices} : List ℕ)' not in plan or f'({charges} : List ℤ)' not in plan:
        raise ValueError('Lean parameters or prices')
    # The bias and each scalar inequality are checked by VaryPlans in Lean.
    h=tmp/'vertices'
    chart=HERE.parent/f'joint{t}.txt'
    if t==9:
        chart=surface(tmp,HERE/'moves9.txt',h,HERE.parents[2]/'Odd'/'WeaveVertex9.lean')
    else:
        old.export(t,h)
    cmd=[compile_interval(tmp,'verify'),str(t),h,str(reach),sparse]
    digest=hashlib.sha256()
    with chart.open() as f:
        with sp.Popen([compile_interval(tmp,'rebuild'),sparse],stdin=f,stdout=sp.PIPE) as source:
            with sp.Popen(cmd,stdin=sp.PIPE) as verifier:
                for chunk in iter(lambda:source.stdout.read(2**18),b''):
                    digest.update(chunk)
                    verifier.stdin.write(chunk)
    if source.returncode or verifier.returncode:
        raise ValueError('unsuccessful interval check')
    print('V14 raw SHA-256',t,digest.hexdigest(),flush=True)
    if digest.hexdigest()!=(DATA/f'vary{t}.sha256').read_text().strip():
        raise ValueError('unexpected witness digest')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true',help='both interval checks and new C11 endpoints')
    mode.add_argument('--all',action='store_true',help='rebuild and check all C11 and V14 certificates')
    mode.add_argument('--links',action='store_true',help='rebuild and check the V14 intervals')
    mode.add_argument('--new',action='store_true',help='regenerate the added C11 rows and changed intervals')
    mode.add_argument('--block',nargs=3,type=int,metavar=('T','LOW','HIGH'))
    mode.add_argument('--row',nargs=2,type=int,metavar=('R','T'))
    parser.add_argument('--emit',type=Path,help='new raw C11 file, only with --row')
    a=parser.parse_args()
    if a.emit and not a.row:
        parser.error('use --emit with --row')
    check()
    rows=manifest()
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        if a.row:
            r,t=a.row
            if (r,t) not in rows:
                parser.error('pair outside individual certificate inventory')
            old.emit_one(tmp,rows,r,t,a.emit or tmp/'cert')
        elif a.block:
            t,lo,hi=a.block
            if lo>hi or (lo,t) not in rows or (hi,t) not in rows:
                parser.error('invalid interval')
            old.run_block(tmp,rows,t,lo,hi)
        else:
            for t in [8,9]:
                interval(tmp,t)
                if a.check:
                    with tempfile.TemporaryDirectory(dir=tmp) as leaf:
                        old.emit_one(tmp,rows,LAST[t],t,Path(leaf)/'cert')
                elif a.new:
                    old.run_block(tmp,rows,t,161,LAST[t])
            if a.all:
                for t,(_,hi) in COLS.items():
                    old.run_block(tmp,rows,t,19,LAST.get(t,hi))


if __name__=='__main__':
    main()
