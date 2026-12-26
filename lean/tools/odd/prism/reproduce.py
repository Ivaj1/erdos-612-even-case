"""Regenerate the v13 integer witnesses. Checks here are external to Lean."""
import argparse
import csv
import hashlib
import lzma
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from credit import reproduce as old
from prism.limits import bounds, shift_at
from prism.query import COLS, DATA, LAST, STOPS, check

REACH = {8:46,9:340}
BIAS = {8:235,9:22}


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


def interval(tmp,t,regen):
    reach=REACH[t]
    plan=HERE.parents[2]/'Odd'/'PrismReach.lean'
    rank=bounds(t,reach,BIAS[t])
    offset=shift_at(t,reach)
    rad=2848*reach
    beta=8544*(3*rad**2+3*rad+1)*BIAS[t]
    params='⟨Joint.T%d.cfg,%d,%d,%d,%d⟩'%(t,reach,offset,rank,beta)
    if params not in plan.read_text() or rank!=STOPS[t]:
        raise ValueError('plan mismatch')
    prior=reach=={8:48,9:357}[t]
    path=(old.OUT if prior else DATA)/f'reserve{t}.r12.xz'
    sparse=(old.HERE if prior else HERE)/f'reserve{t}.txt'
    vertices=tmp/f'v{t}'
    old.export(t,vertices)
    digest=hashlib.sha256()
    with lzma.open(path) as f, sp.Popen([old.compile_tool(tmp,'verify'),str(t),
                                        vertices,str(reach)],stdin=sp.PIPE) as p:
        with p.stdin:
            for data in iter(lambda:f.read(262144),b''):
                p.stdin.write(data)
                digest.update(data)
        if p.wait():
            raise ValueError('interval check failed')
    print('R12 raw SHA-256',t,digest.hexdigest(),flush=True)
    if regen:
        with (HERE.parent/f'joint{t}.txt').open() as f, sp.Popen(
                [old.compile_tool(tmp,'rebuild'),sparse],stdin=f,stdout=sp.PIPE) as p:
            new=hashlib.sha256()
            for block in iter(lambda:p.stdout.read(262144),b''):
                new.update(block)
            if p.wait() or new.digest()!=digest.digest():
                raise ValueError('different R12 data')
        print('Regenerated R12',t,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true',help='both interval checks and new C11 endpoints')
    mode.add_argument('--all',action='store_true',help='rebuild and check all C11 and R12 certificates')
    mode.add_argument('--links',action='store_true',help='rebuild and check both R12 files')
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
                if not a.new or REACH[t]!={8:48,9:357}[t]:
                    interval(tmp,t,not a.check)
                if a.check:
                    old.emit_one(tmp,rows,LAST[t],t,tmp/f'cert{t}')
                elif a.new:
                    old.run_block(tmp,rows,t,129,LAST[t])
            if a.all:
                for t,(_,hi) in COLS.items():
                    old.run_block(tmp,rows,t,19,LAST.get(t,hi))


if __name__=='__main__':
    main()
