"""Recompute the symmetric tapes and discard each one after checking.
Usage from lean/: python3 tools/odd/beam/pack.py --all
With --rank R --output FILE, save the raw byte stream for just one block.
"""
import argparse
import csv
import hashlib
import io
import os
from pathlib import Path
import subprocess as sp
import tempfile
HERE=Path(__file__).resolve().parent
DATA=HERE.parents[3]/'out'/'odd-v19'
HASHES=HERE/'tapes.csv'

def shape(a):
    bits=(2*(85*a//100+43*a//100)).bit_length()
    n=sum(max(0,min(14*a-27-z,(27*a-44-z)//2)-z) for z in range(1,7*a))
    return n,bits,(bits*n+7)//8

def run(opt):
    with open(DATA/'blocks.csv') as f:
        rows=[tuple(map(int,row)) for row in list(csv.reader(f))[1:] if int(row[0])<=549]
    assert len(rows)==83 and rows[0][0]==193 and rows[-1][1]==549
    assert all(r[1]+1==s[0] for r,s in zip(rows,rows[1:]))
    if opt.rank is not None:
        rows=[r for r in rows if r[0]<=opt.rank<=r[1]]
        if not rows:raise ValueError('r must be in [193,549]')
    print(len(rows),'blocks,',sum(x[2]*4 for x in rows),'dense bytes,',
          sum(shape(x[0])[2] for x in rows),'packed bytes',flush=True)
    if opt.inventory:return
    if not opt.write:
        with HASHES.open() as f:
            expected={int(r[0]):r for r in list(csv.reader(f))[1:]}
    out=io.StringIO()
    wr=csv.writer(out,lineterminator='\n')
    wr.writerow('first last cells strips comparisons sweeps fields bits bytes sha256'.split())
    with tempfile.TemporaryDirectory() as work:
        source=Path(work)/'pack.cpp'
        grid=(HERE.parent/'strip/grid.cpp').read_text()
        assert grid.count('int main(')==1
        source.write_text(grid.split('int main(')[0]+(HERE/'pack.cpp').read_text())
        exe=Path(work)/'pack'
        sp.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',
                str(source),'-o',str(exe)],check=True)
        for row in rows:
            a,b=row[:2]
            res=sp.run([str(exe),str(a),str(b)],capture_output=True,check=True)
            sizes=shape(a)
            assert tuple(map(int,res.stderr.split(b',')))==row+sizes
            assert len(res.stdout)==sizes[2]
            fields= list(map(str,row+sizes))+[hashlib.sha256(res.stdout).hexdigest()]
            if not opt.write:assert fields==expected[a]
            if opt.output:
                with open(opt.output,'xb') as f:f.write(res.stdout)
            wr.writerow(fields)
            print(a,b,sizes[-1],fields[-1],flush=True)
    if opt.write: HASHES.write_text(out.getvalue())
    if opt.all:assert HASHES.read_text()==out.getvalue()

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    p=argparse.ArgumentParser(description=__doc__)
    m=p.add_mutually_exclusive_group(required=True)
    m.add_argument('--inventory',action='store_true')
    m.add_argument('--all',action='store_true')
    m.add_argument('--rank',type=int)
    p.add_argument('--output')
    p.add_argument('--write',action='store_true')
    o=p.parse_args()
    if o.write and not o.all:p.error('use --write only for the full set')
    if o.output and o.rank is None:p.error('give --rank to save one tape')
    run(o)
