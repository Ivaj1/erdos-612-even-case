"""Reproduce the v18 lattice certificates. Requires Python 3.10+ and C++17."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
DATA=HERE if (HERE/'blocks.csv').exists() else HERE.parents[3]/'out'/'odd-v18'

def read():
    with (DATA/'blocks.csv').open() as f:
        rows=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
    if any(len(x)!=6 for x in rows) or len(rows)!=175:
        raise ValueError('bad manifest')
    first=193
    for a,b,*_ in rows:
        if a!=first or b<a or b>=1600:
            raise ValueError('gap or overlap')
        first=b+1
    if first!=1600:
        raise ValueError('missing tail')
    return rows

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--all',action='store_true',help='regenerate and verify all prices')
    mode.add_argument('--rank',type=int,help='check the entire block containing this rank')
    mode.add_argument('--ranges',action='store_true',help='check only the affine bounds on all strips')
    mode.add_argument('--inventory',action='store_true',help='check only coverage and counts')
    parser.add_argument('--jobs',type=int,default=1,help='number of parallel jobs, default 1')
    args=parser.parse_args()
    rows=read()
    if args.jobs<1:
        parser.error('give a positive job count')
    if args.rank is not None:
        rows=[row for row in rows if row[0]<=args.rank<=row[1]]
        if not rows:
            parser.error('rank outside the lattice range 193 through 1599')
    print(len(rows),'blocks,',sum(b-a+1 for a,b,*_ in rows),'ranks,',
          sum(row[2] for row in rows),'prices,',sum(row[4] for row in rows),'explicit comparisons',flush=True)
    if args.inventory:
        print('Inventory only.')
        return
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'lattice'
        sp.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',
                str(HERE/'grid.cpp'),'-o',str(exe)],check=True)
        def run(row):
            a,b=row[:2]
            text=sp.check_output([exe,str(a),str(b),*(['--ranges'] if args.ranges else [])],text=True)
            if args.ranges:
                return f'{a}..{b} affine bounds only'
            if tuple(map(int,text.strip().split(',')))!=row:
                raise ValueError('unexpected counters '+text)
            return text.strip()
        with ThreadPoolExecutor(args.jobs) as pool:
            for status in pool.map(run,rows):
                print(status,flush=True)
    print('All interval guards passed.' if args.ranges else 'All requested integer checks passed.')

if __name__=='__main__':
    main()
