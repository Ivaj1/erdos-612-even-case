"""Compute a bounded C11 batch. Keep new search results separate from the release."""
import argparse
import csv
import os
import subprocess as sp
import tempfile
from pathlib import Path
from reproduce import CONFIG, OUT, chart, compile_tool


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('t',type=int,choices=range(6,10))
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('log',type=Path,help='new CSV path or earlier partial log of this batch')
    a=p.parse_args()
    t=a.t
    U,K,L=CONFIG[t]
    T=3*a.hi*t
    R=T-t+U
    if not 19<=a.lo<=a.hi<=1024 or (R+1)**2>400000000 or (R+1)*(R+2)//2*U>6000000000:
        p.error('batch outside the dimensions supported by the C++ checker')
    print('Largest raw certificate arrays in bytes',4*T*T+(R+1)*(R+2)//2*U,flush=True)
    with (OUT/'certificates.csv').open() as f:
        header=f.readline()
    if a.log.resolve().is_relative_to(OUT.resolve()):
        p.error('choose a separate work directory')
    start=a.lo
    if a.log.exists():
        with a.log.open() as f:
            if f.readline()!=header:
                raise ValueError('unexpected header')
            for row in csv.reader(f):
                if len(row)!=12 or list(map(int,row[:5]))!=[start,t,U,K,L] or start>a.hi:
                    raise ValueError('unexpected log contents')
                start+=1
    else:
        with a.log.open('x') as f:
            f.write(header)
    if start>a.hi:
        print('No new rows requested.')
        return
    with tempfile.TemporaryDirectory() as d,a.log.open('a') as log:
        tmp=Path(d)
        cmd=[compile_tool(tmp,'make'),*map(str,[start,a.hi,t,U,K,L])]
        with chart(tmp,t).open() as surface,sp.Popen(cmd,stdin=surface,stdout=sp.PIPE,text=True) as proc:
            for line in proc.stdout:
                fields=line.strip().split(',')
                if len(fields)!=12 or [int(v) for v in fields[:5]]!=[start,t,U,K,L] or not line.endswith('\n'):
                    raise ValueError('unexpected output')
                log.write(line)
                log.flush()
                os.fsync(log.fileno())
                print('Verified externally',start,t,flush=True)
                start+=1
            if proc.wait()!=0 or start!=a.hi+1:
                raise SystemExit('No decision on the unfinished ranks. Completed rows were saved.')


if __name__=='__main__':
    main()
