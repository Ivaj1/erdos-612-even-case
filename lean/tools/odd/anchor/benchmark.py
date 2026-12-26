"""Measure checked reductions on two deterministic samples. No graph claim.
Run in lean/ after building Odd.AnchorScan. Temporary sources only.
"""
import csv
import hashlib
import os
from pathlib import Path
import resource
import subprocess as sp
import tempfile
import time
from profile import instrument,BEAM

def generate(folder):
    src=folder/'bench.cpp'
    code=instrument().replace('bool save=n>longest;',
        'bool save=scans%(r==193?109:269)==0 && scans/(r==193?109:269)<=4096;')
    code=code.replace('sample=f.str();','cerr<<f.str()<<endl;')
    src.write_text(code)
    exe=src.with_suffix('')
    sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    with (BEAM/'tapes.csv').open() as f:
        rows=list(csv.reader(f))[1:]
    def rev(code):
        return '0x'+''.join(reversed([code[i:i+3] for i in range(0,len(code),3)]))
    lean=folder/'Bench.lean'
    with lean.open('w') as f:
        print('import Odd.AnchorScan\nopen E612.Odd.Cross.Strip.Fixed.Scan\n'
              'set_option Elab.async false\nset_option maxHeartbeats 3000000',file=f)
        for row in [rows[0],rows[70]]:
            out=sp.run([exe,*row[:2]],capture_output=True,check=True)
            samples=out.stderr.decode().splitlines()
            assert samples[-3].split(',')==row[:-1] and hashlib.sha256(out.stdout).hexdigest()==row[-1]
            assert len(samples)==4096+3
            entries=pad=0
            for j,line in enumerate(samples[:-3]):
                a,x,L,R,z,p,q,w,m,s,sc,t,tc=line.split()
                n=(int(m)+1)//2
                entries+=int(m)
                pad+=int(m)%2
                assert len(sc)==len(tc)==n*6
                if j%64==0:print(f'theorem sample{a}_{j} : [',file=f)
                end=',' if j%64<63 else '].all id = true := by decide +kernel'
                print(f'  check ⟨{s},{rev(sc)}⟩ ⟨{t},{rev(tc)}⟩ {n} {a} {p} {q} {w}{end}',file=f)
            print('ranks',*row[:2],4096,'batches',entries,'actual comparisons',pad,'padding',flush=True)
    return lean

def main():
    if not __debug__:raise SystemExit('Run without -O.')
    env=dict(os.environ,LEAN_NUM_THREADS='1')
    with tempfile.TemporaryDirectory() as d:
        folder=Path(d)
        lean=generate(folder)
        print('temporary Lean bytes',lean.stat().st_size,hashlib.sha256(lean.read_bytes()).hexdigest(),flush=True)
        for name in ['ImportOnly','Bench']:
            if name=='ImportOnly':(folder/'ImportOnly.lean').write_text('import Odd.AnchorScan\n')
            start=time.monotonic()
            sp.run(['lake','env','lean','--root',folder,folder/(name+'.lean')],env=env,check=True)
            print(name,'wall seconds',round(time.monotonic()-start,3),'cumulative child max RSS KiB',
                  resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)
if __name__=='__main__':main()
