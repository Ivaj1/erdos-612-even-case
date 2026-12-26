"""Reproduce the two unscaled jump paths used in Odd.BeamSeparation."""
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

base=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Run without -O.')
source=(base.parents[2]/'Odd/BeamSeparation.lean').read_text()
with tempfile.TemporaryDirectory() as work:
    exe=Path(work)/'path'
    sp.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',str(base/'findpath.cpp'),'-o',str(exe)],check=True)
    for r,a in [(197,193),(549,537)]:
        out=sp.check_output([exe,str(r),str(a)],text=True).splitlines()
        moves=[list(map(int,s.split())) for s in out[:-1]]
        body=source.split(f'def path{r} : List Step := [')[1].split(']')[0]
        codes=[list(map(int,s)) for s in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',body)]
        assert codes==[m[2:5] for m in moves]
        x,z,*_,val=moves[0]
        assert f'good {r} {x} {z} path{r} = true ∧ total {r} path{r} = -{val}' in source
        print('r',r,'earlier',a,'moves',len(codes),'start',x,z,'end',out[-1],'total',-val)
