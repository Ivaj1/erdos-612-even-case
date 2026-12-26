"""Produce and replay a relative-cut witness on any of the v18 blocks
through 453--458. This is an external test of the v23 representation.
The Lean theorem coded_iff does not validate these experiments.
"""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

here=Path(__file__).resolve().parent
def build(folder,measure=False):
    base=(here.parent/'strip/grid.cpp').read_text().split('int main(')[0]
    top=(here.parent/'slab/peaks.cpp').read_text().split('        auto step=')[0]
    top=top.replace('if(argc!=3)return 2;', '''if(argc!=4)return 2;
    bool reading=string(argv[3])=="read";
    if(!reading && string(argv[3])!="emit")return 2;
    int64_t nr=0,nw=0,cells=0;''')
    if measure:
        top=(here/'trace.cpp').read_text()+top.replace('int W=14*b;', 'int W=14*b; Reuse stats(W);')
    cpp=folder/'tilt.cpp'
    cpp.write_text(base+'\n#define NEW_GRID\n'+top+(here/'words.cpp').read_text())
    exe=cpp.with_suffix('')
    subprocess.run([os.getenv('CXX','g++'),'-O3','-std=c++17',str(cpp),'-o',str(exe)],check=True)
    return exe

def trial(exe,a,b,save=None):
    cmd=[exe,str(a),str(b)]
    out=subprocess.run(cmd+['emit'],check=True,capture_output=True)
    res=subprocess.run(cmd+['read'],input=out.stdout,check=True,capture_output=True)
    if res.stderr!=out.stderr or res.stdout:raise ValueError('producer and consumer disagree')
    print(out.stderr.decode().strip(),len(out.stdout),hashlib.sha256(out.stdout).hexdigest(),sep=',',flush=True)
    if save:
        with (save/f'{a}-{b}.cuts').open('xb') as f:f.write(out.stdout)
    if a==196:
        # A zero word is a one-cell segment, including at the right edge.
        for raw,err in ((out.stdout[:-1],3),(out.stdout+b'\0',8),(b'\xff\xff\x7f',5)):
            bad=subprocess.run(cmd+['read'],input=raw,capture_output=True)
            if bad.returncode!=err:raise ValueError(('unexpected rejection code',bad.returncode,err))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',type=Path,help='write new .cuts files to an existing directory')
    ap.add_argument('starts',nargs='*',type=int,default=[196,199])
    args=ap.parse_args()
    with (here.parents[3]/'out/odd-v23/blocks.csv').open() as f:
        blocks={int(v['first']):int(v['last']) for v in csv.DictReader(f) if int(v['last'])<=458}
    print('first,last,rows,points,words,bytes,sha256',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=build(Path(tmp))
        for a in args.starts:
            if a not in blocks:ap.error(f'not an eligible block start: {a}')
            trial(exe,a,blocks[a],args.save)
