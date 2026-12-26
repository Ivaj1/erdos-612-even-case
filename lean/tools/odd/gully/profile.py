"""Measure row interval upper bounds on the actual relaxed and tight sets."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
here=Path(__file__).resolve().parent
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--extra',action='store_true')
    args=ap.parse_args()
    src=(here.parent/'strip/grid.cpp').read_text().split('int main(')[0]
    top=(here.parent/'slab/peaks.cpp').read_text().split('        for(int z=zs.lo;z<=zs.hi;++z)for(int x=')[0]
    top=top.replace('    int W=14*b;', '    int64_t tilted[2]={},segments[2]={},active=0,nonempty=0,anchors=0,runs=0;\n    int W=14*b;')
    with tempfile.TemporaryDirectory() as tmp:
        cpp=Path(tmp)/'probe.cpp'
        cpp.write_text(src+'\n#define NEW_GRID\n'+top+(here/'segments.cpp').read_text())
        exe=cpp.with_suffix('')
        subprocess.run([os.getenv('CXX','g++'),'-O3','-std=c++17',str(cpp),'-o',str(exe)],check=True)
        print('a,b,live_triples,slots,tight,tight_rows,tight_leaders,budget_spans,max_spans,monotone_runs,tilt_budget,tilt_max',flush=True)
        for a,b in [(196,198),(199,201)]+([(295,298),(453,458)] if args.extra else []):
            subprocess.run([str(exe),str(a),str(b)],check=True)
