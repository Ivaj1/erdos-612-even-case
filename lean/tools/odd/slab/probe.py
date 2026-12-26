"""Profile frontier reduction with opposite neighbours and eight rays. Diagnostic only."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--extra',action='store_true',help='regenerate three other v18 grids')
args=p.parse_args()
print('first,last,bands,padded_lanes,nonempty_rows,slots,fronts,horizontal,both_axes,four_directions,neighbours,radius16,tight',flush=True)
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/'measure'
    def compile_cpp(src):
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',src,'-o',exe],check=True)
    compile_cpp(HERE/'peaks.cpp')
    subprocess.run([exe,HERE.parents[2]/'.lake/slab/193-195.grid'],check=True)
    if args.extra:
        grid=(HERE.parent/'strip/grid.cpp').read_text().split('int main(')[0]
        src=exe.with_suffix('.cpp')
        src.write_text('#define NEW_GRID\n'+grid+(HERE/'peaks.cpp').read_text())
        compile_cpp(src)
        for a,b in [(196,198),(295,298),(453,458)]:
            subprocess.run([exe,str(a),str(b)],check=True)
