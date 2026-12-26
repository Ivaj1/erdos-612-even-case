"""Regenerate the v22 cropped C11 inputs and compare the Lean sources."""
import argparse
from pathlib import Path
import hashlib
import sys
import tempfile

HERE=Path(__file__).resolve().parent
LEAN=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from anchor.prepare import write_module, crop, read_rows, emit_one
TARGET=LEAN/'.lake/slab'
RANGES={8:range(42,45),9:range(38,41)}

def source(r,t):
    return (write_module(r,t).replace('Odd.AnchorBox','Odd.SlabBroad')
            .replace('Table.Box','Table.Broad').replace('walls ','walls12 ')
            .replace('Credit.row ','row12 ').replace('.lake/anchor/','.lake/slab/')
            .replace('anchor/prepare.py','slab/small.py'))

def run(write,check):
    TARGET.mkdir(parents=True,exist_ok=True)
    records=read_rows()
    hashes=[]
    with tempfile.TemporaryDirectory(dir=TARGET) as folder:
        tmp=Path(folder)
        for t,ranks in RANGES.items():
            for r in ranks:
                path=LEAN/'Odd'/f'SlabC{r}T{t}.lean'
                code=source(r,t)
                if write and (not path.exists() or path.read_text()!=code):path.write_text(code)
                if path.read_text()!=code:raise ValueError(path)
                file=TARGET/f'{r}-{t}.c11'
                if not file.exists() or check:
                    raw=tmp/file.name
                    emit_one(tmp,records,r,t,raw)
                    packed=crop(raw.read_bytes(),r,t)
                    raw.unlink()
                    if file.exists():
                        if packed!=file.read_bytes():raise ValueError(file)
                    else:
                        with file.open('xb') as dst:dst.write(packed)
                row=hashlib.sha256(file.read_bytes()).hexdigest()+'  '+file.name
                print(row,flush=True)
                hashes.append(row)
    data='\n'.join(hashes)+'\n'
    path=HERE/'small.sha256'
    if write:path.write_text(data)
    if path.read_text()!=data:raise ValueError(path)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    run(args.write,args.check)
