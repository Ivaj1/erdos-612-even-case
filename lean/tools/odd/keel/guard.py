from pathlib import Path
import zipfile,json,sys,hashlib
from collect import proved,runs,report,L,H
import subprocess as sp
rows=list(proved())
report(rows)
p=Path(sys.argv[1]).resolve()
with zipfile.ZipFile(p,'x',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    def add(path):
        z.write(path,str(path.relative_to(L.parent)))
    for f in sorted((L/'tools/odd/keel').glob('*.py')):add(f)
    for f in sorted((L/'Odd').glob('Keel*.lean')):
        if f.stem.startswith('KeelBlock') and int(f.stem[9:]) not in [r[0] for r in rows]:continue
        add(f)
    z.writestr('out/odd-v29/saved.json',json.dumps({'base':'public a4310f4 + private v28.patch.gz','phase':'reconstruction checkpoint. See graph-source.lean for proved intervals. Other rows here are data modules only.','data_modules':rows},indent=2)+'\n')
    if (H/'obj/Odd/KeelProgress.olean').exists():
        z.write(H/'source/Odd/KeelProgress.lean','out/odd-v29/graph-source.lean')
        z.write(H/'Odd.KeelProgress.log','out/odd-v29/graph-axioms.log')
    for a,*r in rows:z.write(H/f'block{a}.log',f'out/odd-v29/blocks/{a}.log')
    z.writestr('out/odd-v29/resume.txt','Lean 4.37.1. Run from lean/ after lake exe cache get.\npython3 tools/odd/keel/slim.py Odd.KeelLow Odd.KeelTerminal\npython3 tools/odd/keel/low.py '+' '.join(str(i[0]) for i in rows if i[0]<100)+'\npython3 tools/odd/keel/drive.py '+' '.join(str(i[0]) for i in rows if i[0]>100)+'\npython3 tools/odd/keel/grouped.py\npython3 tools/odd/keel/lowgraph.py\npython3 tools/odd/keel/check.py --progress\n')
with zipfile.ZipFile(p) as f:assert f.testzip() is None
print(p.name,p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())
