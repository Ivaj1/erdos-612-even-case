"""Recheck just the new proofs and their graph dependencies in a clean v28 source tree.
The isolated directory never supplies oleans to Lake's regular build."""
import os,sys,subprocess as sp,time,re,shutil,resource
from pathlib import Path
LEAN=Path(__file__).resolve().parents[3]
HOME=LEAN/'.lake/keel-slim'
OBJ=HOME/'obj'
def env():
    imports=sp.check_output(['lake','env','printenv','LEAN_PATH'],text=True,cwd=LEAN).strip().split(os.pathsep)
    imports=[i for i in imports if Path(i).resolve()!=(LEAN/'.lake/build/lib/lean').resolve()]
    return dict(os.environ,LEAN_PATH=os.pathsep.join([str(OBJ),*imports]),LEAN_NUM_THREADS='1')

def stem(x):
    return Path(x.replace('.','/')+'.lean')

def source(name):
    path=LEAN/stem(name)
    if name=='Odd.SlabLeaders':
        # The final two statements concern the earlier catalog. The graph
        # proof needs only the exact generic prefix through cover_iff.
        txt=path.read_text().split('\nnamespace E612.Odd.Slab\n')[0]
        assert txt.rstrip().endswith('end E612.Odd.Cross.Strip.Slab')
        txt=txt.replace('import Odd.SlabCoherence','import Odd.SlabPeaks')
        path=HOME/'source'/stem(name)
        path.parent.mkdir(parents=True,exist_ok=True)
        if not path.exists() or path.read_text()!=txt:path.write_text(txt)
    return path

def build(roots,force=False):
    os.chdir(LEAN)
    en=env()
    seen=set()
    def go(name):
        if name in seen:return
        seen.add(name)
        if not (LEAN/stem(name)).is_file():return
        path=source(name)
        ins=re.findall(r'^import ([\w.]+)',path.read_text(),re.M)
        for x in ins:go(x)
        out=OBJ/stem(name).with_suffix('.olean')
        if not force and out.exists() and out.stat().st_mtime>=max(
          [path.stat().st_mtime]+[(OBJ/stem(x).with_suffix('.olean')).stat().st_mtime for x in ins
            if (LEAN/stem(x)).exists()]):return
        root=LEAN if path==LEAN/stem(name) else HOME/'source'
        out.parent.mkdir(parents=True,exist_ok=True)
        log=HOME/(name+'.log')
        t=time.monotonic()
        with log.open('w') as fd:
            p=sp.run(['lean','-R',root,'-o',out,path],env=en,stdout=fd,stderr=sp.STDOUT)
        print(name,p.returncode,round(time.monotonic()-t,2),flush=True)
        if p.returncode or not out.is_file():raise RuntimeError(log)
    for x in roots:go(x)
if __name__=='__main__':
    build(sys.argv[1:] or ['Odd.RimeExtra','Odd.Eventual'])
