"""Combine the exact generic proof sources in an isolated module for low-memory machines.
The original Lake imports remain unchanged. No previous data declarations are postulated."""
import re,sys,time,subprocess as sp,os
from pathlib import Path
from slim import LEAN,HOME,OBJ,stem,source,env,build
CUT=['Odd.Necessity','Odd.Sufficiency','Odd.WideWords']
def gather():
    texts={}
    ext=set()
    def go(x):
        if x in texts:return
        f=source(x)
        if x in CUT or not f.exists():ext.add(x);return
        t=f.read_text()
        for y in re.findall(r'^import ([\w.]+)',t,re.M):go(y)
        texts[x]=re.sub(r'^import [\w.]+\s*$', '',t,flags=re.M).strip()
    for x in ['Odd.Eventual','Odd.RimeExtra']:go(x)
    return texts,sorted(ext)
def emit():
    texts,imps=gather()
    lines=['import '+x for x in imps]+['set_option Elab.async false','set_option linter.all false']
    for name,txt in texts.items():
        lines+=['','section','-- '+name,txt,'end']
    print(len(texts),'local generic sources',imps,flush=True)
    return '\n'.join(lines)+'\n'
def put(name,txt):
    src=HOME/'source'/stem(name)
    src.parent.mkdir(exist_ok=True,parents=True)
    if not src.exists() or src.read_text()!=txt:src.write_text(txt)
    return src
def run(name,txt):
    src=put(name,txt)
    en=env()
    out=OBJ/stem(name).with_suffix('.olean')
    out.parent.mkdir(exist_ok=True,parents=True)
    p=HOME/(name+'.log')
    start=time.monotonic()
    with p.open('w') as fd:
        cmd=['lean','-R',HOME/'source','-o',out,src]
        proc=sp.Popen(cmd,env=en,stdout=fd,stderr=sp.STDOUT,cwd=LEAN)
        _,st,ru=os.wait4(proc.pid,0);proc.returncode=os.waitstatus_to_exitcode(st)
        print(name,proc.returncode,round(time.monotonic()-start,2),ru.ru_maxrss,flush=True)
        if proc.returncode:raise RuntimeError(p)
def alias(name,replacements):
    text=(LEAN/stem(name)).read_text()
    for a,b in replacements:
        assert ('import '+a+'\n') in text
        text=text.replace('import '+a+'\n',('import '+b+'\n') if b else '')
    run(name,text)
if __name__=='__main__':
    if '--bridge' not in sys.argv:
        build(CUT)
        run('Odd.KeelGeneric',emit())
    alias('Odd.KeelBridge',[('Odd.RimeSound','Odd.KeelGeneric'),('Odd.Eventual','')])
