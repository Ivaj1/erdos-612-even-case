"""Run the isolated data modules in increasing order and record only successful builds."""
from pathlib import Path
import time,resource,sys,subprocess as sp,os,tempfile,json,hashlib
import blocks as b
from slim import HOME,OBJ
def one(a):
    start=time.monotonic()
    file=b.L/f'Odd/KeelBlock{a}.lean'
    out=OBJ/f'Odd/KeelBlock{a}.olean'
    log=HOME/f'block{a}.log'
    if log.exists() and out.exists() and 'SAVED ' in log.read_text():return
    with log.open('w') as f:
        p=sp.Popen(['lean','-o',out,file],env=dict(os.environ,LEAN_PATH=str(OBJ),LEAN_NUM_THREADS='1'),cwd=b.L,stdout=f,stderr=sp.STDOUT)
        _,st,ru=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(st)
        if p.returncode or not out.exists():
            print('failed',a,p.returncode,log,flush=True)
            raise RuntimeError(a)
        k=[a,round(time.monotonic()-start,2),ru.ru_maxrss,out.stat().st_size,hashlib.sha256(file.read_bytes()).hexdigest()]
        print('SAVED '+json.dumps(k),file=f)
        print(k[:4],flush=True)
if __name__=='__main__':
    rows={x[0]:x for x in b.blocks()}
    with tempfile.TemporaryDirectory() as tmp:
        exe=b.build(tmp)
        for i in sys.argv[1:]:
            a=int(i)
            b.make(exe,rows[a])
            one(a)
