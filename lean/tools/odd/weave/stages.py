"""Validate Weave parts at bounded concurrency. Run inside lean/ using
    LEAN_NUM_THREADS=1 lake env python3 tools/odd/weave/stages.py --jobs 2
Builds use Lake's normal cache. With --replay each data module is also
replayed. A replay failure is always fatal.
"""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import subprocess as sp
import time


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    if a.jobs<1:
        p.error('jobs must be positive')
    os.environ['LEAN_NUM_THREADS']='1'
    tools=Path('tools/odd/weave')
    for f in ('prepare.py','parts.py'):
        sp.run(['python3',tools/f],check=True)
    def check(module):
        for cmd in ([['lake','build',module]]+
                    ([['leanchecker','--verbose',module]] if a.replay else [])):
            start=time.monotonic()
            run=sp.run(cmd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            if run.returncode:
                print(run.stdout,flush=True)
                run.check_returncode()
            print(' '.join(cmd),'ok',round(time.monotonic()-start,2),flush=True)
    check('Odd.WeaveSegment')
    check('Odd.WeaveFlex')
    check('Odd.WeaveLower')
    check('Odd.WeaveVertex9')
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        for tag in ('T9','T8','V9','V8'):
            check(f'Odd.Weave{tag}Data')
            files=sorted(Path('Odd').glob(f'Weave{tag}[AB][0-9]*.lean'))
            list(pool.map(check,('Odd.'+f.stem for f in files)))
            check(f'Odd.Weave{tag}Table')


if __name__=='__main__':
    main()
