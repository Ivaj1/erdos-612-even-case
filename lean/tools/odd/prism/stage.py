"""Build and replay independent v13 data modules with bounded concurrency."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess as sp

LEAN = Path(__file__).resolve().parents[3]
COUNTS = {8:40, 9:47}


def run(*cmd):
    print(' '.join(cmd),flush=True)
    sp.run(cmd,cwd=LEAN,check=True,env=dict(os.environ,LEAN_NUM_THREADS='1'))


def verify(module):
    run('lake','build',module)
    run('lake','env','leanchecker','--verbose',module)
    print('Verified',module,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--t',type=int,choices=(8,9),help='default is both multipliers')
    parser.add_argument('--parts',type=int,nargs=2,metavar=('FIRST','LAST'),
                        help='inclusive indices for one multiplier, omits the aggregator')
    parser.add_argument('--jobs',type=int,default=1,help='maximum processes, default 1')
    args=parser.parse_args()
    if args.jobs<1:
        parser.error('expected at least one worker')
    if args.parts and (args.t is None or not 0<=args.parts[0]<=args.parts[1]<COUNTS[args.t]):
        parser.error('select --t and a valid nonempty part interval')
    for t in ([args.t] if args.t else [9,8]):
        start,stop=args.parts or (0,COUNTS[t]-1)
        names=[f'Odd.PrismT{t}Part{k}' for k in range(start,stop+1)]
        # Create common dependencies once before launching parallel Lake builds.
        run('lake','build',f'Odd.PrismT{t}Vertices')
        with ThreadPoolExecutor(args.jobs) as pool:
            for _ in pool.map(verify,names):
                pass
        if not args.parts:
            verify(f'Odd.PrismT{t}Table')


if __name__=='__main__':
    main()
