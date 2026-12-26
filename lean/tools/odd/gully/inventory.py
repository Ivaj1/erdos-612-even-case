"""Measure row counts without forming the price lattice or visiting each column.
These counts are diagnostics. The interval membership lemmas live in GullyHull.
"""
import csv
import os
from pathlib import Path
import subprocess
import tempfile
import argparse

here=Path(__file__).resolve().parent
out=here.parents[3]/'out/odd-v23'
def inventory():
    source=(here.parent/'slab/peaks.cpp').read_text()
    startup=source[:source.index('#ifdef NEW_GRID')]
    startup+='''    if(argc!=3)return 2;
    a=stoi(argv[1]);b=stoi(argv[2]);
    if(a<193 || b<a || b>458)return 2;
    int64_t nr=0,cells=0,longest=0;int W=14*b;
    int64_t totals=0;
    int rows=0,bands=0;
    int64_t pad=0;
'''
    mid=source[source.index('    auto hiLit='):source.index('        auto step=')]
    mid=mid.replace('if(lo<=hi)++rows;', 'if(lo<=hi){++rows;totals+=hi+1-lo;}')
    end=(here/'words.cpp').read_text().split('            auto src=')[0]
    end+='''            ++nr;cells+=h+1-l;longest=max(longest,int64_t(h+1-l));
        }
    }
    cout<<a<<","<<b<<","<<bands<<","<<pad<<","<<rows<<","<<totals<<","
        <<nr<<","<<cells<<","<<longest<<"\\n";
}
'''
    rows=[]
    with tempfile.TemporaryDirectory() as folder,(out/'blocks.csv').open() as f:
        src=Path(folder)/'census.cpp'
        src.write_text(startup+mid+end)
        exe=src.with_suffix('')
        subprocess.run([os.getenv('CXX','g++'),'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        for row in csv.DictReader(f):
            if int(row['last'])>458:break
            line=subprocess.check_output([str(exe),row['first'],row['last']],text=True)
            rows.append(list(map(int,line.split(','))))
    if len(rows)!=68 or rows[1][6:8]!=[575521,51512237] or rows[-1][6:8]!=[1335206,277028892]:
        raise ValueError('cross-check against full enumerations failed')
    return rows

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    cols='first,last,projected_triples,padded_lanes,slot_rows,slots,active_rows,active,longest'
    rows=inventory()
    text=cols+'\n'+''.join(','.join(map(str,row))+'\n' for row in rows)
    table=out/'widths.csv'
    if args.record:table.write_text(text)
    if table.read_text()!=text:raise ValueError('widths differ')
    print('All 68 blocks accounted for, including two already proved in Lean.')
    print('Remaining 66 full blocks, including the overlap at 456–458.')
    for k in range(2,8):
        print(cols.split(',')[k],sum(r[k] for r in rows[2:]))
    print('longest',max(r[-1] for r in rows[2:]))
