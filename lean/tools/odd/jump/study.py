"""Regenerate tighter difference bounds and count the surviving active rows.
Use only one grid at a time. No generated prices are stored."""
from pathlib import Path
import csv, os, subprocess as sp, tempfile, argparse
here=Path(__file__).resolve().parent
out=here.parents[3]/'out'
def build(src,code):
    src.write_text(code)
    exe=src.with_suffix('')
    sp.run([os.getenv('CXX','g++'),'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    return exe

def driver():
    code=(here.parent/'strip/grid.cpp').read_text()
    code=code.replace('struct Grid {','int A0,B0,C0;\nstruct Grid {').replace(
        'A(85*r/100), B(43*r/100), C(23*r/100)','A(A0*r/100), B(B0*r/100), C(C0*r/100)')
    code=code[:code.index('int main(')]
    return code+"""
int main(int argc,char**argv) {
    if(argc!=6)return 2;
    int a=stoi(argv[1]),b=stoi(argv[2]);
    A0=stoi(argv[3]);B0=stoi(argv[4]);C0=stoi(argv[5]);
    if(a<199 || b<a || b>458 || A0<1 || B0<1 || C0<1 ||
       A0>85 || B0>43 || C0>23 || 2*(a*B0/100)<a*C0/100)return 2;
    Grid g(a,b);
    int its=g.solve();
    for(int i=g.E-g.M;i<=g.E+g.M;++i) {
        Row &t=g.rows[i];
        for(int j=t.first;j<=t.last;j++)
            if(*t.at(j)>g.amount(i-g.E,j))return 1;
    }
    g.verify();
    cout<<g.cells<<","<<g.strips<<","<<g.tests<<","<<its<<"\\n";
}
"""

def census():
    source=(here.parent/'slab/peaks.cpp').read_text()
    startup=source[:source.index('#ifdef NEW_GRID')]
    startup+="""
    if(argc!=6)return 2;
    a=stoi(argv[1]); b=stoi(argv[2]);
    int A=stoi(argv[3]),B=stoi(argv[4]),C=stoi(argv[5]);
    if(a<199 || b<a || b>458)return 2;
    int64_t nr=0,cells=0,totals=0,rows=0,bands=0,pad=0;int W=14*b;
"""
    mid=source[source.index('    auto hiLit='):source.index('        auto step=')]
    mid=mid.replace('if(lo<=hi)++rows;', 'if(lo<=hi){++rows;totals+=hi+1-lo;}')
    mid=mid.replace('cap=85*','cap=A*').replace('+43*','+B*').replace('-63*','-(2*B-C)*')
    end=(here.parent/'gully/words.cpp').read_text().split('            auto src=')[0]
    end+="""
            ++nr;cells+=h+1-l;
        }
    }
    cout<<bands<<","<<pad<<","<<rows<<","<<totals<<","<<nr<<","<<cells<<"\\n";
}
"""
    return startup+mid+end

def study():
    with tempfile.TemporaryDirectory() as folder:
        g=build(Path(folder)/'run.cpp',driver())
        n=build(Path(folder)/'count.cpp',census())
        with (out/'odd-v23/blocks.csv').open() as f:
            blocks=[(int(r['first']),int(r['last'])) for r in csv.DictReader(f) if 199<=int(r['first'])<=455]
        assert len(blocks)==66
        yield 'first,last,A,B,C,cells,strips,tests,sweeps,projected_triples,padded_lanes,slot_rows,slots,active_rows,active'
        for a,b in blocks:
            for slopes in [(51,12,8),(53,15,12),(62,27,20),(85,43,23)]:
                args=list(map(str,(a,b,*slopes)))
                result=sp.run([g,*args],stdout=sp.PIPE,text=True)
                if result.returncode==1:continue
                result.check_returncode()
                count=sp.check_output([n,*args],text=True)
                yield ','.join([*args,result.stdout.strip(),count.strip()])
                break
            else:raise ValueError((a,b))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    args=parser.parse_args()
    target=out/'odd-v24/study.csv'
    with target.open('w' if args.record else 'r') as f:
        for line in study():
            if args.record:print(line,file=f,flush=True)
            elif f.readline()!=line+'\n':raise ValueError(line)
            print(line,flush=True)
        if not args.record and f.read():raise ValueError('trailing input')
