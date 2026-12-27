"""Reproduce the smaller remaining strip schedule. A row is an external
witness, never proof that the corresponding Lean check has succeeded."""
from pathlib import Path
import argparse, csv, hashlib, io, subprocess as sp, tempfile
import prepare as generator

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
TABLE=ROOT/'out/odd-v28/next-rime.csv'
RATES=[(51,12,8),(51,43,23)]

def plan():
    code=generator.driver().replace('a<199','a<116').replace('b>458','b>192')
    # Early rejection only affects the choice of candidate. A row is accepted
    # only after all checks in Grid.verify(), including both endpoint caps.
    code=code.replace('if(!changed)return it;', '''if(!changed)return it;
            for (int k=E-M;k<=E+M;++k) {
                Row &t=rows[k];
                for(int j=t.first;j<=t.last;j++)
                    if(*t.at(j)>amount(k-E,j))throw 1;
            }''').replace('int its=g.solve();','int its; try {its=g.solve();} catch(int){return 1;}')
    with tempfile.TemporaryDirectory() as tmp:
        exe=generator.build(Path(tmp)/'test.cpp',code)
        a=116
        while a<=192:
            attempts=[(b,RATES[0]) for b in range(min(192,a+2),a-1,-1)]+[(a,RATES[1])]
            for b,rates in attempts:
                p=sp.run([exe,*map(str,(a,b,*rates))],capture_output=True,text=True)
                if p.returncode==1:continue
                p.check_returncode()
                counts=list(map(int,p.stdout.strip().split(',')))
                if len(counts)!=4:raise ValueError(counts)
                break
            else:raise ValueError(f'no witness for {a}')
            yield [a,b,*rates,*counts]
            a=b+1

def render():
    o=io.StringIO()
    w=csv.writer(o,lineterminator='\n')
    w.writerow('a b A B C cells strips tests sweeps'.split())
    for row in plan():
        print(*row,flush=True)
        w.writerow(row)
    return o.getvalue().encode()

def schedule():
    a=116
    with TABLE.open() as fp:
        for row in csv.DictReader(fp):
            u,b,A,B,C=[int(row[key]) for key in ('a','b','A','B','C')]
            if not (u==a<=b<=min(a+2,192) and (A,B,C) in RATES):
                raise ValueError(row)
            yield a,b,(A,B,C)==RATES[1]
            a=b+1
    if a!=193:raise ValueError('incomplete queue')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group()
    g.add_argument('--record',action='store_true')
    g.add_argument('--recompute',action='store_true')
    args=ap.parse_args()
    if args.record:TABLE.write_bytes(render())
    if args.recompute and TABLE.read_bytes()!=render():raise ValueError(TABLE)
    rows=list(schedule())
    print(len(rows),'candidate blocks for',sum(b+1-a for a,b,_ in rows),'ranks,',
          sum(large for _,_,large in rows),'with relaxed slopes')
    print(hashlib.sha256(TABLE.read_bytes()).hexdigest(),TABLE.name)
if __name__=='__main__':main()
