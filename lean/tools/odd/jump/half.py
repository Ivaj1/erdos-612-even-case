"""Census of the half plans. No dense price arrays are used."""
from study import census, out, build
import csv, subprocess, tempfile, argparse
from pathlib import Path

def results():
    code=census().replace('for(int w=1;w<=109;', 'for(int w=1;w<=p;')
    assert 'for(int w=1;w<=p;' in code
    # Edges describes the uncut active row. Clip only after checking its endpoints.
    code=code.replace('++nr;cells+=h+1-l;', '''if(p==w)h=min(h,z);
            if(l>h)continue;
            ++nr;cells+=h+1-l;''')
    with tempfile.TemporaryDirectory() as folder:
        exe=build(Path(folder)/'count.cpp',code)
        with (out/'odd-v24/study.csv').open() as f:
            for row in csv.DictReader(f):
                args=[row[k] for k in ['first','last','A','B','C']]
                vals=subprocess.check_output([exe,*args],text=True).strip()
                yield ','.join(args+[vals])

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    rows=list(results())
    names='first,last,A,B,C,projected_triples,padded_lanes,slot_rows,slots,active_rows,active'
    file=out/'odd-v24/half.csv'
    data=names+'\n'+'\n'.join(rows)+'\n'
    if args.record:file.write_text(data)
    if file.read_text()!=data:raise ValueError('half census differs')
    def read(name):
        with (out/name).open() as f:
            return [r for r in csv.DictReader(f) if 199<=int(r['first'])<=455]
    tables=[read(x) for x in ('odd-v23/widths.csv','odd-v24/study.csv','odd-v24/half.csv')]
    assert all(len(t)==66 for t in tables)
    for a,b,c in zip(*tables):
        assert (a['first'],a['last'])==(b['first'],b['last'])==(c['first'],c['last'])
    print('66 blocks, columns for v23, tighter gradients, then reflection')
    for k in names.split(',')[5:]:
        v=[sum(int(r[k]) for r in t) for t in tables]
        assert v[0]>=v[1]>=v[2]>0
        print(k,*v,'ratio %.3f'%(v[0]/v[2]))
