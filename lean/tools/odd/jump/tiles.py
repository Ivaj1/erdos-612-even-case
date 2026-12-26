"""Measure aligned range records on the actual antisymmetrised price.
This is an external diagnostic, not a verification of concrete Lean data."""
from study import here,build,driver,out
import tempfile,subprocess,csv,argparse,hashlib
from pathlib import Path

def source():
    src=driver().split('int main(')[0]
    top=(here.parent/'slab/peaks.cpp').read_text().split('        auto step=')[0]
    top=top.replace('if(argc!=3)return 2;', '''if(argc!=7)return 2;
    bool reading=string(argv[3])=="read";
    if(!reading && string(argv[3])!="emit")return 2;
    A0=stoi(argv[4]); B0=stoi(argv[5]); C0=stoi(argv[6]);
    int64_t nr=0,nw=0,cells=0; Tiles stats;''')
    top=top.replace('auto price=','auto rawprice=',1).replace('    int W=14*b;', '''    int W=14*b;
    auto price=[&](int x,int z){return rawprice(x,z)-rawprice(z,x);};''')
    top=top.replace('w<=109;', 'w<=p;').replace('cap=85*','cap=A0*').replace('+43*','+B0*').replace('-63*','-(2*B0-C0)*')
    end=(here.parent/'gully/words.cpp').read_text().replace('const int slope[]','int slope[]')
    end=end.replace('        for(int z=zs.lo;', '''        budget*=2;
        for(int &v:slope)v*=2;
        for(int z=zs.lo;''')
    end=end.replace('            auto src=', '''            if(p==w)h=min(h,z);
            if(l>h)continue;
            auto src=''')
    return src+'\n#define NEW_GRID\n'+(here/'tiles.cpp').read_text()+top+end

def run(exe,item):
    a,b,A,B,C=item[:5]
    args=[exe,a,b]
    emit=subprocess.run(args+['emit',A,B,C],capture_output=True,check=True)
    read=subprocess.run(args+['read',A,B,C],input=emit.stdout,capture_output=True,check=True)
    assert read.stderr==emit.stderr
    row=read.stderr.decode().strip().split(',')
    assert row[:4]==[a,b,*item[-2:]]
    return ','.join([*row[:3],read.stdout.decode().strip().split(',',2)[2],str(len(emit.stdout)),hashlib.sha256(emit.stdout).hexdigest()])

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('starts',type=int,nargs='*',default=[199,208,453])
    opts=p.parse_args()
    with (out/'odd-v24/half.csv').open() as f:
        rows={int(r[0]):r for r in list(csv.reader(f))[1:]}
    with tempfile.TemporaryDirectory() as folder:
        exe=build(Path(folder)/'tiles.cpp',source())
        print('first,last,rows,words,cells,queries,pieces,extra_joins,nodes,bytes,sha256',flush=True)
        for a in opts.starts:
            print(run(exe,rows[a]),flush=True)
