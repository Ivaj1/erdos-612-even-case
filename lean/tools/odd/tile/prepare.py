"""Build one compressed certificate at a time. No dense price files."""
from pathlib import Path
import argparse,subprocess,tempfile,sys,hashlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'jump'))
from study import driver,build
def generate(starts):
    p=here.parents[2]/'.lake/tile'
    p.mkdir(exist_ok=True,parents=True)
    source=driver().split('int main(')[0]+(here.parent/'gully/emit.cpp').read_text().replace(
        'Grid g(a,b);','A0=51;B0=12;C0=8; Grid g(a,b);')
    with tempfile.TemporaryDirectory() as tmp:
        exe=build(Path(tmp)/'write.cpp',source)
        for a in starts:
            if a not in (199,202):raise ValueError(a)
            f=p/f'{a}-{a+2}.bin'
            data=subprocess.check_output([exe,str(a),str(a+2)])
            if f.exists():
                if data!=f.read_bytes():raise ValueError(f'Existing certificate differs: {f}')
            else:
                with f.open('xb') as out:out.write(data)
            print(f.name,len(data),hashlib.sha256(data).hexdigest())
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('first',type=int,nargs='*',default=[199,202])
    generate(ap.parse_args().first)
