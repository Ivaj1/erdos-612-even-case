"""Read-only inventory of v26 and scheduling projection. No price allocation."""
from pathlib import Path
import csv,sys,shutil
here=Path(__file__).resolve().parent
lean=here.parents[2]
sys.path.insert(0,str(here.parent/'tile'))
from census import interval

def schedule(a,b,sharp):
    # The fallback uses the proved general cap even if a separate search
    # found a slightly sharper rate at 211. Stripe height is 120 here.
    A,B,C=(51,12,8) if sharp else (85,43,23)
    n=z=rows=0
    for q in range(7,37):
        last=q if q>=14 else (36 if sharp else 109)
        for p in range(1,last+1):
            for w in range(1,last+1):
                u,v=max(0,q-p),max(0,q-w)
                cost=A*(max(0,p-q)+max(0,w-q))+B*abs(u-v)+C*min(u,v)
                if a*cost+100*(27*a+max(0,q-9))<=100*a*(p+q+w):
                    continue
                first=interval(a,b,p,q,w)
                if first is None or interval(a,b,w,q,p) is None:
                    continue
                edge,h=first
                n+=1
                z+=edge+(h+119)//120
                rows+=edge+h
    return n,z,rows,rows*14*b

def project():
    old=lean.parent/'out/odd-v25/stripes.csv'
    with old.open() as stream:
        data=[tuple(map(int,row)) for row in list(csv.reader(stream))[1:]]
    assert data[2][:2]==(205,207)
    assert schedule(205,207,True)==(546,2383,209832,608093136)
    rows=data[3:]
    assert len(rows)==63 and rows[0][0]==208 and rows[-1][1]==458
    assert all(x[1]+1==y[0] for x,y in zip(rows,rows[1:]))
    totals=[0]*4
    for a,b,A,B,C,cells,size,*rest in rows:
        sharp=(A,B,C)==(51,12,8)
        assert size==2*(14*b-1)+2*cells
        counts=schedule(a,b,sharp)
        if not sharp:
            print('Projecting fallback',a,b,'bytes',size,'triples, stripes, rows, lanes',counts)
        if sharp or (A,B,C)==(85,43,23):
            assert counts[0]==rest[0] and counts[2:]==tuple(rest[3:])
        totals=[x+y for x,y in zip(totals,counts)]
    print('Remaining 63 streams from v25, total and largest in bytes',
          sum(row[6] for row in rows),max(row[6] for row in rows))
    print('Projected triples, stripes, rows, lanes using the two v26 schedules',*totals)

def storage():
    for label,modules in [
            ('205','WideWords WideCode WideGeometry WideSound WideRun2050 WideRun2051 WideRun2052 WideBlock205'),
            ('radial','RadialLedger RadialRegions Radial8 Radial9 RadialLocal'),
            ('finish','WideFinish')]:
        paths=[]
        for name in modules.split():
            for path in ['lib/lean/Odd','ir/Odd']:
                paths.extend(p for p in (lean/'.lake/build'/path).glob(name+'.*') if p.is_file())
        def sizes(suffix):
            return sum(p.stat().st_size for p in paths if p.name.endswith(suffix))
        print(label,'bytes of build outputs',sizes(''),'including olean',sizes('.olean'),
              'and temporary setup descriptions',sizes('.setup.json'))
    witness=lean/'.lake/wide/205-207.bin'
    if witness.is_file():print('v26 input bytes',witness.stat().st_size)
    print('Available bytes on this volume',shutil.disk_usage(lean).free)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python without -O')
    project()
    storage()
