"""Join verified intervals with no gaps. No log or numerical search enters the proof."""
from pathlib import Path
import sys,hashlib,json,csv,subprocess as sp
import blocks as b
import slim
D=b.D; L=b.L; H=slim.HOME
def proved():
    low=[(a,a,'low',2*(14*a-1)+sum(max(0,min(14*a-10-z,27*a-10-2*z,(27*a-10-z)//2)) for z in range(1,14*a))) for a in range(42,81)]
    for a,z,f,nb in low+b.blocks():
        log=H/f'block{a}.log'
        out=slim.OBJ/f'Odd/KeelBlock{a}.olean'
        if not log.exists() or not out.exists():continue
        got=log.read_text()
        if 'SAVED ' not in got:continue
        x,wall,rss,sz,sha=json.loads(got.split('SAVED ')[-1])
        assert x==a and sz==out.stat().st_size
        assert sha==hashlib.sha256((L/f'Odd/KeelBlock{a}.lean').read_bytes()).hexdigest()
        data=(L/f'.lake/keel/{a}-{z}.bin').read_bytes()
        assert len(data)==nb
        yield [a,z,nb,hashlib.sha256(data).hexdigest(),wall,rss,sz,sha]
def source(plan,name):
    text=[f'import Odd.KeelBlock{a}' for a,z in plan]
    small=plan[0][0]<100
    text+=[('import Odd.KeelLowBridge' if small else 'import Odd.KeelBridge'),'','namespace E612.Odd.Keel','set_option maxHeartbeats 4000000','']
    if small:text.append('open Low')
    for a,z in plan:
        if small:
            text+=[f'theorem claim{a} {{r d : ℕ}} (l : {a}≤r) (h : r≤{a}) (hd : d=9*(3*r-1)) :',
                '    Claim r d := by',
                f'  have he : r={a} := by omega','  subst r',
                f'  exact bottom (by decide) (by decide) grid{a} page{a} cap{a} full{a} hd','']
            continue
        assert (a<=192 and z<=192) or a>=238
        kind='central (by decide) (by decide) (by decide)' if a<=192 else 'upper (by decide) (by decide)'
        text+=[f'theorem claim{a} {{r d : ℕ}} (l : {a}≤r) (h : r≤{z}) (hd : d=9*(3*r-1)) :',
         f'    Claim r d := {kind} grid{a} page{a} cap{a} full{a} l h hd','']
    def tree(plan,s):
        if len(plan)==1:return [s+f'exact claim{plan[0][0]} (by omega) (by omega) hd']
        k=len(plan)//2
        a=plan[k][0]
        assert plan[k-1][1]+1==a
        v=tree(plan[:k],s+'  ')
        return [s+f'by_cases h{a} : r<{a}',s+'· '+v[0][len(s)+2:],*v[1:],*tree(plan[k:],s)]
    lo,hi=plan[0][0],min(plan[-1][1],455)
    text+=[f'theorem {name} {{r d : ℕ}} (l : {lo}≤r) (h : r≤{hi}) (hd : d=9*(3*r-1)) :',
          '    Claim r d := by',*tree(plan,'  '),'',
          f'theorem {name}_eventual (r : ℕ) (l : {lo}≤r) (h : r≤{hi}) : Eventual r (9*(3*r-1)) :=',
          f'  (eventual_iff (by omega : 2 ≤ r)).mpr ({name} l h rfl)','end E612.Odd.Keel']
    return '\n'.join(text)+'\n'
def runs(rows):
    out=[]
    for a,z,*_ in rows:
        if not out or out[-1][-1][1]+1!=a:out.append([])
        out[-1].append((a,z))
    return out
def report(rows):
    summary=[(p[0][0],min(455,p[-1][1])) for p in runs(rows)]
    print(len(rows),summary,sum(z-a+1 for a,z in summary),flush=True)
if __name__=='__main__':
    got=list(proved())
    report(got)
    if '--write' in sys.argv:
        for plan in runs(got):
            a=plan[0][0]
            name=f'ranks{a}'
            (L/f'Odd/KeelRanks{a}.lean').write_text(source(plan,name))
        with (D/'verified.csv').open('w') as fp:
            w=csv.writer(fp,lineterminator='\n')
            w.writerow('first last bytes sha256 seconds rss_KiB olean_bytes source_sha256'.split())
            w.writerows(got)
