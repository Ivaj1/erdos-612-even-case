"""Check the actual graphs for the v29 ranks using isolated imports."""
from lowgraph import group
import grouped as g
import collect as c
from pathlib import Path
import sys,csv

def split(a):return 'Low.' if a < 100 else ''
def axioms(intervals,all_done):
    fixed=['Keel.Boxes.covered_false','Keel.Boxes.covered_true','Keel.Boxes.tested',
           'Keel.Boxes.payout','Keel.Boxes.terminal','Cross.Strip.Keel.End.pay',
           'Cross.Strip.Keel.meet','Cross.Strip.Keel.cycle','Cross.Strip.Keel.claim']
    grid='Cross.Strip.Slab.Gully.Tile.Wide.KeelGrid.'
    fixed+=[grid+x for x in ['limit12','contactFlag','useContact','transfer9','pay9R','claim9R']]
    fixed+=['Keel.'+x for x in ['singleton','stretch','upper','central','bottom']]
    for p in intervals:
        for a,z in p:
            fixed+=['Keel.'+split(a)+x+str(a) for x in ('page','grid','cap','full')]
        fixed+=['Keel.ranks'+str(p[0][0])+'_eventual']
    if all_done:fixed+=['Keel.completed','Keel.remaining_graphs','Keel.rank_count']
    return '\n'.join('#print axioms E612.Odd.'+x for x in fixed)+'\n'

def verify(intervals,full):
    for p in intervals:
        a=p[0][0]
        text=c.source(p,'ranks'+str(a))
        file=c.L/f'Odd/KeelRanks{a}.lean'
        if full:
            if text!=file.read_text():raise ValueError(file)
        else:g.put('Odd.KeelTmp'+str(a),text)
    imports=['Odd.KeelLowBridge']+['Odd.KeelBlock'+str(a) for p in intervals for a,z in p]
    text=''.join(f'import {x}\n' for x in imports)
    text+='set_option Elab.async false\nset_option linter.all false\n'
    bodies=[c.source(p,'ranks'+str(p[0][0])) for p in intervals]
    if full:
        bodies.append((c.L/'Odd/KeelProof.lean').read_text())
    for body in bodies:
        text+='\nsection\n'+g.re.sub(r'^import [\w.]+\s*$', '',body,flags=g.re.M).strip()+'\nend\n'
    text+=axioms(intervals,full)
    text+='\nnamespace E612.Odd.Keel\n'
    for p in intervals:
        a,h=p[0][0],min(p[-1][1],455)
        for x in sorted({a,h}):
            text+=f'example : Eventual {x} {9*(3*x-1)} := ranks{a}_eventual _ (by decide) (by decide)\n'
    text+='end E612.Odd.Keel\n'
    mod='Odd.KeelProof' if full else 'Odd.KeelProgress'
    g.run(mod,text)
    log=(g.HOME/(mod+'.log')).read_text()
    assert 'sorryAx' not in log and 'Lean.ofReduceBool' not in log
    print(len(intervals),'graph intervals audited',flush=True)
if __name__=='__main__':
    if sys.argv[1:]==['--blocks']:
        import drive
        with (c.D/'verified.csv').open() as stream:
            for t in csv.DictReader(stream):drive.one(int(t['first']))
    elif sys.argv[1:]==['--progress']:
        got=list(c.proved())
        c.report(got)
        verify(c.runs(got),False)
    else:
        with (c.D/'verified.csv').open() as stream:
            rows=[(int(t['first']),int(t['last'])) for t in csv.DictReader(stream)]
        verify(c.runs(rows),True)
