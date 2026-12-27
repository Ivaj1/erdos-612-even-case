"""Check coverage and the interface of the two proofs. Audit Lean's actual output."""
from pathlib import Path
import csv,hashlib,sys,re
import blocks,low,core,boxes,collect,check
L=blocks.L; D=blocks.D
def verify(plan):
    def match(file,s):
        if file.read_text()!=s:raise ValueError(file)
    def module(name):
        return L/f'Odd/Keel{name}.lean'
    match(module('Code'),core.code())
    match(module('Low'),low.lowcode())
    match(module('Boxes'),boxes.generate())
    wanted=[(i,i) for i in range(42,81)]+[(a,b) for a,b,*_ in blocks.blocks()]
    if [(a,z) for p in plan for a,z in p]!=wanted:raise ValueError('missing or duplicate range')
    if [(p[0][0],min(455,p[-1][1])) for p in plan]!=[(42,80),(117,192),(238,455)]:raise ValueError('coverage')
    hashes={r['path']:(r['bytes'],r['sha256']) for r in csv.DictReader((D/'binary-inputs.csv').open())}
    for (a,z),row in zip(wanted,csv.DictReader((D/'verified.csv').open()),strict=True):
        file=module('Block'+str(a))
        match(file,low.source(a) if a<100 else blocks.source(a,z))
        if row['source_sha256']!=hashlib.sha256(file.read_bytes()).hexdigest():raise ValueError(file)
        if hashes[f'lean/.lake/keel/{a}-{z}.bin']!=(row['bytes'],row['sha256']):raise ValueError(a)
    for p in plan:
        a=p[0][0]
        match(module('Ranks'+str(a)),collect.source(p,'ranks'+str(a)))
    # This also checks the printed graph statement, down to the exact equality of degrees.
    prev=(L/'Odd/FanFinish.lean').read_text()
    lhs,rhs=prev.split('theorem exact_reduction :\n    ')[1].split(' := by')[0].split(' ↔\n    ')
    src=module('Proof').read_text()
    last=module('Finish').read_text()
    if src.split('theorem completed :\n    ')[1].split(' :=')[0]!=rhs:raise ValueError('reduction RHS')
    if '('+last.split('theorem classification :\n    ')[1].split(' :=')[0]+')'!=lhs:raise ValueError('reduction LHS')
    statement=prev.split('theorem original ')[1].split(' :=')[0].replace(' (done : ¬remaining r t)','')
    if last.split('theorem original ')[1].split(' :=')[0]!=statement:raise ValueError('graph statement')
    print('Checked 143 streams, graph interfaces and all 333 ranks against the certificate sources.')

def audit(text,want):
    allowed={'propext','Classical.choice','Quot.sound'}
    if re.search(r'\berror\b|sorryAx|ofReduceBool|panic',text):raise ValueError('error or unsafe axiom encountered')
    seen=set()
    for name,lst in re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",text):
        used={x.strip() for x in lst.split(',') if x.strip()}
        if used-allowed:raise ValueError((name,used))
        seen.add(name)
    missing=set(want)-seen
    if missing:raise ValueError(sorted(missing)[:10])
    print(len(seen),'distinct declarations audited. All dependencies in',sorted(allowed))
if __name__=='__main__':
    p=collect.runs([(int(t['first']),int(t['last'])) for t in csv.DictReader((D/'verified.csv').open())])
    if len(sys.argv)==1:verify(p)
    elif sys.argv[1]=='--audit':
        audit(Path(sys.argv[2]).read_text(),[x.split()[-1] for x in check.axioms(p,True).splitlines()])
    elif sys.argv[1]=='--global-audit':
        names=re.findall(r'^#print axioms (.+)',(L/'OddKeelTests.lean').read_text(),re.M)
        audit(Path(sys.argv[2]).read_text(),['E612.Odd.Keel.'+s if s.startswith('test') else s for s in names])
    else:raise SystemExit('Use --audit LOG, --global-audit LOG or no arguments.')
