"""Recover the partition and audit every generated statement. Run inside lean/."""
import argparse
from cost import counts
from pathlib import Path
def partition(v,cap):
  n=len(v)
  j=s=0
  for i,z in enumerate(v):
    if i>j and s+z>cap:
      yield j,i,s
      s=0;j=i
    s+=z
  yield j,n,s
def glue(a,op):
  if len(a)==1:return a[0]
  k=len(a)//2
  return f'({op}.join {glue(a[:k],op)} {glue(a[k:],op)})'
def emit(t,variant):
  new=variant=='V'
  tag=variant+str(t)
  group=f'Rated.U{t}' if new else tag
  lib='Flex' if new else 'Segment'
  opening=f'open Joint.T{t} (vals)' if new else f'open Joint.T{t}'
  shifted=(tag=='V9')
  variant_file='warp9' if shifted else 'extra'+str(t)
  if shifted:
    opening=''
  if new:
    with (Path(__file__).parent/f'vary{t}.txt').open() as f:
      _,radius,_=map(int,next(f).split())
      price=[(0,0)]+[tuple(map(int,next(f).split())) for _ in range(35)]
    start={8:25878393710,9:37783962540}[t]
    record(f'Weave{tag}Data',f'''import Odd.WeaveFlex
namespace E612.Odd.Weave.{group}
set_option maxHeartbeats 3000000000
set_option maxRecDepth 10000
set_option Elab.async false
noncomputable def data : Data := weaveData% ".lake/weave/{variant_file}.raw"
def cfg : Rates :=
  ⟨⟨{t}, 100000000, {start}⟩,
   fun w => ({[c for c,m in price]} : List Nat)[w]?.getD 0,
   fun w => ({[m for c,m in price]} : List Nat)[w]?.getD 0,
   {radius}⟩
end E612.Odd.Weave.{group}
''')
  s,r=counts(variant_file if new else t)
  header=f'''namespace E612.Odd.Weave.{group}
{opening}
set_option maxRecDepth 30000
set_option maxHeartbeats 500000000
set_option Elab.async false
'''
  tail=f'\nend E612.Odd.Weave.{group}\n'
  g=[]
  for i,q in enumerate(s):
   for l,e,size in partition(q,225):
    g.append((f'g{i}_{l}',f'Slice (root cfg vals data {i}) {l} {e}',f'geometry cfg vals data {i} {l} {e-l}',size,i))
  rows=[(f'h{l}',f'Slice (row cfg data) {l} {e}',f'horizontal cfg data {l} {e-l}',size,l) for l,e,size in partition(r,2220)]
  parts=[]
  for a,letter,limit in [(g,'A',2180),(rows,'B',19600)]:
   for k,(b,e,amt) in enumerate(partition([p[3] for p in a],limit)):
    name=f'Weave{tag}{letter}{k:03d}'
    parts.append(name)
    h=f'import Odd.Weave{lib}\nimport Odd.Weave{tag}Data\nimport Odd.JointT{t}Vertices\n\n'+header
    if shifted:
      h=h.replace('import Odd.JointT9Vertices','import Odd.WeaveVertex9')
    for n,p,v,_,i in a[b:e]:
      h+=f'\ntheorem {n} : {p} :=\n  {v} (by decide +kernel)\n'
      if shifted and letter=='B':
        sub=p.replace('(row cfg data)','(lower data)')
        compute=v.replace('horizontal cfg','high')
        h+=f'\ntheorem lower{i} : {sub} :=\n  {compute} (by decide +kernel)\n'
    record(name,h+tail)
  imports=''.join(f'import Odd.{n}\n' for n in parts)
  h=imports+'\n'+header
  for i in range(60):
    h+=f'\ntheorem strip{i} : Chart cfg vals data {i} {i+1} :=\n  Chart.single '+glue([p[0] for p in g if p[-1]==i],'Slice')+'\n'
  h+='\ntheorem geometry_ok : Chart cfg vals data 0 60 :=\n  '+glue([f'strip{i}' for i in range(60)],'Chart')+'\n'
  h+='\ntheorem rows_ok : Slice (row cfg data) 0 2848 :=\n  '+glue([p[0] for p in rows],'Slice')+'\n'
  if shifted:
    h+='\ntheorem lower_ok : Slice (lower data) 0 2848 :=\n  '+glue([f'lower{p[-1]}' for p in rows],'Slice')+'\n'
  record(f'Weave{tag}Table' ,h+tail)
  print(tag, 'modules',len(parts),'proofs',len(g),len(rows),'leaves',sum(map(sum,s)),'runs',sum(r))
def record(module,text):
    path=Path('Odd')/(module+'.lean')
    expected.add(path)
    if args.write and (not path.is_file() or path.read_text()!=text):
        path.write_text(text)
    elif path.read_text()!=text:
        raise ValueError('different generated statements in '+str(path))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true',help='rewrite generated sources')
    args=p.parse_args()
    expected=set()
    for t in (9,8):
        for k in ('T','V'):
            emit(t,k)
    actual=set(Path('Odd').glob('WeaveV[89]Data.lean')) | set(Path('Odd').glob('Weave[TV][89][AB][0-9]*.lean')) | set(Path('Odd').glob('Weave[TV][89]Table.lean'))
    if actual!=expected:
        raise ValueError(actual^expected)
