"""Translate frozen integer meshes into kernel computations. From lean/."""
import argparse
import json
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'atlas'))
from generate import generate
from edges import make, boundary

def encode(name,r,t):
    src = 'beam/'+name
    data = json.loads((HERE/(name+'.json')).read_text())
    points=data['vertices']
    D=data['unit']
    U=data['cutoff']
    assert (D,data['t'],data['r'],U)==(10**11,t,r,50 if t==8 else 60)
    S=max(x+z+8*abs(h) for x,z,h in points)
    W=max(2*x+z+16*abs(h) for x,z,h in points)
    if t==8:
        assert (12*D-S)*(3*r-1)>=48*D
    else:
        assert (14*D-S)*(3*r-1)>=64*D and (27*D-W)*(3*r-1)>=102*D
    def elem(x,z,h):
        assert all(type(v) is int and 0<=v<10**13 for v in (x,z,h+D))
        return x+10**13*(z+10**13*(h+D))
    def code(face):
        return sum(elem(*points[i])*10**(39*j) for j,i in enumerate(face))
    codes=list(map(code,data['faces']))
    hints=generate(t,r,src)
    assert len(codes)==len(hints)
    patch=make(name,src).split('def '+name+'Patch : Patch := ')[1].split('theorem')[0].strip()
    title=name.capitalize()
    header="""/-! Generated from the integer vertices by tools/odd/beam/encode.py. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam
set_option maxHeartbeats 96000000
set_option maxRecDepth 65536
"""
    out={}
    path='Beam'+title
    n=(len(codes)+1099)//1100
    out[path+'Spec']='import Odd.BeamCheck\n'+header+f"""
def {name} : Spec := ⟨⟨{t},{r},{U}⟩,{S},{W}⟩
end E612.Odd.Cross.Strip.Mesh.Beam
"""
    if t==9:
        return patches(data, codes, hints, out, header, path, patch)
    blocks=[]
    for i in range(n):
        low,high=i*len(codes)//n,(i+1)*len(codes)//n
        group=name+str(i)
        blocks.append(group)
        out[path+str(i)]='import Odd.'+path+'Spec\n'+header+f"""
def {group} : List (ℕ × ℕ) := [
""" + ',\n'.join(f'  ({x},{k})' for x,k in zip(codes[low:high],hints[low:high])) + f"""]

theorem {group}OK : {group}.all (fun v => check {name} v.1 v.2) = true := by
  decide +kernel
end E612.Odd.Cross.Strip.Mesh.Beam
"""
    out[path]=''.join(f'import Odd.{path}{i}\n' for i in range(n))+header+f"""
def {name}Cells := {' ++ '.join(blocks)}

theorem {name}Tests : {name}Cells.all (fun v => check {name} v.1 v.2) = true := by
  simp only [{name}Cells,List.all_append,{','.join(v+'OK' for v in blocks)},Bool.and_self]

def {name}Patch : Patch := {patch}

theorem {name}Boundary : {name}Cells.length = {len(codes)} ∧
    audit {name}.cfg ({name}Cells.map Prod.fst) {name}Patch = true := by
  decide +kernel
end E612.Odd.Cross.Strip.Mesh.Beam
"""
    return out

def patches(data, codes, hints, out, header, path, patch):
    # Sort by a spatial median, changing the splitting axis at each cut.
    vertices=data['vertices']
    faces=data['faces']
    coords=[tuple(sum(vertices[v][k] for v in f) for k in (0,1))
            for f in faces]
    def groups(ids,n):
        if n==1:return [ids]
        d=max(range(2),key=lambda j:max(coords[i][j] for i in ids)-min(coords[i][j] for i in ids))
        a=sorted(ids,key=lambda i:coords[i][d])
        k=len(ids)*(n//2)//n
        return groups(a[:k],n//2)+groups(a[k:],n-n//2)
    def key(i):
        x,z,h=vertices[i]
        return x+10**13*(z+10**13*(h+data['unit']))
    n=(len(faces)+739)//740
    chunks=groups(list(range(len(faces))),n)
    blocks=[]
    exposed=0
    for i,ids in enumerate(chunks):
        group='large'+str(i)
        blocks.append(group)
        bd=boundary([faces[j] for j in ids])
        exposed+=len(bd)
        cells=',\n'.join(f'  ({codes[j]},{hints[j]})' for j in ids)
        edges=',\n'.join(f'  ({key(u)},{key(v)})' for u,v in bd)
        out[path+str(i)]='import Odd.'+path+'Spec\nimport Odd.BeamJoin\n'+header+f"""
def {group} : List Cell := [
{cells}]
def {group}Edges : List Edge := [
{edges}]

private theorem checks : {group}.all (fun v => check large v.1 v.2) = true := by
  decide +kernel

private theorem rim : closed ({group}.map Prod.fst) {group}Edges = true := by
  decide +kernel

theorem {group}OK : Checked large {group} {group}Edges := piece checks rim
end E612.Odd.Cross.Strip.Mesh.Beam
"""
    proof=blocks[0]+'OK'
    for b in blocks[1:]:
        proof=f'join ({proof}) {b}OK'
    print('Local patches',len(blocks),'exposed directed edges',exposed)
    out[path]=''.join(f'import Odd.{path}{i}\n' for i in range(n))+header+f"""
def largeCells := {' ++ '.join(blocks)}
def largeEdges := {' ++ '.join(v+'Edges' for v in blocks)}

theorem largeTests : Checked large largeCells largeEdges :=
  {proof}

def largePatch : Patch := {patch}

theorem largeBoundary : sealedOK large largeEdges largePatch = true := by
  decide +kernel
end E612.Odd.Cross.Strip.Mesh.Beam
"""
    return out


if __name__=='__main__':
    if not __debug__: raise SystemExit('Do not disable assertions.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    for name,r,t in [('small',89,8),('large',550,9)]:
        for stem,text in encode(name,r,t).items():
            f=Path('Odd')/(stem+'.lean')
            if args.write:f.write_text(text)
            assert text==f.read_text(), f
