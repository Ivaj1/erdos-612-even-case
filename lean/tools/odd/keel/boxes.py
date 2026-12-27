"""Integer branch and bound for the normalized terminal charge."""
from pathlib import Path
D=Path(__file__).resolve().parents[3]
C=4096
def go(a,b,c,d,i,j,k,l,depth=0):
 if j+l<0 or (max(2*b,b+d)<=28 if strong else max(b,d)<=14):return ".leaf"
 x=a*(C-j);y=c*(C-l)
 if (80*d*(C-k)<(1054 if strong else 1040)*C or 42*x>567*C+d*C
     or 42*y>567*C+b*C or 42*(x+y)>1134*C+d*C):return ".leaf"
 u=max(i,0,-j);v=max(k,0,-l)
 lhs=42**2*(a*u*u+3*c*v*v) - 84*max(l*42,-2*b*k)*C+42**2*max(0,2*x+2*y-27*C)*max(0,i+k)
 extra=max(-2*max(b,d)*C*C,4*42**2*C*C-4*(43*C-42*k)*max(0,1134*C+d*C-42*(x+y)))
 rhs=14*43*max(0,b+d-28,2*b-28)*C*C if strong else 0
 if lhs+extra>=rhs:return ".leaf"
 widths=[(b-a)*C/max(12,b),(d-c)*C/max(12,d),j-i-1,l-k-1]
 assert max(widths)>0
 dim=widths.index(max(widths))
 row=[a,b,c,d,i,j,k,l]
 m=(row[2*dim]+row[2*dim+1])//2
 lft=row[:];rgt=row[:]
 lft[2*dim+1]=m;rgt[2*dim]=m+int(dim<2)
 left=go(*lft,depth+1)
 right=go(*rgt,depth+1)
 return f'(.{"PQUV"[dim]} ({m}) {left} {right})'

def generate():
 out=["import Odd.KeelBoxCode","","namespace E612.Odd.Keel.Boxes","set_option maxHeartbeats 64000000","set_option maxRecDepth 8192","set_option Elab.async false"]
 for flag in (False,True):
    global strong
    strong=flag
    shape=go(1,127,7,127,-C,C,-C,C)
    ok=str(flag).lower()
    print(ok,shape.count('.leaf'))
    out.extend(['',f'private def t{ok} : Shape := {shape}',f'theorem covered_{ok} : Covered {ok} := ⟨t{ok},by decide +kernel⟩'])
 return '\n'.join(out+['end E612.Odd.Keel.Boxes'])+'\n'
if __name__=='__main__':(D/'Odd/KeelBoxes.lean').write_text(generate())
