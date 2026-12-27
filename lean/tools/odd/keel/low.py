"""Integer contacts at ranks 42 through 80. The raw generator is only a witness search."""
from pathlib import Path
import sys,subprocess as sp,hashlib,tempfile
import blocks as m
from core import get
D=m.D; L=m.L

def engine():
    s=m.r.driver().split('int main(')[0]
    s=s.replace('int A0,B0,C0;','int A0,B0,C0,N,F;').replace('depth2-34)/16','depth2-N)/F')
    i=s.index('                next(u,mp);')
    j=s.index('                // A minimum',i)
    s=s[:i]+"""
                    auto adj=[&](int v,int p){
                        int l=v+j;
                        while(p<q && l+(q-p)*((l+p-1)/p)>den+2*j) ++p;
                        return p;
                    };
                    mp=adj(u,mp);mw=adj(0,mw);
                    end=j;
    """+s[j:]
    s=s.replace('} else a.jobs.push_back({k,left,right,off,cost});','''} else {
            if(!a.jobs.empty()) {
              auto &g=a.jobs.back();
              if(g.h+1==left&&g.k==k&&g.shift==off&&g.cost==cost){g.h=right;return;}
            }
            a.jobs.push_back({k,left,right,off,cost});
          }''')
    emit=(D.parent/'gully/emit.cpp').read_text()
    return s+emit.replace('a<193 || b<a || b>458','a<42 || b!=a || b>80').replace(
        'Grid g(a,b);','A0=51; B0=43; C0=23; N=26; F=12; Grid g(a,b);')

def lowcode():
    out="""import Odd.KeelCode
/-! The reciprocal product supplies only a trial integer. Every choice is
safe because an overestimate sets the first flag of the disjunction. -/
namespace E612.Odd.Keel.Low
open E612.WideWords
local notation "ℕ" => Nat
set_option maxHeartbeats 4000000

def guess (n x off p : Nat) :=
  cut n 2047 (((x + onesAt n (off+p-1))*((65535+p)/p)) >>> 16)

def contact (n x z u v a p q : Nat) :=
  if p ≤ q then
    let t := guess n x u p
    ge n (t*p) (x+onesAt n (u+p)) |||
    ge n (z+onesAt n (v+plus a a q)) (t*(q-p)+onesAt n (minus a a q))
  else ones n*H

def bound12 (n a V bound co : Nat) : Bool :=
  blank n (ge n V (onesAt n 524289) &&&
    ge n (V*12+co*a) (onesAt n (12*524288+bound*a+1))) &&
  blank n (ge n (onesAt n 524287) V &&&
    ge n (onesAt n (12*524288)+co*a) (V*12+onesAt n (bound*a+1)))

"""
    out+=get('WideGeometry',269,277).replace('Board.limit','bound12').replace('28*a-52','28*a-44').replace('27*a-43','27*a-35')
    out+=get('WideGeometry',294,300)
    out+=get('RimeExtra',14,39)
    out+=get('WideCode',73,86).replace('blank n (l','let bad := (l')
    out+="""
  blank n bad ||
    blank n (bad &&& contact n i j 0 lo a p q &&& contact n j i lo 0 a w q)
"""
    out+=get('RimeCode',23,28)
    out+=get('RimeExtra',114,144)
    return out+'\nend E612.Odd.Keel.Low\n'

def sliced(a,q):
    l=h=t=0
    for i in range(1296):
        p,w=i//36+1,i%36+1
        u,v=max(0,q-p),max(0,q-w)
        c=51*(max(0,p-q)+max(0,w-q))+43*abs(u-v)+23*min(u,v)
        if a*c+100*(27*a+max(0,q-9))<=100*a*(p+q+w):continue
        K=(2*q-27)*a+9-q
        roof=14*a+q-10-max(p,w)
        if q<=13 and (p+w+q<28 or q*roof>(p+w)*(K+roof)):continue
        D=max(0,K+roof)
        if p+w<q:D=min(D,q*max(0,K)//(q-p-w))
        n=max(0,min(14*a-1,D*w//q)+1-max(1,q+1-p,-K-max(0,p-q)*D//q))
        if h and n and (h+n>2200 or t+(n+119)//120>25):
            yield l,i
            l=i;t=h=0
        h+=n;t+=(n+119)//120
    yield l,1296

def source(a):
    T=f's{a} {a} {a}'
    out=['import Odd.KeelLow','','namespace E612.Odd.Keel.Low','set_option Elab.async false','set_option maxHeartbeats 64000000','set_option maxRecDepth 4096',
      f'noncomputable def s{a} : Stream := keelInput% {a} {a} ".lake/keel/{a}-{a}.bin"',
      f'theorem grid{a} : grid {a} = true := by decide +kernel',
      f'theorem page{a} : pages {T} = true := by decide +kernel',
      f'theorem cap{a} : SharpR {T} := by unfold SharpR; decide +kernel']
    for q in range(7,33):
        names=[]
        for i,(l,h) in enumerate(sliced(a,q)):
            name=f'u{a}_{q}_{i}'
            names.append(name)
            out.append(f'private theorem {name} : Slice9R {T} {q} {l} {h} := certify9R (by decide +kernel)')
        out.append(f'private theorem run{a}_{q} : Slice9R {T} {q} 0 1296 := '+m.chain(names,'link9R'))
    out+=m.cases('Full9R','full',T,a,32)
    return '\n'.join(out+['end E612.Odd.Keel.Low'])+'\n'
def make(exe,a):
    assert 42<=a<=80
    data=sp.check_output([exe,str(a),str(a)])
    print(a,len(data),hashlib.sha256(data).hexdigest(),flush=True)
    m.n.save(L/f'.lake/keel/{a}-{a}.bin',data)
    m.n.save(L/f'Odd/KeelBlock{a}.lean',source(a).encode())
if __name__=='__main__':
    if sys.argv[1:] == ['code']:
        (L/'Odd/KeelLow.lean').write_text(lowcode())
    else:
        import drive
        with tempfile.TemporaryDirectory() as t:
            exe=m.r.build(Path(t)/'test.cpp',engine())
            for v in sys.argv[1:]:
                if v=='--prepare':continue
                a=int(v)
                make(exe,a)
                if '--prepare' not in sys.argv:drive.one(a)
