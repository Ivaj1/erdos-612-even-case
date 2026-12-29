import CliffStep
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
open Flint Hill Bank Spire
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

theorem conic (f : Face r x L p q w ∧ Aux r x L p q w)
    (g : Face u d z p q w ∧ Aux u d z p q w) :
    Face (r+u) (x+d) (L+z) p q w ∧ Aux (r+u) (x+d) (L+z) p q w := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩:=f
  obtain ⟨⟨a',b'⟩,⟨c',e'⟩⟩:=g
  unfold Face Aux
  exact ⟨⟨by grind,fun h => by have :=b h;have :=b' h;grind⟩,⟨by grind,fun h=>by
    have :=e h;have :=e' h;grind⟩⟩

def Last (i x L z R : Int) := 1000*(2945*i*(z-R))*L+1000*(2945*i*(x-L))*z
def Debt (i x L m : Int) := 51000000*2945*i*(x-L)*(-m)

theorem sliceStep (hr : 10000≤r) (g : 1≤u) (gi : 1≤i) (c : Shift (2945*u*r) b)
    (s : Flint.band r x L) (j : R≤z) (v : Window r L x y z R p q w)
    (t : p+q+w≤26) (hu : u=i*((x-L)+(z-R)))
    (a : Zone r b u x L) (e : Floor (2945*u*r) b 0 (15*Last i x L z R)) :
    Carry (2945*u*r) b (Loc u x L) (Ht r u x L) 0 (15*Last i x L z R)
      (Debt i x L (p+q+w-27)) := by
  have p1:=Int.mul_nonneg (show 0≤2945*i by omega) (show 0≤z-R by omega)
  have p2:=Int.mul_nonneg (show 0≤2945*i by omega) (show 0≤x-L by have :=s.1;omega)
  have m:=short v.toStep (by omega)
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩⟩:=facets hr v.toStep
  have T:=valid hr g c a s m a1 b1 v.hL
  have A:=facesFit m a1 b1 (by omega) p1
  have B:=facesFit m a2 b2 (by omega) p2
  have C:=conic A B
  rw [show 2945*i*(z-R)*r+2945*i*(x-L)*r=2945*u*r by rw [hu];grind,
      show 1000*(2945*i*(z-R))*(x-L)+1000*(2945*i*(x-L))*(R-z)=0 by grind] at C
  have o : 0≤Last i x L z R := by
    have :=Int.mul_nonneg (show 0≤1000*(2945*i*(z-R)) by omega) (show 0≤L by have :=v.hL;omega)
    have :=Int.mul_nonneg (show 0≤1000*(2945*i*(x-L)) by omega) (show 0≤z by have :=v.hz;omega)
    unfold Last;omega
  have U:=realize m (show Cut (2945*u*r) b 0 (Last i x L z R) from
    ⟨c,by simpa using e,o⟩) C
  have z0 : 0≤Loc u x L :=
    Int.mul_nonneg (show 0≤1000*2945*u by omega) (show 0≤x-L by have :=s.1;omega)
  have h:=v.left;have k:=v.right
  have Z:=transit T U z0 (show Loc u x L-0=1000*(2945*i*(x-L))*(2*q-p-w) by
    rw [show 2*q-p-w=(x-L)+(z-R) by omega];unfold Loc;rw [hu];grind)
    (by unfold Last;rw [show q-p=z-L by omega,hu];grind)
  rw [level (flat hr g c a s),show Debt i x L (p+q+w-27)=51000*(1000*(2945*i*(x-L)))*(27-p-q-w) by unfold Debt;grind]
  simpa only [Int.mul_zero,Int.zero_add] using Z
end E612.Cliff
