import BurrPairs
namespace E612.Burr
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
open Crag Hill Bank Spire
theorem conic (f : Face r x L p q w ∧ Aux r x L p q w)
    (g : Face u d z p q w ∧ Aux u d z p q w) :
    Face (r+u) (x+d) (L+z) p q w ∧ Aux (r+u) (x+d) (L+z) p q w := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩:=f
  obtain ⟨⟨a',b'⟩,⟨c',e'⟩⟩:=g
  unfold Face Aux
  exact ⟨⟨by grind,fun h => by have :=b h;have :=b' h;grind⟩,⟨by grind,fun h=>by
    have :=e h;have :=e' h;grind⟩⟩

def Last (i x L z R : Int) := 1000*(2945*i*(z-R))*L+1000*(2945*i*(x-L))*z
theorem level (s : adjust r x L=0) :
    Ht r u x L=2*Loc u x L+15*(1000*(2945*u)*L) := by
  unfold Ht Loc phi;rw [s];grind

theorem relabel {P Q : Region} (u : Road r P A B C D M N) (j : ∀ x y, P x y → Q x y) :
    Road r Q A B C D M N := by
  induction u with
  | stop v => exact .stop (j _ _ v)
  | move v w _ ih => exact .move (j _ _ v) w ih

inductive Finish (r C D z R m : Int) : Int → Int → Int → Prop where
| stop (h : 0≤m) : Finish r C D z R m 1 (2945*1*(C-D)) (1*phi r C D)
| slice (h : m<0) : Finish r C D z R m ((C-D)+(z-R)) 0
    (15*(2945*(z-R)*D+2945*(C-D)*z))

theorem finalChoice (i0 : Crag.band r C D) (j : R≤z)
    (v : Window r D C y z R p q w) :
    ∃ i d h, 1≤i ∧ Finish r C D z R (p+q+w-27) i d h ∧ 0≤d ∧ 2*d≤17*(2945*i*r) := by
  by_cases a : 0≤p+q+w-27
  · exact ⟨1,_,_,by decide,.stop a,by unfold Crag.band at i0;omega⟩
  have e:=Crag.short v.toStep (by omega)
  have :=v.left;have :=v.right
  unfold Crag.suit at e
  have h : 0<(C-D)+(z-R) :=by omega
  have :=Int.mul_nonneg (show 0≤2945*((C-D)+(z-R)) by omega) (show 0≤r by have :=v.hr;omega)
  exact ⟨(C-D)+(z-R),_,_,by omega,.slice (by omega),by omega⟩
theorem coords : 2945*(675*i)*r=675*(2945*i*r) := by grind
theorem coordsD : Loc (675*i) x L=675000*(2945*i*(x-L)) := by unfold Loc;grind
theorem coordsH : Ht r (675*i) x L=675000*(i*phi r x L) := by unfold Ht;grind
theorem coordsZ : 15*Burr.Last 675 C D z R=675000*(15*(2945*(z-R)*D+2945*(C-D)*z)) := by
  unfold Burr.Last;grind

end E612.Burr
