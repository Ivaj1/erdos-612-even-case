import HeadlandChoose
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

theorem fit (l : 0≤d) (v : 2*d≤17*r) (s : score r d h≤b) :
    Floor (675*r) b (675000*d) (675000*h) := by
  unfold score at s;unfold Floor;omega
theorem hit (s : b=score r d h) : Touch (675*r) b (675000*d) (675000*h) := by
  unfold score at s;unfold Touch;omega
theorem lane (g : 1≤i) (v : Below r i b x L) : Lane r b (675*i) x L := by
  obtain ⟨l,d⟩:=v.1
  have y:=Int.mul_le_mul_of_nonneg_left d (show 0≤2945*i by omega)
  have f:=Int.mul_nonneg (show 0≤2945*i by omega) (show 0≤x-L by omega)
  refine ⟨v.1,?_⟩
  unfold Zone;rw [coords,coordsD,coordsH]
  exact fit f (by grind) v.2

theorem liftEnd (θ : Int) (j : Finish r C D z R m i d h)
    (f : Floor (675*(2945*i*r)) b (675000*d) (675000*h)) :
    ∃ k, End θ r b (675*i) C D z R m (675000*d) (675000*h) k := by
  cases j with
  | stop v => rw [←coordsD,←coordsH];exact ⟨_,.stop v⟩
  | slice v =>
    rw [Int.mul_zero,←coordsZ]
    rw [Int.mul_zero,←coordsZ,←coords] at f
    exact ⟨_,.slice (i:=675) v (by decide) rfl f⟩

theorem oneRule (hr : 10000≤r) (g : openKey r A B K) (j : R≤z)
    (v : Window r D C y z R p q w) (g1 : 1≤u) (Q : Rule (2945*u*r) b θ)
    (l : Road r (Lane r b u) A B X Y s n) (a : Road r (Lane r b u) X Y C D t o)
    (e : End θ r b u C D z R (p+q+w-27) d h k)
    (hmax : Touch (2945*u*r) b (Loc u X Y) (Ht r u X Y) ∨ Touch (2945*u*r) b d h) :
    Sea.bill (C-D) (z-R) (p+q+w-27)≤((K+2*(s+t):Int):Rat) := by
  have v0:=(Bank.ends l).1
  have v1:=(Bank.ends l).2.1
  have v2:=(Bank.ends a).2.1
  obtain ⟨Z,h0,h1⟩:=finalStep hr g1 Q v2 j v e
  have G:=cat (follow hr g1 Q a) Z
  have F:=follow hr g1 Q l
  have J:=ticket g1 Q v0.2 g
  apply toBill (by have :=Q.rate;unfold Price at this;omega : 0<θ) g1 v2.1.1 j e
  have eq : Duty θ u (s+t)=Duty θ u s+Duty θ u t := by unfold Duty;grind
  rcases hmax with p0|p0
  · have :=collect Q h0 h1 v1.2.1 v1.2.2.1 p0 F G J;omega
  have :=collect Q h0 h1 h0 h1 p0 (cat F G) (by unfold Carry;omega : Carry Q d h d h 0) J
  omega
end E612.Headland
