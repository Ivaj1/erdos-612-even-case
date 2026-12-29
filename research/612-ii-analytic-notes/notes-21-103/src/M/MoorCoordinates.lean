import MoorChoose
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Duty Face Aux facesFit)

theorem coords : 2945*(675*i)*r=675*(2945*i*r) := by grind
theorem coordsD : Loc (675*i) x L=675000*(2945*i*(x-L)) := by unfold Loc;grind
theorem coordsH : Ht r (675*i) x L=675000*(i*phi r x L) := by unfold Ht;grind
theorem coordsZ : 15*Cliff.Last 675 C D z R=675000*(15*(2945*(z-R)*D+2945*(C-D)*z)) := by
  unfold Cliff.Last;grind

theorem centralFit (l : 0≤d) (v : 2*d≤17*r) (s : score r d h≤a) (k : b≥(a+1350*r)) :
    Cliff.Floor (675*r) b (675000*d) (675000*h) := by
  unfold score at s;unfold Cliff.Floor;omega

theorem centralHit (s : a=score r d h) (k : b=(a+1350*r)) :
    Cliff.Touch (675*r) b (675000*d) (675000*h) := by
  unfold score at s;unfold Cliff.Touch;omega

theorem centralLane (g : 1≤i) (k : b≥(a+1350*(2945*i*r))) 
    (v : Below r i a x L) : Cliff.Lane r b (675*i) x L := by
  obtain ⟨l,d⟩:=v.1
  have y:=Int.mul_le_mul_of_nonneg_left d (show 0≤2945*i by omega)
  have f:=Int.mul_nonneg (show 0≤2945*i by omega) (show 0≤x-L by omega)
  refine ⟨v.1,?_⟩
  unfold Cliff.Zone
  rw [coords]
  rw [coordsD,coordsH]
  exact centralFit f (by grind) v.2 k

theorem centralEnd (j : Finish r C D z R m i d h)
    (f : Cliff.Floor (675*(2945*i*r)) b (675000*d) (675000*h)) :
    ∃ k, Cliff.End r b (675*i) C D z R m (675000*d) (675000*h) k := by
  cases j with
  | stop v => rw [←coordsD,←coordsH];exact ⟨_,.stop v⟩
  | slice v =>
    rw [Int.mul_zero,←coordsZ]
    rw [Int.mul_zero,←coordsZ,←coords] at f
    exact ⟨_,.slice (i:=675) v (by decide) rfl f⟩

theorem lowerFit (l : 0≤d) (v : 2*d≤17*r) (s : score r d h≤a) (k : b≤(-2700*r-a)) :
    Floor (675*r) b (675000*d) (675000*h) := by
  unfold score at s;unfold Floor;omega

theorem lowerHit (s : a=score r d h) (k : b=(-2700*r-a)) :
    Touch (675*r) b (675000*d) (675000*h) := by
  unfold score at s;unfold Touch;omega

theorem lowerLane (g : 1≤i) (k : b≤(-2700*(2945*i*r)-a)) 
    (v : Below r i a x L) : Lane r b (675*i) x L := by
  obtain ⟨l,d⟩:=v.1
  have y:=Int.mul_le_mul_of_nonneg_left d (show 0≤2945*i by omega)
  have f:=Int.mul_nonneg (show 0≤2945*i by omega) (show 0≤x-L by omega)
  refine ⟨v.1,?_⟩
  unfold Zone
  rw [coords]
  rw [coordsD,coordsH]
  exact lowerFit f (by grind) v.2 k

theorem lowerEnd (j : Finish r C D z R m i d h)
    (f : Floor (675*(2945*i*r)) b (675000*d) (675000*h)) :
    ∃ k, End r b (675*i) C D z R m (675000*d) (675000*h) k := by
  cases j with
  | stop v => rw [←coordsD,←coordsH];exact ⟨_,.stop v⟩
  | slice v =>
    rw [Int.mul_zero,←coordsZ]
    rw [Int.mul_zero,←coordsZ,←coords] at f
    exact ⟨_,.slice (i:=675) v (by decide) rfl f⟩

end E612.Moor
