import HeadlandBounds
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

theorem move (hr : 10000≤r) (g : 1≤u) (Q : Rule (2945*u*r) b θ)
    (i : Flint.band r x L) (j : Flint.band r R z) (v : Window r L x y z R p q w)
    (a : Zone r b u x L) (e : Zone r b u R z) :
    Carry Q (Loc u x L) (Ht r u x L) (Loc u R z) (Ht r u R z)
      (Duty θ u (p+q+w-27)) := by
  have t:=congrArg (fun z=>u*z) v.left
  have w0:=congrArg (fun z=>u*z) v.right
  by_cases l : 2*q≤p+w
  · obtain ⟨l1,l2⟩:=backwards v.toStep i l
    have :=Int.mul_le_mul_of_nonneg_left l1 (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left l2 (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left l (show 0≤u by omega)
    have z0 : Loc u x L≤Loc u R z := by unfold Loc;grind
    have bounds:=limits Q a.1 e.2.1 z0
    have :=more g Q (show 0≤p+q+w-27 by omega)
    unfold Carry Ht
    unfold Loc at *
    grind
  have :=Int.mul_le_mul_of_nonneg_left (show p+w≤2*q by omega) (show 0≤u by omega)
  have z0 : Loc u R z≤Loc u x L := by unfold Loc;grind
  have bounds:=limits Q e.1 a.2.1 z0
  rcases fronts v hr i j (by omega) with ⟨pay,large⟩|⟨m,small⟩
  · have :=Int.mul_le_mul_of_nonneg_left large (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left pay (show 0≤u by omega)
    have :=more g Q (show 0≤p+q+w-27 by omega)
    unfold Carry Ht
    unfold Loc at *
    grind
  rcases small with ⟨e0,e1⟩|⟨sg,sl,h⟩
  · obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩⟩:=facets hr v.toStep
    have T:=valid hr g Q.shift e0 a i m a1 b1 v.hL
    have U:=valid hr g Q.shift e1 e j m a2 b2 v.hz
    rw [level e0,level e1]
    have y0:=transit Q T U z0 (show Loc u x L-Loc u R z=1000*2945*u*(2*q-p-w) by
      unfold Loc;grind) (by grind)
    rwa [show Duty θ u (p+q+w-27)=1000*θ*(1000*2945*u)*(27-p-q-w) by unfold Duty;grind]
  have wid : 50*(Loc u x L-Loc u R z)≤270*(2945*u*r) := by
    have :=Int.mul_le_mul_of_nonneg_left (show 50000*(2*q-p-w)≤270*r by unfold suit at m;omega)
      (show 0≤u by omega)
    unfold Loc;grind
  have f:=bendFee Q a e z0 wid (by
    rcases h with t|t
    all_goals
      have :=Int.mul_le_mul_of_nonneg_left t (show 0≤u by omega)
      unfold Loc Ht;grind)
  have :=Int.mul_le_mul_of_nonneg_left sl (show 0≤u by omega)
  have :=Int.mul_le_mul_of_nonneg_left sg (show 0≤u by omega)
  have :=more g Q (show 0≤p+q+w-27 by omega)
  unfold Carry Ht;grind
end E612.Headland
