import NessLift
namespace E612.Ness
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Crag Hill Bank Spire
open Burr (Ht Loc Face Aux facesFit Last conic)
open Burr (Finish coords coordsD coordsH coordsZ relabel level)


theorem leftSum (s : Step r L x y z R p q w) (g : p+q+w≤26) :
    3*(x+L)≤25*r := by
  have a:=(Hill.lowTotal s (by omega)).1
  have e:=s.left;have i:=s.first;have l:=s.last;have f:=s.triple
  have :=s.hx;have :=s.hz;have :=s.hp;have :=s.hw;have hr:=s.hr
  have v : (2*q-27)*r+9-q≥0 := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤2*q-27 by omega) (show 0≤r by omega)
    grind
  have b : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have :=congrArg (fun n=>(p+w)*n) f;grind
  have k : (2*q-26)*(x+z)≤(26-q)*((2*q-27)*r+9-q) := by
    have :=Int.mul_nonneg (show 0≤26-p-q-w by omega) (show 0≤x+z+(2*q-27)*r+9-q by omega)
    grind
  have d : 0≤(q-16)*(6*q-91) := by
    by_cases h : q≤15
    · have :=Int.mul_nonneg (show 0≤16-q by omega) (show 0≤91-6*q by omega);grind
    exact Int.mul_nonneg (by omega) (by omega)
  have :=Int.mul_nonneg d (show 0≤r by omega)
  have :=Int.mul_nonneg (show 0≤26-q by omega) (show 0≤q-9 by omega)
  have t : 3*(x+z)≤25*r := by
    apply Int.le_of_mul_le_mul_left _ (show 0<2*q-26 by omega)
    grind
  omega

theorem frozen (hr : 2000≤r) (g : 1≤i) (t : a< -14*(675*(2945*i*r)))
    (d : Below r i a x L) (s : Window r L x y z R p q w) :
    27≤p+q+w := by
  by_cases v : p+q+w≤26
  · have :=leftSum s.toStep v
    have :=d.1.1
    have f : 63*r≤5*(x-L)+2*x+13*L := by
      have j:=d.2
      unfold mark score phi at j
      rw [(noBump s hr v).1] at j
      apply Classical.byContradiction;intro z
      have :=Int.mul_pos (show 0<i by omega)
        (show 0<63*r-(5*(x-L)+2*x+13*L) by omega)
      grind
    omega
  omega

theorem stable (hr : 2000≤r) (g : 1≤i) (t : a< -14*(675*(2945*i*r)))
    (d : Road r (Below r i a) A B C D M N) : 0≤M := by
  induction d with
  | stop => omega
  | move v s e ih =>
    have :=frozen hr g t v s;omega
end E612.Ness
