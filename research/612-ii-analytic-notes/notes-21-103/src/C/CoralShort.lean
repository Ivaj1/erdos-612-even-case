import CoralDebit
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem lowSide (s : Step r L x y z R p q w) (a : p+q+w≤26)
    (hi : L≤x) (u : 13*(q-p)-2*(q-w)<25*(27-p-q-w)) :
    8*(2*x+13*z)≤141*r := by
  have :=s.hp;have :=s.hw;have :=s.hr;have h:=lowTotal s (by omega)
  by_cases v : q=15 ∧ p=2 ∧ w=4
  · rcases v with ⟨rfl,rfl,rfl⟩
    have :=s.first;have :=s.last;have :=s.triple;have :=s.hR
    have :=s.right;have :=s.left;omega
  have f : 8*(2*p+13*w)*(2*q-27)≤141*(q-p-w) := by
    rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 by omega) with rfl|rfl|rfl|rfl <;> grind -ring
  have d : q*(x+z)≤(p+w)*(x+z+(2*q-27)*r) := by
    have :=congrArg (fun u=>(p+w)*u) s.triple
    have :=s.first;have :=s.last
    have :=Int.mul_nonneg (show 0≤p+w by omega) (show 0≤q-9 by omega)
    grind
  have b : q*(2*x+13*z)≤(2*p+13*w)*(x+z+(2*q-27)*r) := by
    have :=congrArg (fun u=>(2*p+13*w)*u) s.triple
    have :=s.first;have :=s.last
    have :=Int.mul_nonneg (show 0≤2*p+13*w by omega) (show 0≤q-9 by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_left d (show 0≤2*p+13*w by omega)
  have :=Int.mul_le_mul_of_nonneg_left b (show 0≤q-p-w by omega)
  have g : (q-p-w)*(2*x+13*z)≤(2*p+13*w)*(2*q-27)*r := by
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega);grind
  have :=Int.mul_le_mul_of_nonneg_right f (show 0≤r by omega)
  apply Int.le_of_mul_le_mul_left _ (show 0<q-p-w by omega);grind

theorem plain2 (a : X≤b) (d : X≤c) : two b c X=625*X := by unfold two one;omega

theorem plain3 (hr : 16≤r) (g : 4*X≤423*r) :
    three (f3 r) (f2 r) (f1 r) X=625*min (25*X) (19*X+6*f3 r) := by
  have y:=plain2 (X:=min (25*X) (19*X+6*f3 r)) (b:=25*f2 r) (c:=25*f1 r)
    (by unfold f2 f3;omega) (by unfold f1 f3;omega)
  unfold three
  rw [y]
  unfold one;omega

theorem climbFull (s : Step r L x y z R p q w) (a : p+q+w≤26) (hi : L≤x) :
    778050*(27-p-q-w)≤V3 r R z-V3 r x L := by
  have :=lowTotal s (by omega);have :=s.hw;have :=s.hL
  have :=s.left;have :=s.right
  have d : 78*(27-p-q-w)≤X3 R z-X3 x L := by unfold X3;omega
  by_cases u : 13*(q-p)-2*(q-w)<25*(27-p-q-w)
  · have :=lowSide s a hi u
    have f : 4*X3 R z≤423*r := by unfold X3;omega
    unfold V3
    rw [plain3 s.hr f,plain3 s.hr (X:=X3 x L) (by omega)]
    omega
  have e : 150*(27-p-q-w)≤X3 R z-X3 x L := by unfold X3;omega
  have :=climb3 (f3 r) (f2 r) (f1 r) (X:=X3 x L) (Y:=X3 R z) (by omega)
  unfold V3;omega
end E612.Coral
