import ShoreTrim
import ShoreFar
namespace E612.Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
theorem active (hr : 150≤r) (h : B≤A) (l : 1≤B)
    (c : 4*A≤21*r-35) (f : A+B≤6*r-10) (g : 7*A≤30*r+6*B+6 ∨ 5*A≤21*r+7*B) :
    shade r A B=1122*bend r A B := by
  have := slope hr h l c f g
  have := show fee r B A=0 by unfold fee;omega
  unfold shade bend;omega

theorem loose (s : Step r L x y z R p q w) (d : p+q+w≤21) :
    tent r x L=(if L≤x then face r x L else -face r L x) := by
  have := basic s d
  have := basic (flip s) (by omega)
  have := s.left;have := s.right;have hr := s.hr;have hx := s.hx;have hl := s.hL
  unfold tent
  split
  · exact clear hr hl (by omega) (by omega) (by omega)
  rw [clear hr hx (by omega) (by omega) (by omega)]

theorem first (s : Step r L x y z R p q w) (d : p+q+w<21) :
    tent r x L=157080000*(x-L)+(3*r-1)*(1122*bend r x L) := by
  have a := plate s d;have b := plate (flip s) (by omega)
  have := basic s (by omega);have := basic (flip s) (by omega)
  have := s.left;have := s.right;have := s.hL;have := s.hx
  rw [loose s (by omega)]
  split
  · unfold face;rw [active s.hr (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold face
  rw [active s.hr (by omega) (by omega) (by omega) (by omega) (by omega)]
  have := mirror r x L;grind

theorem symm (hr : 150≤r) (A B : Int) : tent r A B= -tent r B A := by
  have := arms hr (show A≤A by omega)
  unfold tent
  split <;> split
  · have : A=B := by omega
    subst B;omega
  all_goals omega

theorem red (s : Step r L x y z R p q w) (d : p+q+w<21) :
    tent r R z-tent r x L≤471240000*cost r p q w := by
  have hr := s.hr
  have := Int.mul_le_mul_of_nonneg_left (paid s d) (show 0≤3*r-1 by omega)
  have := s.left;have := s.right
  rw [symm hr R z,first (flip s) (by omega),first s d]
  unfold cost;grind

theorem advancing (s : Step r L x y z R p q w) (d : p+q+w=21) :
    shade r R z≤shade r x L := by
  have f := basic s (by omega)
  have := basic (flip s) (by omega)
  have := s.left;have := s.right
  have m : direction r x L≤direction r R z := by
    unfold direction;omega
  have n : roof r R z≤roof r x L := by unfold roof hood;omega
  have := fair s (by omega);unfold shade;omega

theorem zero (s : Step r L x y z R p q w) (d : p+q+w=21) :
    tent r R z-tent r x L≤471240000*cost r p q w := by
  have := basic s (by omega);have := basic (flip s) (by omega)
  have hr := s.hr;have u := s.left;have v := s.right
  have a := advancing s d
  have b := advancing (flip s) (by omega)
  have c (U V : Int) (t : V≤U) : 0≤shade r U V := by
    have := nonneg r U V;have := lips r V U;unfold shade;omega
  have g : p+q+w-21=0 := by omega
  rw [symm hr R z,loose (flip s) (by omega),loose s (by omega)]
  unfold cost face;rw [g,Int.mul_zero]
  split <;> split
  all_goals
    first | (have := Int.mul_le_mul_of_nonneg_left a (show 0≤3*r-1 by omega);omega)
          | (have := Int.mul_le_mul_of_nonneg_left b (show 0≤3*r-1 by omega);omega)
          | (have := Int.mul_nonneg (show 0≤3*r-1 by omega) (c x L (by omega))
             have := Int.mul_nonneg (show 0≤3*r-1 by omega) (c z R (by omega));omega)
          | omega
end E612.Shore
