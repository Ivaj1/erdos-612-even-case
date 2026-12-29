import HexTent
import HexSlope
namespace E612.Hex
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem active (hr : 16≤r) (h : B≤A) (l : 1≤B)
    (k : B≤2*r-4 ∨ 5*B≤12*r-55) (m : 20≤r ∨ A≤4*r-6)
    (c : 4*A≤16*r-20) (f : 5*(A+B)≤24*r-60)
    (v : B≤2*r-8 ∨ 5*(A+B)≤24*r-70)
    (g : 6*A-5*B≤20*r+5 ∨ 2*A-3*B≤6*r) :
    shade r A B=(curve r A-curve r B) := by
  have := slope hr h l k m c f v g
  unfold shade;omega

theorem loose (s : Step r L x y z R p q w) (d : p+q+w≤18) :
    tent r x L=(if L≤x then face r x L else -face r L x) := by
  have := basic s d
  have := basic (flip s) (by omega)
  have := s.left;have := s.right;have hr := s.hr;have hx := s.hx;have hl := s.hL
  unfold tent
  split
  · exact clear hr hl (by omega) (by omega) (by omega)
  rw [clear hr hx (by omega) (by omega) (by omega)]

theorem first (s : Step r L x y z R p q w) (d : p+q+w<18) :
    tent r x L=612612000*(x-L)+(3*r-1)*((curve r x-curve r L)) := by
  have a := plate s d;have b := plate (flip s) (by omega)
  have := basic s (by omega);have := basic (flip s) (by omega)
  have := s.left;have := s.right;have := s.hL;have := s.hx
  rw [loose s (by omega)]
  split
  · unfold face;rw [active s.hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold face
  rw [active s.hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  grind

theorem symm (hr : 16≤r) (A B : Int) : tent r A B= -tent r B A := by
  have := arms hr (show A≤A by omega)
  unfold tent
  split <;> split
  · have : A=B := by omega
    subst B;omega
  all_goals omega

theorem zero (s : Step r L x y z R p q w) (d : p+q+w=18) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  have := basic s (by omega);have := basic (flip s) (by omega)
  have hr := s.hr;have u := s.left;have v := s.right
  have a : shade r R z≤shade r x L := by
    have := lips r R x;have := lips r L z; unfold shade plane;split <;> omega
  have b : shade r L x≤shade r z R := by
    have := lips r R x;have := lips r L z; unfold shade plane;split <;> omega
  have c (U V : Int) (t : V≤U) : 0≤shade r U V := by
    have := lips r V U;unfold shade plane;split <;> omega
  have g : p+q+w-18=0 := by omega
  rw [symm hr R z,loose (flip s) (by omega),loose s (by omega)]
  unfold cost face;rw [g,Int.mul_zero]
  split <;> split
  all_goals
    first | (have := Int.mul_le_mul_of_nonneg_left a (show 0≤3*r-1 by omega);omega)
          | (have := Int.mul_le_mul_of_nonneg_left b (show 0≤3*r-1 by omega);omega)
          | (have := Int.mul_nonneg (show 0≤3*r-1 by omega) (c x L (by omega))
             have := Int.mul_nonneg (show 0≤3*r-1 by omega) (c z R (by omega));omega)
          | omega
end E612.Hex
