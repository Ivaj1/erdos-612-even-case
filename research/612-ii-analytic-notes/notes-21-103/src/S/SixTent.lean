import SixRed
namespace E612.Six
set_option maxHeartbeats 4100000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def reserve (r A B : Int) := 208*(r-2)*max 0 (18*r-24-2*(A+B))
def shade (r A B : Int) := min (13*(curve r A-curve r B)) (max 0 (970*r-96*A-288*B))
def face (r A B : Int) := 1248*(A-B)+(3*r-1)*shade r A B
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem arms (hr : 64≤r) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(442*(3*r-1)+1248)*(A-B) ∧
      wedge r A B≤reserve r A B := by
  have := lips r B A;have := lips r A B
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤442*(A-B)-shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤208*(r-2) by omega) (show 0≤max 0 (18*r-24-2*(A+B)) by omega)
  unfold wedge face reserve;grind

theorem clear (hr : 64≤r) (hb : 1≤B) (ha : A≤7*r) (h : A+B≤8*r-16)
    (u : 5*A-12*B≤24*r) : wedge r A B=face r A B := by
  have d : shade r A B≤max 0 (970*r-96*A-288*B) := by unfold shade;omega
  have q : max 0 (18*r-24-2*(A+B))=18*r-24-2*(A+B) := by omega
  unfold wedge;apply Int.min_eq_left
  unfold face reserve;rw [q]
  have s := Int.mul_nonneg (show 0≤r by omega) (show 0≤r-64 by omega)
  by_cases k : 0≤970*r-96*A-288*B
  · have := Int.mul_nonneg (show 0≤3*r-1 by omega)
      (show 0≤970*r-96*A-288*B-shade r A B by omega)
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤24*r-5*A+12*B by omega)
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤B by omega)
    grind
  have := Int.mul_le_mul_of_nonneg_left (show 2*r+8≤18*r-24-2*(A+B) by omega)
      (show 0≤208*(r-2) by omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤-shade r A B by omega)
  grind

theorem active (hr : 64≤r) (h : B≤A) (l : 1≤B)
    (c : A≤4*r) (f : 5*(A+B)≤24*r) (g : 6*A-5*B≤20*r+5 ∨ 2*A-3*B≤6*r) :
    shade r A B=13*(curve r A-curve r B) := by
  have := slope hr h l c f g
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
    tent r x L=1248*(x-L)+(3*r-1)*(13*(curve r x-curve r L)) := by
  have a := plate s d;have b := plate (flip s) (by omega)
  have := basic s (by omega);have := basic (flip s) (by omega)
  have := s.left;have := s.right;have := s.hL;have := s.hx
  rw [loose s (by omega)]
  split
  · unfold face;rw [active s.hr (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold face
  rw [active s.hr (by omega) (by omega) (by omega) (by omega) (by omega)]
  grind

theorem symm (hr : 64≤r) (A B : Int) : tent r A B= -tent r B A := by
  have := arms hr (show A≤A by omega)
  unfold tent
  split <;> split
  · have : A=B := by omega
    subst B;omega
  all_goals omega

theorem red (s : Step r L x y z R p q w) (d : p+q+w<18) :
    tent r R z-tent r x L≤3744*cost r p q w := by
  have hr := s.hr
  have := Int.mul_le_mul_of_nonneg_left (paid s d) (show 0≤3*r-1 by omega)
  have := s.left;have := s.right
  rw [symm hr R z,first (flip s) (by omega),first s d]
  unfold cost;grind

theorem zero (s : Step r L x y z R p q w) (d : p+q+w=18) :
    tent r R z-tent r x L≤3744*cost r p q w := by
  have := basic s (by omega);have := basic (flip s) (by omega)
  have hr := s.hr;have u := s.left;have v := s.right
  have a : shade r R z≤shade r x L := by
    have := lips r R x;have := lips r L z; unfold shade;omega
  have b : shade r L x≤shade r z R := by
    have := lips r R x;have := lips r L z; unfold shade;omega
  have c (U V : Int) (t : V≤U) : 0≤shade r U V := by
    have := lips r V U;unfold shade;omega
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
end E612.Six
