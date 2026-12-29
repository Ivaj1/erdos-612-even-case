import PentaBox
namespace E612.Penta
set_option maxHeartbeats 4600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def reserve (r A B : Int) := 6*(r-1)*max 0 (15*r-17-2*(A+B))
def shade (r A B : Int) := min (curve r A-curve r B) (max 0 (roof r-8*A-32*B))
def face (r A B : Int) := 32*(A-B)+r*shade r A B
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem lips (r A B : Int) : curve r A-curve r B≤36*max 0 (A-B) := by
  unfold curve;omega

theorem arms (hr : 9≤r) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(36*r+32)*(A-B) ∧ wedge r A B≤reserve r A B := by
  have := lips r B A;have := lips r A B
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤36*(A-B)-shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤6*(r-1) by omega) (show 0≤max 0 (15*r-17-2*(A+B)) by omega)
  unfold wedge face reserve;grind

theorem clear (hr : 9≤r) (hb : 1≤B) (ha : A≤6*r-12) (h : A+B≤7*r-19)
    (u : 4*A-12*B≤15*r-7) : wedge r A B=face r A B := by
  have d : shade r A B≤max 0 (roof r-8*A-32*B) := by unfold shade;omega
  have q : max 0 (15*r-17-2*(A+B))=15*r-17-2*(A+B) := by omega
  unfold wedge
  apply Int.min_eq_left
  unfold face reserve;rw [q]
  by_cases k : 0≤roof r-8*A-32*B
  · have f : shade r A B ≤ roof r-8*A-32*B := by omega
    by_cases t : r≤11
    · rcases (show r=9 ∨ r=10 ∨ r=11 by omega) with rfl|rfl|rfl <;> unfold roof at f <;> omega
    have v : roof r=75*r-254 := by unfold roof;split <;> omega
    have := Int.mul_nonneg (show 0≤r by omega)
      (show 0≤90*r-261-8*B-12*(A+B)-shade r A B by omega)
    have := Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤B-1 by omega)
    grind
  have := Int.mul_le_mul_of_nonneg_left (show r+21≤15*r-17-2*(A+B) by omega)
      (show 0≤6*(r-1) by omega)
  have := Int.mul_nonneg (show 0≤r by omega) (show 0≤-shade r A B by omega)
  have := Int.mul_nonneg (show 0≤r-6 by omega) (show 0≤r-6 by omega)
  grind

theorem loose (s : Step r L x y z R p q w) (d : p+q+w≤15) :
    tent r x L=(if L≤x then face r x L else -face r L x) := by
  have := basic s d
  have := basic (flip s) (by omega)
  have := s.left;have := s.right;have hr := s.hr;have hx := s.hx;have hl := s.hL
  unfold tent
  split
  · exact clear hr hl (by omega) (by omega) (by omega)
  rw [clear hr hx (by omega) (by omega) (by omega)]

def wing (r A B : Int) := if B≤A then shade r A B else -shade r B A

theorem first (s : Step r L x y z R p q w) (d : p+q+w<15) :
    tent r x L=32*(x-L)+r*wing r x L := by
  rw [loose s (by omega)]
  unfold face wing
  split <;> grind

theorem choice (s : Step r L x y z R p q w) (d : p+q+w<15) :
    curve r x-curve r L≤wing r x L ∨
    96*(15-p-q-w)≤wing r x L+wing r z R := by
  by_cases c : L<x
  · rcases room s d c with u|⟨u,v⟩
    · left;unfold wing shade;split <;> omega
    have a := s.left;have b := s.right
    have h : wing r z R≥ -max 0 (roof r-8*R-32*z) := by
      have := lips r R z
      unfold wing shade;split <;> omega
    rw [show wing r x L=shade r x L by unfold wing;split <;> omega]
    unfold shade;omega
  have := lips r x L
  left;unfold wing shade;split <;> omega

theorem sumWing (s : Step r L x y z R p q w) (d : p+q+w<15) :
    96*(15-p-q-w)≤wing r x L+wing r z R := by
  have := paid s d
  have := choice s d
  have := choice (flip s) (by omega)
  omega

theorem symm (hr : 9≤r) (A B : Int) : tent r A B= -tent r B A := by
  have := arms hr (show A≤A by omega)
  unfold tent
  split <;> split
  · have : A=B := by omega
    subst B;omega
  all_goals omega

theorem red (s : Step r L x y z R p q w) (d : p+q+w<15) :
    tent r R z-tent r x L≤96*cost r p q w := by
  have hr := s.hr
  have := Int.mul_le_mul_of_nonneg_left (sumWing s d) (show 0≤r by omega)
  have := s.left;have := s.right
  rw [symm hr R z,first (flip s) (by omega),first s d]
  unfold cost;grind

theorem zero (s : Step r L x y z R p q w) (d : p+q+w=15) :
    tent r R z-tent r x L≤96*cost r p q w := by
  have := basic s (by omega);have := basic (flip s) (by omega)
  have hr := s.hr;have u := s.left;have v := s.right
  have a : shade r R z≤shade r x L := by
    have := lips r R x;have := lips r L z; unfold shade;omega
  have b : shade r L x≤shade r z R := by
    have := lips r R x;have := lips r L z; unfold shade;omega
  have c (U V : Int) (t : V≤U) : 0≤shade r U V := by
    have := lips r V U;unfold shade;omega
  have g : p+q+w-15=0 := by omega
  rw [symm hr R z,loose (flip s) (by omega),loose s (by omega)]
  unfold cost face;rw [g,Int.mul_zero]
  split <;> split
  all_goals
    first | (have := Int.mul_le_mul_of_nonneg_left a (show 0≤r by omega);omega)
          | (have := Int.mul_le_mul_of_nonneg_left b (show 0≤r by omega);omega)
          | (have := Int.mul_nonneg (show 0≤r by omega) (c x L (by omega))
             have := Int.mul_nonneg (show 0≤r by omega) (c z R (by omega));omega)
          | omega
end E612.Penta
