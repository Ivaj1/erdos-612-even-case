import TideBounds
import TideDrop
import TidePlate
import TideWhite
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

theorem arms (hr : 16≤r) (h : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤reserve r A B ∧
    wedge r A B≤(2544*(3*r-1)+6000)*(A-B) := by
  have := gains hr h
  have l := lips r A B
  have v : 0≤shade r A B ∧ shade r A B≤2544*(A-B) := by unfold shade;omega
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) v.1
  have := Int.mul_nonneg (show 0≤450*(r-1) by omega) (show 0≤max 0 (H r A B) by omega)
  have := Int.mul_le_mul_of_nonneg_left v.2 (show 0≤3*r-1 by omega)
  unfold wedge face reserve;grind

theorem actual (s : Step r L x y z R p q w) (d : p+q+w≤27) (h : L≤x) :
    tent r x L=face r x L := by
  rw [tent, ite_eq_left h,inactive s.hr s.hL (sides s d)]

theorem trough (s : Step r L x y z R p q w) (d : p+q+w<27) :
    6000*(x-L)+(3*r-1)*(curve r x-curve r L) ≤ tent r x L := by
  have hr:=s.hr
  by_cases k : L≤x
  · have := tile hr s.hL k (redArea s d k)
    have v : shade r x L=curve r x-curve r L := by unfold shade;omega
    rw [actual s (by omega) k,face,v];omega
  have := Int.mul_le_mul_of_nonneg_left
    (show shade r L x≤curve r L-curve r x by unfold shade;omega) (show 0≤3*r-1 by omega)
  rw [tent,ite_eq_right k];unfold wedge face;grind

theorem red (s : Step r L x y z R p q w) (d : p+q+w<27) :
    tent r R z-tent r x L≤18000*cost r p q w := by
  have hr := s.hr
  have := Int.mul_le_mul_of_nonneg_left (drop s d) (show 0≤3*r-1 by omega)
  have := s.left;have := s.right
  have := trough s d;have := trough (flip s) (by omega)
  rw [mirror hr R z]
  unfold cost;grind

theorem fall (s : Step r L x y z R p q w) (d : p+q+w=27) (h : L≤x) :
    tent r R z-tent r x L≤18000*cost r p q w := by
  have hr:=s.hr;have l:=s.left;have a:=s.right
  have k := lowTotal s (by omega)
  have := gains hr (show R≤x by omega)
  have := gains hr (show L≤z by omega)
  have := axis s d
  have u : shade r R z≤shade r x L := by unfold shade;omega
  have v := Int.mul_le_mul_of_nonneg_left u (show 0≤3*r-1 by omega)
  rw [actual s (by omega) h]
  by_cases j : z≤R
  · rw [tent,ite_eq_left j]
    unfold cost wedge face
    rw [show p+q+w-27=0 by omega,Int.mul_zero];omega
  rw [mirror hr R z,actual (flip s) (by omega) (by omega)]
  have zero (A B : Int) (g : B≤A) : 0≤(3*r-1)*shade r A B := by
    have := gains hr g
    apply Int.mul_nonneg (by omega)
    unfold shade;omega
  have := zero x L h;have := zero z R (by omega)
  unfold cost face
  rw [show p+q+w-27=0 by omega,Int.mul_zero];omega

theorem white (s : Step r L x y z R p q w) (d : p+q+w=27) :
    tent r R z-tent r x L≤18000*cost r p q w := by
  by_cases h : L≤x
  · exact fall s d h
  have := lowTotal s (by omega);have := s.left;have :=s.right
  have := fall (flip s) (by omega) (by omega)
  rw [mirror s.hr R z,mirror s.hr x L];unfold cost at this ⊢;grind
end E612.Tide
