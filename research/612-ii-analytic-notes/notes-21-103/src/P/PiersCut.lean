import DockBounds
import HalfCore
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


def edgeLine (r A B : Int) :=
  if r=3 then 88*(21-A-3*B) else if r=4 then 88*(34-A-4*B) else 22*(142-3*A-12*B)
def reserve (r A B : Int) := max 0 (edgeLine r A B)
def face (r A B : Int) :=
  if r=3 then min (44*(A-B)) 396 else if r=4 then min (176*(A-B)) 528
  else min (165*(A-B)) (88*(A-B)+112*max 0 (22-A-3*B))
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem arms (r : Int) (h : B≤A) : 0≤wedge r A B ∧ wedge r A B≤reserve r A B := by
  unfold wedge face reserve
  split <;> try split
  all_goals omega

theorem symm (r A B : Int) : tent r A B= -tent r B A := by
  unfold tent
  by_cases k : A=B
  · subst B
    have h : wedge r A A=0 := by
      unfold wedge face reserve
      split <;> try split
      all_goals omega
    rw [h];omega
  split <;> split <;> omega

def fits (r x y p q : Int) : Prop :=
  r=4 → ∃ k : Int, x≤k*p ∧ x+y≤k*p+(2*r-k)*q

theorem shrink (s : Step r L x y z R p q w) (d : cost r p q w<0) (h : r≤5) :
    10≤q ∧ q≤20 ∧ 2≤p+w ∧ p+w<q ∧ p+w≤9 ∧
    (q-p-w)*x≤p*((2*q-18)*r+6-q) ∧
    (q-p-w)*z≤w*((2*q-18)*r+6-q) := by
  have hp := s.hp;have hw := s.hw;have hr := s.hr
  have u := low s
  have v : 10≤q ∧ q≤20 ∧ 2≤p+w ∧ p+w<q ∧ p+w≤9 := by
    unfold cost at d
    rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl <;> omega
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,?_⟩
  have t := s.triple;have a := s.first;have b := s.last
  have e := Int.mul_le_mul_of_nonneg_left b (show 0≤p by omega)
  have f := Int.mul_le_mul_of_nonneg_left a (show 0≤w by omega)
  have := Int.mul_le_mul_of_nonneg_left a (show 0≤q-w by omega)
  have := Int.mul_le_mul_of_nonneg_left b (show 0≤q-p by omega)
  have := congrArg (fun n => q*p*n) t
  have := congrArg (fun n => q*w*n) t
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
    grind
  apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
  grind

end E612.Piers
