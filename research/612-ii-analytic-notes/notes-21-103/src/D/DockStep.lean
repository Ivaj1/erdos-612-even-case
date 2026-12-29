import DockUp
namespace E612.Dock
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


theorem tiny (s : Step r L x y z R p q w) (hr : 6≤r) (b : 19≤p+q+w)
    (c : cost r p q w<0) :
    p+q+w=19 ∧ q=r+7 ∧ r≤8 ∧ L≤x+1 ∧ x+L≤25 := by
  have hp:=s.hp;have hw:=s.hw;have :=s.hL;have :=s.hR
  have :=s.left;have :=s.right;have :=s.first; have :=s.last;have :=s.triple
  have m := Int.mul_le_mul_of_nonneg_right hr (show 0≤p+q+w-18 by omega)
  unfold cost at c
  have d : p+q+w=19 := by omega
  rw [d] at c
  have j : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  have k : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 := by omega
  rcases (show q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 by omega)
    with rfl|rfl|rfl|rfl|rfl <;> grind (branches := 4000)

theorem tinyBound (hr : 6≤r) (f : r≤8) (o : B≤A+1) (s : A+B≤25) :
    612612000*(A-B)-(if B≤A then 0 else 1837836000*3)≤tent r A B := by
  unfold tent
  split
  · have j : 612612000*(A-B)≤room r A B := by
      unfold room capital base tilt
      rcases (show r=6 ∨ r=7 ∨ r=8 by omega) with rfl|rfl|rfl <;> grind
    have := lips r B A
    have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤shade r A B by unfold shade;omega)
    unfold wedge face reserve;grind
  have h : B-A=1 := by omega
  have v:= (arms (r:=r) (A:=B) (B:=A) (by omega) (by omega)).2.1
  rw [h] at v;omega

theorem mainStep (s : Step r L x y z R p q w) (hr : 6≤r) :
    tent r R z-tent r x L≤1837836000*cost r p q w := by
  by_cases c : p+q+w<18
  · exact red s c
  by_cases d : p+q+w=18
  · exact zero s d
  by_cases b : 0≤cost r p q w
  · exact up s (by omega) hr b
  obtain ⟨j,k,t,g,l⟩ := tiny s hr (by omega) (by omega)
  have c0 : cost r p q w= -1 := by unfold cost;rw [j];omega
  have b' : cost r w q p<0 := by rw [show cost r w q p=cost r p q w by unfold cost;grind];omega
  have v := tiny (flip s) hr (by omega) b'
  have := tinyBound hr t g l
  have := tinyBound (A:=z) (B:=R) hr t (by omega) (by omega)
  have := s.left;have :=s.right
  rw [symm s.hr R z];omega
end E612.Dock
