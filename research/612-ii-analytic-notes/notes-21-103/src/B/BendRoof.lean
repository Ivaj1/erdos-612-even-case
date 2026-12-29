import BendRed
namespace E612.Bend
set_option maxHeartbeats 24000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def direction (r A B : Int) :=
  min (max (20*A+100*B) (26*A+73*B-27*r)) (20*A+60*B+40*r)

def hood (r i : Int) := max 0
  (min (max (131947200*r-490875*i) (116688000*r-374000*i)) (134719200*r-462000*i)-2513280*r)
def roof (r A B : Int) := hood r (direction r A B)
def bank (r A B : Int) := max 0 (max (21420000*(21*r-32-2*(A+B)))
    (23562000*(21*r-32-2*(A+B))-3272500*r))
def reserve (r A B : Int) := (r-4)*bank r A B
def shade (r A B : Int) := min (1122*max 0 (lining r A B)) (roof r A B)
def face (r A B : Int) := 157080000*(A-B)+(3*r-1)*shade r A B
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem nonneg (r A B : Int) : 0≤roof r A B ∧ 0≤bank r A B := by
  unfold roof hood bank;omega

theorem cover (hr : 250≤r) (hb : 1≤B) (ha : A≤9*r) (h : A+B≤10*r)
    (u : 2*A≤9*(r+B) ∨ A≤6*r+2*B) :
    3*roof r A B≤bank r A B ∧
      750*roof r A B+157080000*(A-B)≤246*bank r A B := by
  unfold roof direction hood bank
  grind (branches := 2000)

theorem clear (hr : 250≤r) (hb : 1≤B) (ha : 0≤A ∧ A≤9*r) (h : A+B≤10*r)
    (u : 2*A≤9*(r+B) ∨ A≤6*r+2*B) : wedge r A B=face r A B := by
  have d : shade r A B≤roof r A B := by unfold shade;omega
  have := cover hr hb ha.2 h u
  unfold wedge;apply Int.min_eq_left
  have := Int.mul_nonneg (show 0≤r-250 by omega)
      (show 0≤bank r A B-3*roof r A B by omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤roof r A B-shade r A B by omega)
  have := (nonneg r A B).1
  unfold face reserve;grind

theorem arms (hr : 250≤r) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(62832000*(3*r-1)+157080000)*(A-B) ∧
      wedge r A B≤reserve r A B := by
  have := lips r B A;have := lips r A B
  have := nonneg r A B
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤shade r A B by unfold shade lining fee;omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤62832000*(A-B)-shade r A B by unfold shade lining fee;omega)
  have := Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤bank r A B by omega)
  unfold wedge face reserve;grind

theorem slope (hr : 250≤r) (h : B≤A) (l : 1≤B)
    (c : 4*A≤21*r) (f : A+B≤6*r) (g : 7*A≤30*r+6*B+6 ∨ 5*A≤21*r+7*B) :
    1122*lining r A B≤roof r A B ∧ 0≤lining r A B := by
  unfold lining fee curve roof hood direction
  omega

end E612.Bend
