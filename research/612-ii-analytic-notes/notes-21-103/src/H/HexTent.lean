import HexCurve
namespace E612.Hex
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

def reserve (r A B : Int) := 204204000*(r-2)*max 0 (9*r-10-A-B)
def shade (r A B : Int) := min (curve r A-curve r B) (max 0 (plane r A B))
def face (r A B : Int) := 612612000*(A-B)+(3*r-1)*shade r A B
def wedge (r A B : Int) := min (face r A B) (reserve r A B)
def tent (r A B : Int) := if B≤A then wedge r A B else -wedge r B A

theorem arms (hr : 16≤r) (b : B≤A) :
    0≤wedge r A B ∧ wedge r A B≤(232792560*(3*r-1)+612612000)*(A-B) ∧
      wedge r A B≤reserve r A B := by
  have := lips r B A;have := lips r A B
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega)
    (show 0≤232792560*(A-B)-shade r A B by unfold shade;omega)
  have := Int.mul_nonneg (show 0≤204204000*(r-2) by omega) (show 0≤max 0 (9*r-10-A-B) by omega)
  unfold wedge face reserve;grind

theorem coverPlane (hr : 16≤r) (hb : 1≤B)
    (u : 5*A-6*B≤24*r ∨ 3*A-7*B≤14*r-7) :
    612612000*(A-B)+(3*r-1)*plane r A B≤204204000*(r-2)*(9*r-10-A-B) := by
  unfold plane
  split
  · have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r-16 by omega)
    have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤B-1 by omega)
    rcases u with a|a
    · have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤24*r-5*A+6*B by omega)
      grind
    have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤14*r-7-3*A+7*B by omega)
    grind
  have := Int.mul_nonneg (show 0≤r-21 by omega) (show 0≤r-21 by omega)
  have := Int.mul_nonneg (show 0≤r-21 by omega) (show 0≤B-1 by omega)
  rcases u with a|a
  · have := Int.mul_nonneg (show 0≤r-21 by omega) (show 0≤24*r-5*A+6*B by omega)
    grind
  have := Int.mul_nonneg (show 0≤r-21 by omega) (show 0≤14*r-7-3*A+7*B by omega)
  grind

theorem clear (hr : 16≤r) (hb : 1≤B) (ha : A≤7*r) (h : A+B≤8*r-19)
    (u : 5*A-6*B≤24*r ∨ 3*A-7*B≤14*r-7) : wedge r A B=face r A B := by
  have d : shade r A B≤max 0 (plane r A B) := by unfold shade;omega
  have q : max 0 (9*r-10-A-B)=9*r-10-A-B := by omega
  unfold wedge;apply Int.min_eq_left
  unfold face reserve;rw [q]
  have s := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r-16 by omega)
  by_cases k : 0≤plane r A B
  · have := Int.mul_nonneg (show 0≤3*r-1 by omega)
      (show 0≤plane r A B-shade r A B by omega)
    have := coverPlane hr hb u
    grind
  have := Int.mul_le_mul_of_nonneg_left (show r+9≤9*r-10-A-B by omega)
      (show 0≤204204000*(r-2) by omega)
  have := Int.mul_nonneg (show 0≤3*r-1 by omega) (show 0≤-shade r A B by omega)
  grind

end E612.Hex
