import OakExplicit
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem sqr (a : Int) : 0≤a*a := by
  rcases Int.le_total 0 a with e|e
  · exact Int.mul_nonneg e e
  exact Int.mul_nonneg_of_nonpos_of_nonpos e e

def phi (a h : Int) := max (a-h) 0 * max (a-h) 0 - a*a

theorem nonpos (ha : 0≤a) (hh : 0≤h) : phi a h ≤ 0 := by
  have e : 0≤max (a-h) 0 := by omega
  have l : max (a-h) 0 ≤ a := by omega
  have :=Int.mul_le_mul_of_nonneg_left l e
  have :=Int.mul_le_mul_of_nonneg_right l ha
  unfold phi;omega

theorem full (e : h≤a) : phi a h = h*h-2*a*h := by
  unfold phi
  rw [Int.max_eq_left (show 0≤a-h by omega)]
  grind

theorem cap : phi a h ≤ h*h-2*a*h := by
  by_cases e : h≤a
  · exact Int.le_of_eq (full e)
  unfold phi
  rw [Int.max_eq_right (show a-h≤0 by omega)]
  have :=sqr (a-h)
  grind

theorem floorPhi (ha : 0≤a) (hh : 0≤h) : -2*a*h ≤ phi a h := by
  by_cases e : h≤a
  · rw [full e];have :=sqr h;grind
  unfold phi
  have :=Int.mul_le_mul_of_nonneg_left (show a≤h by omega) ha
  have :=sqr a
  have :=sqr (max (a-h) 0)
  grind

theorem antiH (le : h≤g) : phi a g ≤ phi a h := by
  have u : max (a-g) 0≤max (a-h) 0 := by omega
  have :=Int.mul_le_mul_of_nonneg_right u (show 0≤max (a-h) 0 by omega)
  have :=Int.mul_le_mul_of_nonneg_left u (show 0≤max (a-g) 0 by omega)
  unfold phi;omega

theorem antiA (hh : 0≤h) (ha : 0≤a) (e : a≤b) :
    phi b h ≤ phi a h := by
  by_cases w : h≤a
  · rw [full w,full (show h≤b by omega)]
    have :=Int.mul_le_mul_of_nonneg_right e hh
    grind
  by_cases w' : h≤b
  · have :=Int.mul_le_mul_of_nonneg_left (show a≤h by omega) ha
    have :=Int.mul_le_mul_of_nonneg_right (show a≤h by omega) hh
    have :=Int.mul_le_mul_of_nonneg_left w' hh
    rw [full w']
    unfold phi
    have :=sqr (max (a-h) 0)
    grind
  unfold phi
  rw [Int.max_eq_right (show b-h≤0 by omega),Int.max_eq_right (show a-h≤0 by omega)]
  have :=Int.mul_le_mul_of_nonneg_right e ha
  have :=Int.mul_le_mul_of_nonneg_left e (show 0≤b by omega)
  grind
end E612.Ivy
