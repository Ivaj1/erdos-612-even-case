import IvyFlux
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem horizontal (ha : 0≤a) (hb : 0≤b) (hh : 0≤h)
    (hj : 0≤j) (dif : a-j≤b) : phi b h - phi a h ≤ 2*j*h := by
  by_cases v : a≤b
  · have :=antiA hh ha v
    have :=Int.mul_nonneg hj hh;grind
  have u:=Int.mul_le_mul_of_nonneg_right dif hh
  by_cases v0 : h≤a
  · have z : phi b h≤h*h-2*b*h:=cap
    rw [full v0]
    grind
  have s:=Int.mul_le_mul_of_nonneg_left (show a+b≤2*h by omega) (show 0≤a-b by omega)
  unfold phi
  rw [Int.max_eq_right (show b-h≤0 by omega),Int.max_eq_right (show a-h≤0 by omega)]
  grind

theorem diagonal (ha : 0≤a) (hb : 0≤b) (hg : 0≤g)
    (ah : a≤h) (hj : 0≤j) (dif : a-j≤b) (cross : h-j≤g) :
    phi b g - phi a h ≤ 2*j*h := by
  by_cases k : j≤a
  · have u:=antiA hg (show 0≤a-j by omega) dif
    have l:=antiH (a:=a-j) cross
    have z : phi (a-j) (h-j)= -(a-j)*(a-j) := by
      unfold phi;rw [Int.max_eq_right (show a-j-(h-j)≤0 by omega)];grind
    have :=Int.mul_le_mul_of_nonneg_left ah hj
    have :=sqr j;have :=sqr (max (a-h) 0)
    change phi b g - (max (a-h) 0 * max (a-h) 0 - a*a) ≤ 2*j*h
    grind
  have :=nonpos hb hg
  have :=Int.mul_le_mul_of_nonneg_right (show a≤j by omega) ha
  have :=Int.mul_le_mul_of_nonneg_left ah hj
  have :=sqr (max (a-h) 0);have :=sqr a
  change phi b g - (max (a-h) 0 * max (a-h) 0 - a*a) ≤ 2*j*h
  grind
end E612.Ivy
