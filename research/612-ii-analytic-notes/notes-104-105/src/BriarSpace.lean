import BriarLimits
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem lowCost (hr : 2≤r) (ht : 1≤t) (pf : 1≤f) (ps : 1≤s)
    (pg : f+s<g) (hu : r*f<u) (hw : r*s<w)
    (l : u*g+v*f≤2*r*f*g) (b : v*s+w*g≤2*r*g*s)
    (e : u+v+w=t*(3*r-1)+g) :
    3*t+1≤f+g+s := by
  have c : 0<g := by omega
  have h : v<r*g := by
    have :=Int.mul_lt_mul_of_pos_right hu c
    by_cases x : r*g≤v
    · have :=Int.mul_le_mul_of_nonneg_right x (show 0≤f by omega);grind
    omega
  have a : u+v+w<r*(f+g+s) := by
    have :=Int.mul_pos (show 0<g-(f+s) by omega) (show 0<r*g-v by omega)
    by_cases z : r*(f+g+s)≤u+v+w
    · have :=Int.mul_le_mul_of_nonneg_right z (show 0≤g by omega);grind
    omega
  have h' : t≤g := by
    by_cases j : g<t
    · have :=Int.mul_le_mul_of_nonneg_left (show f+g+s≤2*t by omega) (show 0≤r by omega)
      have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤t by omega)
      grind
    omega
  by_cases z : f+g+s≤3*t
  · have :=Int.mul_le_mul_of_nonneg_left z (show 0≤r by omega);grind
  omega

theorem highCost (hr : 2≤r) (ht : 1≤t) (hi : r*q<y)
    (dom : p+h≤q) (l : r*f+q-h<x) (m : r*s+q-p<z)
    (e : x+y+z=t*(3*r-1)+q) : q+f+s≤3*t-1 := by
  by_cases j : 3*t≤q+f+s
  · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega);grind
  omega

def Caps (r : Int) (H L A X : Seq) (k : Nat) :=
  ∀ j, j<k →
    A j*L (j+1)+X (j+1)*H j≤2*r*H j*L (j+1) ∧
    X j*H j+A j*L j≤2*r*L j*H j

theorem alignedLow (a : Fit r (t*(3*r-1)) H L A X k) (ht : 1≤t)
    (b : Caps r H L A X k) (len : i+3≤k) (v : L i+L (i+1)<H i) :
    3*t+1≤H (i+1)+L (i+2)+H (i+2) := by
  have u:=reserve (read a len)
  have c:=guardFront a.toChain (i:=i) (by omega) (Int.le_of_lt v)
  exact lowCost a.rank ht (a.hi (i+1) (by omega)) (a.hi (i+2) len) (by omega)
    (a.pos (i+1) (by omega)) (a.pos (i+2) len) (b (i+1) (by omega)).1 (b (i+2) len).2 (a.even (i+1) (by omega))
end E612.Briar
