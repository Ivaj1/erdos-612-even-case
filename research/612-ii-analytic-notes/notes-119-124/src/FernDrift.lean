import FernCross
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem trim (hr : 16≤r) (x0 : 1≤x) (x1 : x≤r-6) :
    value r x a u ≤ max (base r (2*r-1)) (raw (2*r-1) (r+4-x) (min a (27*r)) u) := by
  rcases Int.le_total a (27*r) with l|l
  · rw [Int.min_eq_left l]
    exact Int.min_le_right _ _
  rw [Int.min_eq_right l]
  refine Int.le_trans ceiling (Int.le_trans ?_ (Int.le_max_right _ _))
  have h0 : r+4-x≤27*r:=by omega
  have :=Int.mul_nonneg (show 0≤r+4-x by omega) (show 0≤27*r-(r+4-x) by omega)
  have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤x by omega)
  have :=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤r by omega)
  have :=Int.mul_nonneg (show 0≤r+4-x by omega) (show 0≤r by omega)
  have j:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤r+4-x by omega)
  have g:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤r+4-x by omega)
  have eq : (2*r-1)*(r+4-x)= (2*r-1)*r+4*(2*r-1)-(2*r-1)*x:=by grind
  unfold raw coin;rw [ite_eq_right (by omega : ¬r+4-x≤0),full h0]
  grind

theorem along (hr : 16≤r) (ht : T=2*r-1)
    (hh : 10≤h ∧ h≤r+3 ∧ 10≤g ∧ g≤r+3)
    (a0 : 1≤a) (az : a≤27*r) (f0 : 1≤f) (ga : a≤f+s) (s0 : 0≤s) :
    raw T h a u-raw T g f v≤T*(131*s+240*max 0 (h-g)) := by
  have v1:=horizontal (a:=a) (b:=f) (j:=s) (h:=g) (by omega) (by omega)
     (by omega) (by omega) (by omega)
  have h1 : phi a g-phi a h≤2*a*max 0 (h-g) := by
    rcases Int.le_total h g with k1|k1
    · rw [Int.max_eq_left (show h-g≤0 by omega)]
      have :=antiH (a:=a) k1;omega
    rw [Int.max_eq_right (show 0≤h-g by omega)]
    by_cases j : g≤a
    · by_cases i : h≤a
      · rw [full i,full j]
        have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤h+g by omega)
        grind
      rw [full j]; unfold phi
      rw [Int.max_eq_right (show a-h≤0 by omega)]
      have :=Int.mul_le_mul_of_nonneg_left j (show 0≤g by omega)
      have :=Int.mul_le_mul_of_nonneg_right (show a≤h by omega) (show 0≤a by omega)
      have :=Int.mul_le_mul_of_nonneg_right j (show 0≤a by omega)
      grind
    unfold phi
    rw [Int.max_eq_right (show a-h≤0 by omega),Int.max_eq_right (show a-g≤0 by omega)]
    have :=Int.mul_nonneg (show 0≤h-g by omega) (show 0≤a by omega)
    grind
  have :=Int.mul_nonneg (show 0≤10*T-16*g by omega) s0
  have :=Int.mul_nonneg (show 0≤225*T-16*a by omega) (show 0≤max 0 (h-g) by omega)
  have :=Int.mul_nonneg (show 0≤T by omega) (show 0≤max 0 (h-g)-(h-g) by omega)
  have :=Int.mul_le_mul_of_nonneg_left ga (show 0≤T by omega)
  unfold raw coin
  rw [ite_eq_right (by omega : ¬h≤0),ite_eq_right (by omega : ¬g≤0)]
  grind

theorem sameShift (hr : 16≤r)
    (xw : 1≤x ∧ x≤r-6) (yw : 1≤y ∧ y≤r-6)
    (a0 : 1≤a) (f0 : 1≤f) (ga : a≤f+s) (s0 : 0≤s)
    (d1 : 131*s+240*max 0 (y-x)≤d) (d2 : 360*(y-x)≤d) :
    value r x a u ≤ (2*r-1)*d + value r y f v := by
  have v1:=along (a:=min a (27*r)) (u:=u) (v:=v) (h:=r+4-x) (g:=r+4-y)
      hr rfl (by omega) (by omega) (by omega) f0 (by omega) s0
  rw [show r+4-x-(r+4-y)=y-x by omega] at v1
  have c:=ceiling (a:=a) (x:=x) (r:=r) (u:=u)
  have b0:=trim (a:=a) (u:=u) hr xw.1 xw.2
  have j:=Int.mul_le_mul_of_nonneg_left d1 (show 0≤2*r-1 by omega)
  have k:=Int.mul_le_mul_of_nonneg_left d2 (show 0≤2*r-1 by omega)
  have l:=Int.mul_nonneg (show 0≤2*r-1 by omega) (show 0≤d by omega)
  have g : value r x a u ≤ (2*r-1)*d + roof r (2*r-1) y := by unfold roof;grind
  unfold value at *
  dsimp only at *
  omega
end E612.Fern
