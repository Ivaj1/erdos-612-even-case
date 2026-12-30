import FernMove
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

variable (e : Spin r T h g a b z p q u v)
include e

theorem below (l : q≤13) (m : p≤13) : 13=p ∨ q=13 := by
  have t:=e.ht;have h0:=e.hr;have :=e.lg;have :=e.lh
  have :=e.hp;have :=e.hq;obtain ⟨x1,x2⟩:=reach e
  by_cases h1 : q=13
  · exact .inr h1
  by_cases k : p=13
  · exact .inl k.symm
  rcases Int.le_total p q with z|z
  · have :=Int.mul_le_mul_of_nonneg_left (show q-13≤-1 by omega) (show 0≤T by omega)
    have := Int.mul_nonneg (show 0≤a by have :=e.ha;omega) (show 0≤q-p by omega)
    have := Int.mul_le_mul_of_nonpos_right (show 1≤p by omega)
       (show T*(q-13)-g≤0 by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_left (show p-13≤-1 by omega) (show 0≤T by omega)
  have := Int.mul_nonneg (show 0≤b by have :=e.hb;omega) (show 0≤p-q by omega)
  have := Int.mul_le_mul_of_nonpos_right (show 1≤q by omega)
      (show T*(p-13)-h≤0 by omega)
  grind

theorem corner (l : q=13) (m : p=13) : h≤0 ∧ 3≤u+v := by
  have :=e.hu;have :=e.hv;have :=e.ht;have k:=e.side
  have :=e.west;have :=e.east;have x:=e.sum;have :=(reach e).1
  have i : g≤0:=by grind
  by_cases d : 3≤u+v
  · exact ⟨by omega,d⟩
  have l1 : u=1:=by omega
  have m1 : v=1:=by omega
  grind

theorem edgeLeft (l : q≤12) (m : p=13) : h≤0 ∧ 16-q≤2*u := by
  subst p
  have t:=e.ht;have h0:=e.hr;have j:=e.lg;have f:=e.side
  have p0:=e.hp;have q0:=e.hq;have v0:=e.hu;obtain ⟨x1,x2⟩:=reach e
  have :=Int.mul_nonneg (show 0≤b by have :=e.hb;omega) (show 0≤13-q by omega)
  have lh : h≤0 := by
    by_cases i : h≤0
    · exact i
    have :=Int.mul_le_mul_of_nonneg_right q0 (show 0≤h by omega)
    grind
  refine ⟨lh,?_⟩
  have u1 :=Int.mul_le_mul_of_nonneg_right e.west (show 0≤13-q by omega)
  have u2 :=Int.mul_le_mul_of_nonneg_left x1 (show 0≤u by omega)
  have u3 :=Int.mul_nonneg (show 0≤ -h by omega) (show 0≤13-q by omega)
  have z : (r+4)*(13-q)≤u*(13-q-g) := by grind
  have u4:=Int.mul_le_mul_of_nonneg_left e.lg (show 0≤u by omega)
  by_cases o : 16-q≤2*u
  · exact o
  have u5:=Int.mul_le_mul_of_nonneg_right (show 2*u≤15-q by omega)
    (show 0≤6*(13-q)+T by omega)
  rw [t] at u4 u5
  have u6:=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤12-q by omega)
  have u7:=Int.mul_nonneg (show 0≤q-1 by omega) (show 0≤12-q by omega)
  grind

theorem edgeRight (l : q=13) (m : p≤12) : 3*(13-p)≤v := by
  subst q
  have t:=e.ht;have h0:=e.hr;have j:=e.lg;have f:=e.side
  have p0:=e.hp;have v0:=e.hv;obtain ⟨x1,x2⟩:=reach e
  have :=Int.mul_nonneg (show 0≤a by have :=e.ha;omega) (show 0≤13-p by omega)
  have g0 : g≤0 := by
    by_cases i : g≤0
    · exact i
    have :=Int.mul_le_mul_of_nonneg_right p0 (show 0≤g by omega)
    grind
  have u1:=Int.mul_le_mul_of_nonneg_right e.east (show 0≤13-p by omega)
  have u2:=Int.mul_le_mul_of_nonneg_left x1 (show 0≤v by omega)
  have u3:=Int.mul_nonneg (show 0≤ -g by omega) (show 0≤13-p by omega)
  have x:=e.sum
  have z : (r+4)*(13-p)≤v*(-g) := by
    rw [show b=13*T+13+g-a by omega] at u1
    grind
  have u4:=Int.mul_le_mul_of_nonneg_left j (show 0≤v by omega)
  by_cases o : 3*(13-p)≤v
  · exact o
  have u5:=Int.mul_le_mul_of_nonneg_right (show v≤3*(13-p)-1 by omega) (show 0≤T by omega)
  rw [t] at u4 u5
  grind
end E612.Fern
