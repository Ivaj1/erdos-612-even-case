import HazelMove
namespace E612.Hazel
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable (e : Spin h g a b z p q u v)
include e

theorem below (l : q≤15) (m : p≤15) : 15=p ∨ q=15 := by
  have :=e.lg;have :=e.lh;have :=e.hp;have :=e.hq
  obtain ⟨x1,x2⟩:=reach e
  by_cases h1 : q=15
  · exact .inr h1
  by_cases k : p=15
  · exact .inl k.symm
  rcases Int.le_total p q with z|z
  · have := Int.mul_nonneg (show 0≤a by have :=e.ha;omega) (show 0≤q-p by omega)
    have := Int.mul_le_mul_of_nonpos_right (show 1≤p by omega)
       (show 23*(q-15)-g≤0 by omega)
    grind
  have := Int.mul_nonneg (show 0≤b by have :=e.hb;omega) (show 0≤p-q by omega)
  have := Int.mul_le_mul_of_nonpos_right (show 1≤q by omega)
      (show 23*(p-15)-h≤0 by omega)
  grind

theorem edgeLeft (l : q≤14) (m : p=15) : h<0 ∧ 16-q≤u := by
  subst p
  have j:=e.lg;have f:=e.side;have q0:=e.hq;have v0:=e.hu
  obtain ⟨x1,x2⟩:=reach e
  have :=Int.mul_nonneg (show 0≤b by have :=e.hb;omega) (show 0≤15-q by omega)
  have lh : h≤0 := by
    by_cases i : h≤0
    · exact i
    have :=Int.mul_le_mul_of_nonneg_right q0 (show 0≤h by omega)
    grind
  have sl : h<0:=by
    by_cases d : h=0
    · subst h
      have :=Int.mul_le_mul_of_nonneg_right e.hb (show 0≤15-q by omega)
      grind
    omega
  refine ⟨sl,?_⟩
  have u1 :=Int.mul_le_mul_of_nonneg_right e.west (show 0≤15-q by omega)
  have u2 :=Int.mul_le_mul_of_nonneg_left x1 (show 0≤u by omega)
  have z : (5-h)*(15-q)≤u*(15-q-g) := by grind
  by_cases o : 16-q≤u
  · exact o
  have u5:=Int.mul_le_mul_of_nonneg_right (show u≤15-q by omega)
    (show 0≤15-q-g by omega)
  rw [show h=q-15+g by omega] at z
  grind

theorem edgeRight (l : q=15) (m : p≤14) : 16-p≤v := by
  subst q
  have j:=e.lg;have f:=e.side
  have p0:=e.hp;have v0:=e.hv;obtain ⟨x1,x2⟩:=reach e
  have :=Int.mul_nonneg (show 0≤a by have :=e.ha;omega) (show 0≤15-p by omega)
  have g0 : g≤0 := by
    by_cases i : g≤0
    · exact i
    have :=Int.mul_le_mul_of_nonneg_right p0 (show 0≤g by omega)
    grind
  have u1:=Int.mul_le_mul_of_nonneg_right e.east (show 0≤15-p by omega)
  have u2:=Int.mul_le_mul_of_nonneg_left x1 (show 0≤v by omega)
  have x:=e.sum
  have z : (5-g)*(15-p)≤v*(-g) := by
    rw [show b=345+15+g-a by omega] at u1
    grind
  by_cases o : 16-p≤v
  · exact o
  have u5:=Int.mul_le_mul_of_nonneg_right (show v≤15-p by omega) (show 0≤ -g by omega)
  grind

theorem middle (l : q=15) (p0 : 15≤p) : raw h a u ≤30912*(q-10)+raw g z v := by
  have d:=e.side;have j:=e.next;have i:=e.hv;have r:=e.lg
  have k:=(coins (g:=h) e.hu).1;have k1:=(coins (g:=g) e.hv).2
  by_cases x : 0≤g
  · have a1:=wedge e
    have a2:=e.join
    have a3:=sqr (h-g)
    have f:=e.sum
    have a4 : (g*g-2*z*g)-(h*h-2*a*h) =
       46*p*(q-15)-2*v*g-(h-g)*(h-g)-2*(24*p*q-q*a-p*b) := by
      rw [show z=a+v-q by omega,show b=345+q+g-a by omega,show h=q-p+g by omega]
      grind
    rw [a4] at a1
    have :=Int.mul_nonneg (show 0≤v by omega) x
    unfold raw;subst q;grind
  have a2:=e.ha;have z2:=e.hz
  have a1:=antiH (a:=z) (show h≤g by omega)
  have :=Int.mul_nonneg (show 0≤v-1 by omega) (show 0≤15+h by have :=e.lh;omega)
  rw [full (show h≤z by omega), show z=a+v-15 by omega] at a1
  unfold raw;rw [full (show h≤a by omega),show z=a+v-15 by omega]
  grind
end E612.Hazel
