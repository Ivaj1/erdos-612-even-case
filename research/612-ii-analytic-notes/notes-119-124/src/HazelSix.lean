import HazelFour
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

theorem outer (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5)
    (a0 : 1≤a) (f0 : 1≤f) (t0 : 1≤M0) (t1 : 1≤v0)
    (big : 21≤z) (p1 : 1≤p) (q1 : 1≤q) (v1 : 1≤v) (u1 : 1≤u)
    (s0 : z=x+q-p) (s1 : c=a+u-q)
    (s2 : y=z+v-s) (s3 : f=c+v0-v)
    (a1 : a≤24*p) (ce : 1≤c)
    (cc : c*v≤s*(c+y+23*v-350)) :
    value x a M0 ≤ 30912*(q+v-20)+value y f v0 := by
  have d : 346-24*v≤f := by
    by_cases w : 15≤v
    · omega
    have j:=Int.mul_nonneg (show 0≤v by omega) (show 0≤345-23*v by omega)
    have l:=Int.mul_nonneg (show 0≤s by omega) (show 0≤5-y by omega)
    by_cases k : 345-23*v≤c
    · omega
    have i:=Int.mul_nonneg (show 0≤s-v by omega) (show 0≤345-23*v-c-1 by omega)
    grind
  exact endpoint x0 y0 a0 f0 t0 t1 (q:=v) (by omega) (by omega) (by omega) d v1

theorem taxEnd (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5) (a0 : 1≤a)
    (f0 : 1≤f ∧ f≤700) (t0 : 1≤u) (t1 : 1≤v) (m : 1≤s)
    (rule : 10*s≤p ∨ (s≤8 ∧ 1≤b ∧ b≤9 ∧ s*b≤p ∧ x+a≤f+p-s+24*b)) :
    value x a u ≤ 30912*(120-x+p-10*s)+value y f v := by
  have a1:=(ends x0 a0 t0).2
  have a2:=(ends y0 f0.1 t1).1
  unfold roof at *
  rcases rule with h|⟨l,w,j,h,k⟩
  · omega
  have :=Int.mul_nonneg (show 0≤8-s by omega) (show 0≤9-b by omega)
  have t : s*9+8*b≤p+72:=by grind
  have :=Int.mul_le_mul_of_nonneg_left w (show 0≤s by omega)
  omega
end E612.Hazel
