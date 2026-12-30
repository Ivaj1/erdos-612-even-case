import HazelClip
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

structure Peak (a z p q s : Int) : Prop where
  a1 : 1≤a
  z1 : 1≤z
  p1 : 1≤p
  q1 : 1≤q
  w1 : 1≤s
  c1 : q*a≤p*(a+z+23*q-350)
  c2 : q*z≤s*(a+z+23*q-350)

variable (e : Peak a z p q s)
include e
theorem plus :
    0<a+z+23*q-350 ∧ q*(a+z)≤(p+s)*(a+z+23*q-350) := by
  have :=e.c1;have :=e.c2;have a0:=e.a1;have q0:=e.q1;have p0:=e.p1
  constructor
  · by_cases r0 : 0<a+z+23*q-350
    · exact r0
    have :=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega)
       (show a+z+23*q-350≤0 by omega)
    have :=Int.mul_le_mul_of_nonneg_left a0 (show 0≤q by omega)
    grind
  grind

theorem easier (ab : a≤51) (zb : z≤51) :
    11≤q ∧ 131≤9*q+5*p ∧ 131≤9*q+5*s ∧ (q≤15 → 124≤4*q+5*(p+s)) := by
  obtain ⟨px,j⟩:=plus e
  have a1:=e.a1;have z1:=e.z1;have p1:=e.p1;have w1:=e.w1
  have y : q≤13 → q≤p ∧ q≤s := by
    intro h
    have :=e.c1;have :=e.c2
    have :=Int.mul_le_mul_of_nonneg_left
      (show a+z+23*q-350≤a by omega) (show 0≤p by omega)
    have :=Int.mul_le_mul_of_nonneg_left
      (show a+z+23*q-350≤z by omega) (show 0≤s by omega)
    by_cases r : q≤p ∧ q≤s
    · exact r
    by_cases b : p+1≤q
    · have :=Int.mul_le_mul_of_nonneg_right b (show 0≤a by omega);grind
    have :=Int.mul_le_mul_of_nonneg_right (show s+1≤q by omega) (show 0≤z by omega)
    grind
  have l : q≤15 → 16≤p+s := by
    intro h
    by_cases d : 16≤p+s
    · exact d
    have :=Int.mul_le_mul_of_nonneg_right (show p+s≤15 by omega)
      (show 0≤a+z+23*q-350 by omega)
    have :=Int.mul_nonneg (show 0≤15-q by omega) (show 0≤102-a-z by omega)
    grind
  omega

theorem more (c : 16≤q) (j : 14*q-95≤5*(a+z)) :
    86≤4*q+5*(p+s) := by
  obtain ⟨i,k⟩:=plus e
  by_cases w : 86≤4*q+5*(p+s)
  · exact w
  have :=Int.mul_le_mul_of_nonneg_right (show 5*(p+s)≤85-4*q by omega)
    (show 0≤a+z+23*q-350 by omega)
  have :=Int.mul_le_mul_of_nonneg_left j (show 0≤9*q-85 by omega)
  have :=sqr (1172*q-18820)
  grind

theorem both (c : 16≤q) (j : 14*q-50≤5*(a+z)) :
    105≤4*q+5*(p+s) := by
  obtain ⟨i,k⟩:=plus e
  by_cases w : 105≤4*q+5*(p+s)
  · exact w
  have :=Int.mul_le_mul_of_nonneg_right (show 5*(p+s)≤104-4*q by omega)
    (show 0≤a+z+23*q-350 by omega)
  have :=Int.mul_le_mul_of_nonneg_left j (show 0≤9*q-104 by omega)
  have :=sqr (1172*q-20866)
  grind
end E612.Hazel
