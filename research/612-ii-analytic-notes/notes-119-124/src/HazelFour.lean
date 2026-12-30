import HazelPair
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

theorem four (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5)
    (e : Peak a z p q s)
    (l1 : z=x+q-p) (l2 : y=a+s-q)
    (f0 : 1≤f) (t0 : 1≤M0) (t1 : 1≤v0) (ff : 351≤y+z+f) :
    value x a M0 ≤ 2208*(14*(q-10)+14*(y-120))+value y f v0 := by
  have :=e.p1;have :=e.w1;have :=e.q1
  by_cases q0 : q≤47
  · obtain ⟨a1,a2,a3,a4⟩:=easier e (by omega) (by omega)
    exact arrival x0 y0 e.a1 f0 t0 t1 ff (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  rw [show q-10=q+10-20 by omega]
  exact faster x0 y0 e.a1 f0 t0 t1 ff (by omega) (by omega) (by omega)

theorem one (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5)
    (f0 : 1≤f) (t0 : 1≤u) (t1 : 1≤v) (ff : 351≤y+x+f) :
    value x y u ≤ 30912*(y-120)+value y f v := by
  have :=(ends x0 y0.1 t0).2.1
  have :=Int.mul_nonneg (show 0≤5-y by omega) (show 0≤2*f-(5-y)-650 by omega)
  have z1 : 11040*f+2208*(5-y)≤raw (5-y) f v := by
    unfold raw coin
    rw [full (show 5-y≤f by omega),ite_eq_right (show ¬5-y<0 by omega)]
    grind
  unfold value roof at *
  omega

theorem baseLow (x0 : 1≤x ∧ x≤5) (a0 : 1≤a) (t0 : 1≤u) :
    value x a u≤max 132480 (11040*a+19305*(5-x)) := by
  by_cases h : 350≤a
  · have :=(ends x0 a0 t0).2.2
    unfold roof at this;omega
  have i:=floorPhi (a:=a) (h:=5-x) (by omega) (by omega)
  have :=Int.mul_le_mul_of_nonneg_right (show a≤350 by omega) (show 0≤5-x by omega)
  have :=(coins (g:=5-x) t0).1
  have h1 : raw (5-x) a u≤11040*a+19305*(5-x) := by unfold raw;grind
  unfold value;omega

theorem endpoint (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5)
    (a0 : 1≤a) (f0 : 1≤f) (t0 : 1≤u) (t1 : 1≤v)
    (l : 18≤Q) (al : a≤24*(Q-q-16-(5-x))) (ss : a-f≤Q-2)
    (f1 : f≥346-24*q) (ql : 1≤q) :
    value x a u ≤ 30912*(Q-20)+value y f v := by
  have :=baseLow x0 a0 t0
  have a1:=(ends x0 a0 t0).2.2
  have a2:=(ends y0 f0 t1).1
  unfold roof at *
  omega
end E612.Hazel
