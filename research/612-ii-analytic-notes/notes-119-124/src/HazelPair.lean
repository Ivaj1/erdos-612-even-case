import HazelCenter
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

variable {w0 s0 : Int}
theorem pairCut (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5)
    (e : Peak a b p q s) (i : Peak c z u v w0)
    (l1 : b=x+q-p) (l2 : c=a+s-q)
    (l3 : z=b+v-u) (l4 : y=c+w0-v)
    (q0 : q+v≤47) :
    0≤14*(q+v-20) ∧
    5*(a-y)≤14*(q+v-20)+18 ∧ 5*(z-x)≤14*(q+v-20)+18 ∧
    5*(a+z-x-y)≤14*(q+v-20)+70 := by
  have :=e.p1;have :=e.w1;have :=e.q1;have :=i.p1;have :=i.w1;have :=i.q1
  obtain ⟨e1,e2,e3,e4⟩:=easier e (by omega) (by omega)
  obtain ⟨i1,i2,i3,i4⟩:=easier i (by omega) (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  by_cases t : 5*(a+z-x-y)≤14*(q+v-20)+70
  · exact t
  by_cases q1 : q≤15
  · by_cases v1 : v≤15
    · omega
    have :=more i (by omega) (by omega);omega
  by_cases v1 : v≤15
  · have :=more e (by omega) (by omega);omega
  have :=both e (by omega) (by omega)
  have :=both i (by omega) (by omega)
  omega

theorem arrival (xi : 1≤x ∧ x≤5) (yj : 1≤y ∧ y≤5) (a0 : 1≤a) (f0 : 1≤f)
    (u0 : 1≤u) (v0 : 1≤v) (ff : 351≤y+z+f)
    (h : a≤80) (t : 260≤f)
    (d0 : 0≤d) (di : 5*(a-y)≤d+18) (dj : 5*(z-x)≤d+18)
    (ij : 5*(a+z-x-y)≤d+70) :
    value x a u ≤ 2208*(d+14*(y-120))+value y f v := by
  have l : raw (5-x) a u≤11040*a+4800*(5-x) := by
    have :=floorPhi (a:=a) (h:=5-x) (by omega) (by omega)
    have :=Int.mul_le_mul_of_nonneg_right h (show 0≤5-x by omega)
    have :=(coins (g:=5-x) u0).1
    unfold raw;grind
  have r : 11040*f+13248*(5-y)≤raw (5-y) f v := by
    have :=Int.mul_le_mul_of_nonneg_right (show 494≤2*f-(5-y) by omega) (show 0≤5-y by omega)
    unfold raw coin
    rw [full (show 5-y≤f by omega),ite_eq_right (show ¬5-y<0 by omega)]
    grind
  unfold value roof
  omega

theorem faster (xi : 1≤x ∧ x≤5) (yj : 1≤y ∧ y≤5) (a0 : 1≤a) (f0 : 1≤f)
    (u0 : 1≤u) (v0 : 1≤v) (ff : 351≤y+z+f)
    (aa : a≤y+Q-2) (zz : z≤x+Q-2) (l : 48≤Q) :
    value x a u ≤ 2208*(14*(Q-20)+14*(y-120))+value y f v := by
  by_cases t : Q≤75
  · apply arrival xi yj a0 f0 u0 v0 ff <;> omega
  obtain ⟨_,k,j⟩:=ends xi a0 u0
  have w:=(ends yj f0 v0).1
  unfold roof at *
  omega

theorem seven (x0 : 1≤x ∧ x≤5) (y0 : 1≤y ∧ y≤5)
    (e : Peak a b p q s) (i : Peak c z u v w0)
    (l1 : b=x+q-p) (l2 : c=a+s-q)
    (l3 : z=b+v-u) (l4 : y=c+w0-v)
    (f0 : 1≤f) (t0 : 1≤M0) (t1 : 1≤v0) (ff : 351≤y+z+f) :
    value x a M0 ≤ 2208*(14*(q+v-20)+14*(y-120))+value y f v0 := by
  have :=e.p1;have :=e.w1;have :=e.q1;have :=i.p1;have :=i.w1;have :=i.q1
  by_cases q0 : q+v≤47
  · obtain ⟨a1,a2,a3,a4⟩:=pairCut x0 y0 e i l1 l2 l3 l4 q0
    exact arrival x0 y0 e.a1 f0 t0 t1 ff (by omega) (by omega) a1 a2 a3 a4
  exact faster x0 y0 e.a1 f0 t0 t1 ff (by omega) (by omega) (by omega)
end E612.Hazel
